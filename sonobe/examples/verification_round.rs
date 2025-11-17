#![allow(non_snake_case)]
#![allow(clippy::upper_case_acronyms)]

use ark_bn254::{Bn254, Fr as NovaField, G1Projective as G1Bn};
use ark_bls12_381::{Config as Bls12_381, Fq as VdfField, G1Projective as G1Bls};
use ark_crypto_primitives::sponge::{
    poseidon::{PoseidonConfig, PoseidonSponge},
    Absorb,
    CryptographicSponge,
};
use ark_ec::{bls12::Bls12Config, CurveConfig, PrimeGroup};
use ark_ff::{One, PrimeField};
use ark_groth16::Groth16;
use ark_grumpkin::Projective as G2;
use ark_r1cs_std::{
    alloc::AllocVar,
    boolean::Boolean,
    convert::ToBitsGadget,
    eq::EqGadget,
    fields::{emulated_fp::EmulatedFpVar, fp::FpVar},
    groups::curves::short_weierstrass::bls12::G1VarNonNative,
};
use ark_relations::gr1cs::{ConstraintSystemRef, SynthesisError};
use ark_std::{vec, vec::Vec};

use folding_schemes::{
    commitment::{kzg::KZG, pedersen::Pedersen},
    folding::{
        nova::{decider_eth::Decider as DeciderEth, Nova, PreprocessorParam},
        traits::CommittedInstanceOps,
    },
    frontend::{verification::*, FCircuit},
    transcript::poseidon::poseidon_canonical_config,
    Decider, Error, FoldingScheme,
};

const MERKLE_DEPTH: usize = 4;
const VDF_ROUNDS: usize = 2;
const N_STEPS: usize = 2;

type PosScalar = <<Bls12_381 as Bls12Config>::G1Config as CurveConfig>::ScalarField;

#[derive(Clone, Debug)]
struct RoundParams {
    merkle_old_leaf: NovaField,
    merkle_new_leaf: NovaField,
    merkle_siblings: Vec<NovaField>,
    merkle_index_bits: Vec<bool>,
    merkle_new_root: NovaField,
    pos_generator: G1Bls,
    pos_signature: G1Bls,
    pos_exponent: PosScalar,
    vdf_x_trace: Vec<VdfField>,
    vdf_y_trace: Vec<VdfField>,
    vdf_mu_trace: Vec<VdfField>,
}

#[derive(Clone, Debug)]
struct VerificationRoundCircuit {
    poseidon_config: PoseidonConfig<NovaField>,
    rounds: Vec<RoundParams>,
}

impl FCircuit<NovaField> for VerificationRoundCircuit {
    type Params = (PoseidonConfig<NovaField>, Vec<RoundParams>);
    type ExternalInputs = ();
    type ExternalInputsVar = ();

    fn new(params: Self::Params) -> Result<Self, Error> {
        let (poseidon_config, rounds) = params;
        Ok(Self { poseidon_config, rounds })
    }

    fn state_len(&self) -> usize {
        2
    }

    fn generate_step_constraints(
        &self,
        cs: ConstraintSystemRef<NovaField>,
        i: usize,
        z_i: Vec<FpVar<NovaField>>,
        _external_inputs: Self::ExternalInputsVar,
    ) -> Result<Vec<FpVar<NovaField>>, SynthesisError> {
        assert_eq!(z_i.len(), 2);
        let round = &self.rounds[i];

        let current_root = z_i[0].clone();
        let index_seed = z_i[1].clone();

        let old_leaf = FpVar::new_witness(cs.clone(), || Ok(round.merkle_old_leaf))?;
        let new_leaf = FpVar::new_witness(cs.clone(), || Ok(round.merkle_new_leaf))?;
        let siblings = Vec::<FpVar<NovaField>>::new_witness(cs.clone(), || Ok(round.merkle_siblings.clone()))?;
        let mut index_bits = Vec::with_capacity(round.merkle_index_bits.len());
        for bit in round.merkle_index_bits.iter() {
            index_bits.push(Boolean::new_witness(cs.clone(), || Ok(*bit))?);
        }

        let seed_bits = index_seed.to_bits_le()?;
        for (expected, actual) in seed_bits
            .into_iter()
            .zip(index_bits.iter())
            .take(round.merkle_index_bits.len())
        {
            expected.enforce_equal(actual)?;
        }

        let new_root = FpVar::new_witness(cs.clone(), || Ok(round.merkle_new_root))?;
        let merkle_inputs = MerkleUpdateInputs {
            old_root: current_root,
            new_root: new_root.clone(),
            old_leaf,
            new_leaf,
            path_siblings: siblings,
            index_bits,
        };

        let generator = G1VarNonNative::<Bls12_381, NovaField>::new_witness(cs.clone(), || {
            Ok(round.pos_generator.clone())
        })?;
        let signature = G1VarNonNative::<Bls12_381, NovaField>::new_witness(cs.clone(), || {
            Ok(round.pos_signature.clone())
        })?;
        let exponent = EmulatedFpVar::<PosScalar, NovaField>::new_witness(cs.clone(), || Ok(round.pos_exponent))?;

        let pos_inputs = PosInputs {
            generator,
            signature,
            exponent,
        };

        let x_trace = round
            .vdf_x_trace
            .iter()
            .map(|value| {
                EmulatedFpVar::<VdfField, NovaField>::new_witness(cs.clone(), || Ok(*value))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let y_trace = round
            .vdf_y_trace
            .iter()
            .map(|value| {
                EmulatedFpVar::<VdfField, NovaField>::new_witness(cs.clone(), || Ok(*value))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mu_trace = round
            .vdf_mu_trace
            .iter()
            .map(|value| {
                EmulatedFpVar::<VdfField, NovaField>::new_witness(cs.clone(), || Ok(*value))
            })
            .collect::<Result<Vec<_>, _>>()?;

        let vdf_witness = VdfWitness {
            x_trace,
            y_trace,
            mu_trace,
        };

        let outputs = verify_round::<Bls12_381, VdfField, NovaField>(
            cs,
            &self.poseidon_config,
            &merkle_inputs,
            &pos_inputs,
            &vdf_witness,
        )?;

        Ok(vec![outputs.next_merkle_root, outputs.index_seed])
    }
}

fn poseidon_hash2_native<F>(config: &PoseidonConfig<F>, left: F, right: F) -> F
where
    F: PrimeField + Absorb,
{
    let mut sponge = PoseidonSponge::<F>::new(config);
    sponge.absorb(&left);
    sponge.absorb(&right);
    sponge.squeeze_field_elements(1)[0]
}

fn compute_root_native(
    config: &PoseidonConfig<NovaField>,
    leaf: NovaField,
    siblings: &[NovaField],
    index_bits: &[bool],
) -> NovaField {
    let mut current = leaf;
    for (bit, sibling) in index_bits.iter().zip(siblings.iter()) {
        let (left, right) = if *bit {
            (*sibling, current)
        } else {
            (current, *sibling)
        };
        current = poseidon_hash2_native(config, left, right);
    }
    current
}

fn main() -> Result<(), Error> {
    let poseidon_config = poseidon_canonical_config::<NovaField>();
    let index_bits = {
        let mut bits = vec![false; MERKLE_DEPTH];
        bits[0] = true;
        bits
    };

    let siblings: Vec<NovaField> = (0..MERKLE_DEPTH)
        .map(|i| NovaField::from(10u64 + i as u64))
        .collect();

    let mut rounds = Vec::with_capacity(N_STEPS);
    let mut current_root: Option<NovaField> = None;

    let generator: G1Bls = <G1Bls as PrimeGroup>::generator();
    let exponent: PosScalar = PosScalar::from(5u64);
    let signature = generator.mul_bigint(exponent.into_bigint());

    let vdf_x_trace = vec![VdfField::one(); VDF_ROUNDS + 1];
    let vdf_y_trace = vec![VdfField::one(); VDF_ROUNDS + 1];
    let vdf_mu_trace = vec![VdfField::one(); VDF_ROUNDS];

    for step in 0..N_STEPS {
        let old_leaf = NovaField::from(3u64 + step as u64);
        let new_leaf = NovaField::from(4u64 + step as u64);

        let old_root = compute_root_native(&poseidon_config, old_leaf, &siblings, &index_bits);
        if let Some(previous_root) = current_root {
            assert_eq!(previous_root, old_root, "state root must match witness root");
        }
        let new_root = compute_root_native(&poseidon_config, new_leaf, &siblings, &index_bits);
        current_root = Some(new_root);

        rounds.push(RoundParams {
            merkle_old_leaf: old_leaf,
            merkle_new_leaf: new_leaf,
            merkle_siblings: siblings.clone(),
            merkle_index_bits: index_bits.clone(),
            merkle_new_root: new_root,
            pos_generator: generator,
            pos_signature: signature,
            pos_exponent: exponent,
            vdf_x_trace: vdf_x_trace.clone(),
            vdf_y_trace: vdf_y_trace.clone(),
            vdf_mu_trace: vdf_mu_trace.clone(),
        });
    }

    let initial_root = compute_root_native(
        &poseidon_config,
        rounds[0].merkle_old_leaf,
        &rounds[0].merkle_siblings,
        &rounds[0].merkle_index_bits,
    );
    let initial_seed = NovaField::from(1u64);
    let z_0 = vec![initial_root, initial_seed];

    let f_circuit = VerificationRoundCircuit::new((poseidon_config.clone(), rounds.clone()))?;
    let state_len = f_circuit.state_len();

    type N = Nova<
        G1Bn,
        G2,
        VerificationRoundCircuit,
        KZG<'static, Bn254>,
        Pedersen<G2>,
        false,
    >;
    type D = DeciderEth<
        G1Bn,
        G2,
        VerificationRoundCircuit,
        KZG<'static, Bn254>,
        Pedersen<G2>,
        Groth16<Bn254>,
        N,
    >;

    let mut rng = ark_std::rand::rngs::OsRng;

    let nova_preprocess_params = PreprocessorParam::new(poseidon_config.clone(), f_circuit.clone());
    let nova_params = N::preprocess(&mut rng, &nova_preprocess_params)?;
    let (decider_pp, decider_vp) = D::preprocess(&mut rng, (nova_params.clone(), state_len))?;

    let mut nova = N::init(&nova_params, f_circuit, z_0.clone())?;

    for i in 0..N_STEPS {
        nova.prove_step(rng, (), None)?;
        println!("Completed Nova::prove_step {}", i);
    }

    let proof = D::prove(rng, decider_pp, nova.clone())?;
    let verified = D::verify(
        decider_vp,
        nova.i,
        nova.z_0.clone(),
        nova.z_i.clone(),
        &nova.U_i.get_commitments(),
        &nova.u_i.get_commitments(),
        &proof,
    )?;
    assert!(verified);
    println!("Verification succeeded: {}", verified);

    println!("Final state root: {:?}", nova.z_i[0]);
    println!("Final index seed: {:?}", nova.z_i[1]);

    Ok(())
}
