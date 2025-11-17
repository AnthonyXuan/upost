#![allow(non_snake_case)]
#![allow(non_camel_case_types)]
#![allow(clippy::upper_case_acronyms)]
///
/// This example mirrors `examples/full_flow.rs`, but performs all state
/// updates inside the circuit with non-native (emulated) field elements. The
/// state encodes a value from the BN254 base field (`Fq`) while the constraint
/// system still lives over the scalar field (`Fr`).
///
use ark_bn254::{Bn254, Fq, Fr, G1Projective as G1};
use ark_ff::{BigInteger, PrimeField};
use ark_groth16::Groth16;
use ark_grumpkin::Projective as G2;
use ark_r1cs_std::{
    alloc::AllocVar,
    fields::{
        emulated_fp::{
            params::{get_params, OptimizationType},
            AllocatedEmulatedFpVar, EmulatedFpVar, NonNativeFieldConfig,
        },
        fp::FpVar,
    },
};
use ark_relations::gr1cs::{ConstraintSystemRef, SynthesisError};
use ark_std::marker::PhantomData;
use std::time::Instant;

use folding_schemes::{
    commitment::{kzg::KZG, pedersen::Pedersen},
    folding::{
        nova::{decider_eth::Decider as DeciderEth, Nova, PreprocessorParam},
        traits::CommittedInstanceOps,
    },
    frontend::FCircuit,
    transcript::poseidon::poseidon_canonical_config,
    utils::gadgets::pow_emulated_fp,
    Decider, Error, FoldingScheme,
};
use solidity_verifiers::calldata::{
    prepare_calldata_for_nova_cyclefold_verifier, NovaVerificationMode,
};
use solidity_verifiers::{
    evm::{compile_solidity, Evm},
    verifiers::nova_cyclefold::get_decider_template_for_cyclefold_decider,
    NovaCycleFoldVerifierKey,
};

/// Non-native cubic circuit: z_{i+1} = z_i^3 + z_i + 5, computed over `TargetF`.
#[derive(Clone, Debug)]
pub struct CubicEmulatedFCircuit<BaseF: PrimeField, TargetF: PrimeField> {
    params: NonNativeFieldConfig,
    _base: PhantomData<BaseF>,
    _target: PhantomData<TargetF>,
}

impl<BaseF: PrimeField, TargetF: PrimeField> CubicEmulatedFCircuit<BaseF, TargetF> {
    const OPTIMIZATION: OptimizationType = OptimizationType::Constraints;
    const EXPONENT_BITS: usize = 120;

    fn params() -> NonNativeFieldConfig {
        get_params(
            TargetF::MODULUS_BIT_SIZE as usize,
            BaseF::MODULUS_BIT_SIZE as usize,
            Self::OPTIMIZATION,
        )
    }

    fn encode_state(value: TargetF) -> Result<Vec<BaseF>, SynthesisError> {
        AllocatedEmulatedFpVar::<TargetF, BaseF>::get_limbs_representations(
            &value,
            Self::OPTIMIZATION,
        )
    }

    fn rehydrate(
        cs: ConstraintSystemRef<BaseF>,
        limbs: Vec<FpVar<BaseF>>,
    ) -> AllocatedEmulatedFpVar<TargetF, BaseF> {
        AllocatedEmulatedFpVar {
            cs,
            limbs,
            num_of_additions_over_normal_form: BaseF::zero(),
            is_in_the_normal_form: true,
            target_phantom: PhantomData,
        }
    }

    fn emit_limbs(
        cs: ConstraintSystemRef<BaseF>,
        value: EmulatedFpVar<TargetF, BaseF>,
    ) -> Result<Vec<FpVar<BaseF>>, SynthesisError> {
        match value {
            EmulatedFpVar::Var(v) => Ok(v.limbs),
            EmulatedFpVar::Constant(c) => {
                let limb_values = Self::encode_state(c)?;
                limb_values
                    .into_iter()
                    .map(|limb| FpVar::new_constant(cs.clone(), limb))
                    .collect()
            },
        }
    }

    fn decode_state(limbs: &[BaseF]) -> TargetF {
        AllocatedEmulatedFpVar::<TargetF, BaseF>::limbs_to_value(
            limbs.to_vec(),
            Self::OPTIMIZATION,
        )
    }
}

impl<BaseF: PrimeField, TargetF: PrimeField> FCircuit<BaseF>
    for CubicEmulatedFCircuit<BaseF, TargetF>
{
    type Params = ();
    type ExternalInputs = BaseF;
    type ExternalInputsVar = FpVar<BaseF>;

    fn new(_params: Self::Params) -> Result<Self, Error> {
        Ok(Self {
            params: Self::params(),
            _base: PhantomData,
            _target: PhantomData,
        })
    }

    fn state_len(&self) -> usize {
        self.params.num_limbs
    }

    fn generate_step_constraints(
        &self,
        cs: ConstraintSystemRef<BaseF>,
        _i: usize,
        z_i_limbs: Vec<FpVar<BaseF>>,
        exponent_var: Self::ExternalInputsVar,
    ) -> Result<Vec<FpVar<BaseF>>, SynthesisError> {
        assert_eq!(z_i_limbs.len(), self.params.num_limbs);

        let z_i = EmulatedFpVar::<TargetF, BaseF>::from(Self::rehydrate(cs.clone(), z_i_limbs));
        let exponent_bits = Self::EXPONENT_BITS;
        let z_pow = pow_emulated_fp::<TargetF, BaseF>(&z_i, &exponent_var, exponent_bits)?;
        let five = EmulatedFpVar::<TargetF, BaseF>::Constant(TargetF::from(5u32));
        let z_next = (&z_pow + &z_i) + &five;

        Self::emit_limbs(cs, z_next)
    }
}

fn pow_step_native<TargetF: PrimeField, BaseF: PrimeField>(
    value: TargetF,
    exponent: BaseF,
) -> TargetF {
    let mut result = TargetF::one();
    let mut accumulator = value;
    let exponent_bits = exponent.into_bigint();

    for bit_index in 0..CubicEmulatedFCircuit::<BaseF, TargetF>::EXPONENT_BITS {
        if exponent_bits.get_bit(bit_index as usize) {
            result *= accumulator;
        }
        accumulator *= accumulator;
    }

    result + value + TargetF::from(5u32)
}

fn main() -> Result<(), Error> {
    let n_steps = 5;
    let initial_value = Fq::from(3u32);
    let exponent_u128 = (1u128 << 119) + 12345u128;
    let exponent_bytes = exponent_u128.to_le_bytes();
    let exponent_value = Fr::from_le_bytes_mod_order(&exponent_bytes);
    let exponent_inputs = vec![exponent_value; n_steps];

    let f_circuit = CubicEmulatedFCircuit::<Fr, Fq>::new(())?;
    let state_len = f_circuit.state_len();
    let z_0 = CubicEmulatedFCircuit::<Fr, Fq>::encode_state(initial_value)?;

    pub type N = Nova<G1, G2, CubicEmulatedFCircuit<Fr, Fq>, KZG<'static, Bn254>, Pedersen<G2>, false>;
    pub type D = DeciderEth<
        G1,
        G2,
        CubicEmulatedFCircuit<Fr, Fq>,
        KZG<'static, Bn254>,
        Pedersen<G2>,
        Groth16<Bn254>,
        N,
    >;

    let poseidon_config = poseidon_canonical_config::<Fr>();
    let mut rng = ark_std::rand::rngs::OsRng;

    let nova_preprocess_params = PreprocessorParam::new(poseidon_config.clone(), f_circuit.clone());
    let nova_params = N::preprocess(&mut rng, &nova_preprocess_params)?;

    let (decider_pp, decider_vp) = D::preprocess(&mut rng, (nova_params.clone(), state_len))?;

    let mut nova = N::init(&nova_params, f_circuit, z_0.clone())?;

    let mut expected_value = initial_value;
    for (i, exponent_input) in exponent_inputs.iter().enumerate() {
        let start = Instant::now();
        nova.prove_step(rng, *exponent_input, None)?;
        println!("Nova::prove_step {}: {:?}", i, start.elapsed());
        expected_value = pow_step_native::<Fq, Fr>(expected_value, *exponent_input);
    }

    let start = Instant::now();
    let proof = D::prove(rng, decider_pp, nova.clone())?;
    println!("generated Decider proof: {:?}", start.elapsed());

    let verified = D::verify(
        decider_vp.clone(),
        nova.i,
        nova.z_0.clone(),
        nova.z_i.clone(),
        &nova.U_i.get_commitments(),
        &nova.u_i.get_commitments(),
        &proof,
    )?;
    assert!(verified);
    println!("Decider proof verification: {}", verified);

    let recovered_final = CubicEmulatedFCircuit::<Fr, Fq>::decode_state(&nova.z_i);
    assert_eq!(recovered_final, expected_value);
    println!("Final non-native state (Fq): {:?}", recovered_final);

    let calldata: Vec<u8> = prepare_calldata_for_nova_cyclefold_verifier(
        NovaVerificationMode::Explicit,
        nova.i,
        nova.z_0.clone(),
        nova.z_i.clone(),
        &nova.U_i,
        &nova.u_i,
        &proof,
    )?;

    let nova_cyclefold_vk = NovaCycleFoldVerifierKey::from((decider_vp, state_len));
    let decider_solidity_code = get_decider_template_for_cyclefold_decider(nova_cyclefold_vk);

    let nova_cyclefold_verifier_bytecode = compile_solidity(&decider_solidity_code, "NovaDecider");
    let mut evm = Evm::default();
    let verifier_address = evm.create(nova_cyclefold_verifier_bytecode);
    let (_, output) = evm.call(verifier_address, calldata.clone());
    assert_eq!(*output.last().unwrap(), 1);

    println!("storing nova-emulated-verifier.sol and the calldata into files");
    use std::fs;
    fs::write(
        "./examples/nova-emulated-verifier.sol",
        decider_solidity_code.clone(),
    )?;
    fs::write("./examples/solidity-calldata-emulated.calldata", calldata.clone())?;
    let formatted = solidity_verifiers::calldata::get_formatted_calldata(calldata.clone());
    fs::write(
        "./examples/solidity-calldata-emulated.inputs",
        formatted.join(",\n"),
    )?;

    Ok(())
}
