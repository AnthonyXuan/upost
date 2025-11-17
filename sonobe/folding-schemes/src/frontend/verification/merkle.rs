use ark_crypto_primitives::sponge::{
    constraints::CryptographicSpongeVar,
    poseidon::{constraints::PoseidonSpongeVar, PoseidonConfig},
};
use ark_ff::PrimeField;
use ark_r1cs_std::{
    boolean::Boolean,
    eq::EqGadget,
    fields::fp::FpVar,
};
use ark_relations::gr1cs::{ConstraintSystemRef, SynthesisError};

/// Default depth for the Merkle tree used in the verifier gadgets.
pub const DEFAULT_MERKLE_DEPTH: usize = 32;

/// Data required to verify that a Merkle-path update is correct.
#[derive(Clone)]
pub struct MerkleUpdateInputs<F: PrimeField> {
    pub old_root: FpVar<F>,
    pub new_root: FpVar<F>,
    pub old_leaf: FpVar<F>,
    pub new_leaf: FpVar<F>,
    pub path_siblings: Vec<FpVar<F>>,
    pub index_bits: Vec<Boolean<F>>,
}

impl<F: PrimeField> MerkleUpdateInputs<F> {
    pub fn depth(&self) -> usize {
        self.path_siblings.len()
    }
}

fn poseidon_hash2<F: PrimeField>(
    cs: ConstraintSystemRef<F>,
    poseidon_config: &PoseidonConfig<F>,
    left: &FpVar<F>,
    right: &FpVar<F>,
) -> Result<FpVar<F>, SynthesisError> {
    let mut sponge = PoseidonSpongeVar::new(cs, poseidon_config);
    let inputs = vec![left.clone(), right.clone()];
    sponge.absorb(&inputs)?;
    Ok(sponge.squeeze_field_elements(1)?.pop().unwrap())
}

fn compute_root<F: PrimeField>(
    cs: ConstraintSystemRef<F>,
    poseidon_config: &PoseidonConfig<F>,
    leaf: &FpVar<F>,
    siblings: &[FpVar<F>],
    index_bits: &[Boolean<F>],
) -> Result<FpVar<F>, SynthesisError> {
    if siblings.len() != index_bits.len() {
        return Err(SynthesisError::Unsatisfiable);
    }

    let mut current = leaf.clone();
    for (bit, sibling) in index_bits.iter().zip(siblings.iter()) {
        let left = Boolean::select(bit, sibling, &current)?;
        let right = Boolean::select(bit, &current, sibling)?;
        current = poseidon_hash2(cs.clone(), poseidon_config, &left, &right)?;
    }
    Ok(current)
}

/// Verifies that the provided Merkle-path witnesses a correct leaf update.
///
/// * The old leaf and the path must open to `old_root`.
/// * Replacing the leaf with `new_leaf` (using the same path) must yield `new_root`.
pub fn verify_merkle_update<F: PrimeField>(
    cs: ConstraintSystemRef<F>,
    poseidon_config: &PoseidonConfig<F>,
    inputs: &MerkleUpdateInputs<F>,
) -> Result<(), SynthesisError> {
    if inputs.path_siblings.len() != inputs.index_bits.len() {
        return Err(SynthesisError::Unsatisfiable);
    }

    let old_root_computed = compute_root(
        cs.clone(),
        poseidon_config,
        &inputs.old_leaf,
        &inputs.path_siblings,
        &inputs.index_bits,
    )?;
    old_root_computed.enforce_equal(&inputs.old_root)?;

    let new_root_computed = compute_root(
        cs,
        poseidon_config,
        &inputs.new_leaf,
        &inputs.path_siblings,
        &inputs.index_bits,
    )?;
    new_root_computed.enforce_equal(&inputs.new_root)
}
