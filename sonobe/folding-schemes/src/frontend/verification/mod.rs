pub mod merkle;
pub mod pos;
pub mod vdf;

use ark_crypto_primitives::sponge::poseidon::PoseidonConfig;
use ark_ec::bls12::Bls12Config;
use ark_ff::PrimeField;
use ark_r1cs_std::{
	convert::{ToBitsGadget, ToConstraintFieldGadget},
	eq::EqGadget,
	fields::{emulated_fp::EmulatedFpVar, fp::FpVar},
};
use ark_relations::gr1cs::{ConstraintSystemRef, SynthesisError};

pub use merkle::{verify_merkle_update, MerkleUpdateInputs, DEFAULT_MERKLE_DEPTH};
pub use pos::{verify_pos, PosInputs};
pub use vdf::{verify_vdf, VdfWitness, DEFAULT_VDF_ROUNDS};

use pos::verify_pos as verify_pos_internal;
use vdf::verify_vdf as verify_vdf_internal;

/// Combined output of the per-round verification gadgets.
#[derive(Clone)]
pub struct RoundOutputs<TargetF: PrimeField, BaseF: PrimeField> {
	pub next_merkle_root: FpVar<BaseF>,
	pub index_seed: FpVar<BaseF>,
	pub final_vdf_y: EmulatedFpVar<TargetF, BaseF>,
}

/// Verifies a full round consisting of the Merkle-path update, the PoS equation,
/// and the VDF sequence.
pub fn verify_round<P, TargetF, BaseF>(
	cs: ConstraintSystemRef<BaseF>,
	poseidon_config: &PoseidonConfig<BaseF>,
	merkle_inputs: &MerkleUpdateInputs<BaseF>,
	pos_inputs: &PosInputs<P, BaseF>,
	vdf_witness: &VdfWitness<TargetF, BaseF>,
) -> Result<RoundOutputs<TargetF, BaseF>, SynthesisError>
where
	P: Bls12Config,
	TargetF: PrimeField,
	BaseF: PrimeField,
{
	verify_merkle_update(cs.clone(), poseidon_config, merkle_inputs)?;
	verify_pos_internal::<P, BaseF>(pos_inputs)?;
	let _last_challenge = verify_vdf_internal::<TargetF, BaseF>(cs.clone(), poseidon_config, vdf_witness)?;

	let final_vdf_y = vdf_witness
		.y_trace
		.last()
		.ok_or(SynthesisError::AssignmentMissing)?
		.clone();
	let limbs = final_vdf_y.to_constraint_field()?;
	let index_seed = limbs
		.first()
		.ok_or(SynthesisError::AssignmentMissing)?
		.clone();

	let seed_bits = index_seed.to_bits_le()?;
	for (bit, index_bit) in seed_bits
		.into_iter()
		.zip(merkle_inputs.index_bits.iter())
		.take(merkle_inputs.index_bits.len())
	{
		bit.enforce_equal(index_bit)?;
	}

	Ok(RoundOutputs {
		next_merkle_root: merkle_inputs.new_root.clone(),
		index_seed,
		final_vdf_y,
	})
}
