use ark_crypto_primitives::sponge::{
    constraints::CryptographicSpongeVar,
    poseidon::{constraints::PoseidonSpongeVar, PoseidonConfig},
};
use ark_ff::PrimeField;
use ark_r1cs_std::{
    convert::ToConstraintFieldGadget,
    eq::EqGadget,
    fields::{emulated_fp::EmulatedFpVar, fp::FpVar, FieldVar},
};
use ark_relations::gr1cs::{ConstraintSystemRef, SynthesisError};

use crate::utils::gadgets::pow_emulated_fp;

/// Number of iterations enforced in the VDF verification gadget.
pub const DEFAULT_VDF_ROUNDS: usize = 30;

/// Maximum number of bits in the VDF challenge scalar.
pub const MAX_VDF_CHALLENGE_BITS: usize = 128;

/// Witness data for the VDF verification gadget.
#[derive(Clone)]
pub struct VdfWitness<TargetF: PrimeField, BaseF: PrimeField> {
    pub x_trace: Vec<EmulatedFpVar<TargetF, BaseF>>,
    pub y_trace: Vec<EmulatedFpVar<TargetF, BaseF>>,
    pub mu_trace: Vec<EmulatedFpVar<TargetF, BaseF>>,
}

impl<TargetF: PrimeField, BaseF: PrimeField> VdfWitness<TargetF, BaseF> {
    pub fn num_rounds(&self) -> usize {
        self.mu_trace.len()
    }
}

/// Enforces the sequential VDF checks for a provided execution trace.
pub fn verify_vdf<TargetF: PrimeField, BaseF: PrimeField>(
    cs: ConstraintSystemRef<BaseF>,
    poseidon_config: &PoseidonConfig<BaseF>,
    witness: &VdfWitness<TargetF, BaseF>,
) -> Result<FpVar<BaseF>, SynthesisError> {
    let rounds = witness.mu_trace.len();
    if witness.x_trace.len() != rounds + 1 || witness.y_trace.len() != rounds + 1 {
        return Err(SynthesisError::Unsatisfiable);
    }

    let exponent_bits = MAX_VDF_CHALLENGE_BITS.min(BaseF::MODULUS_BIT_SIZE as usize);
    let mut last_challenge = FpVar::<BaseF>::zero();

    for j in 0..rounds {
        // Check y_j = mu_j^2.
        let expected_y = witness.mu_trace[j].square()?;
        expected_y.enforce_equal(&witness.y_trace[j])?;

        // Hash the current state to derive r_{j+1}.
        let mut sponge = PoseidonSpongeVar::new(cs.clone(), poseidon_config);
        let mut absorbed = Vec::<FpVar<BaseF>>::new();
        absorbed.extend(witness.x_trace[j].to_constraint_field()?);
        absorbed.extend(witness.y_trace[j].to_constraint_field()?);
        absorbed.extend(witness.mu_trace[j].to_constraint_field()?);
        sponge.absorb(&absorbed)?;
        last_challenge = sponge.squeeze_field_elements(1)?.pop().unwrap();

        // Update x_{j+1} and y_{j+1} using the derived challenge.
        let x_pow = pow_emulated_fp::<TargetF, BaseF>(&witness.x_trace[j], &last_challenge, exponent_bits)?;
        let mu_pow = pow_emulated_fp::<TargetF, BaseF>(&witness.mu_trace[j], &last_challenge, exponent_bits)?;

        let x_next_expected = &x_pow * &witness.mu_trace[j];
        x_next_expected.enforce_equal(&witness.x_trace[j + 1])?;

        let y_next_expected = &mu_pow * &witness.y_trace[j];
        y_next_expected.enforce_equal(&witness.y_trace[j + 1])?;
    }

    // Final consistency check: y_T = x_T^2.
    let final_square = witness.x_trace.last().unwrap().square()?;
    final_square.enforce_equal(witness.y_trace.last().unwrap())?;

    Ok(last_challenge)
}
