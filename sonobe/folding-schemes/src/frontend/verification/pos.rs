use ark_ec::bls12::Bls12Config;
use ark_ec::CurveConfig;
use ark_ff::PrimeField;
use ark_r1cs_std::{
    boolean::Boolean,
    convert::ToBitsGadget,
    eq::EqGadget,
    fields::emulated_fp::EmulatedFpVar,
    groups::curves::short_weierstrass::bls12::G1VarNonNative,
};
use ark_relations::gr1cs::SynthesisError;

pub const MAX_POS_EXPONENT_BITS: usize = 255;

/// Inputs required for the Proof-of-Storage verification gadget.
#[derive(Clone)]
pub struct PosInputs<P: Bls12Config, ConstraintF: PrimeField> {
    /// Public generator for the BLS signature scheme.
    pub generator: G1VarNonNative<P, ConstraintF>,
    /// Claimed signature for the current round.
    pub signature: G1VarNonNative<P, ConstraintF>,
    /// Exponent derived from the PDP proof.
    pub exponent: EmulatedFpVar<<P::G1Config as CurveConfig>::ScalarField, ConstraintF>,
}

fn enforce_projective_equality<P: Bls12Config, ConstraintF: PrimeField>(
    lhs: &G1VarNonNative<P, ConstraintF>,
    rhs: &G1VarNonNative<P, ConstraintF>,
) -> Result<(), SynthesisError> {
    let lhs_x = &lhs.x * &rhs.z;
    let rhs_x = &rhs.x * &lhs.z;
    lhs_x.enforce_equal(&rhs_x)?;

    let lhs_y = &lhs.y * &rhs.z;
    let rhs_y = &rhs.y * &lhs.z;
    lhs_y.enforce_equal(&rhs_y)
}

/// Verifies that `generator^{exponent} == signature` inside the circuit.
pub fn verify_pos<P: Bls12Config, ConstraintF: PrimeField>(
    inputs: &PosInputs<P, ConstraintF>,
) -> Result<(), SynthesisError> {
    let mut bits = inputs.exponent.to_bits_le()?;
    if bits.len() < MAX_POS_EXPONENT_BITS {
        return Err(SynthesisError::Unsatisfiable);
    }

    for bit in bits.iter().skip(MAX_POS_EXPONENT_BITS) {
        bit.enforce_equal(&Boolean::constant(false))?;
    }
    bits.truncate(MAX_POS_EXPONENT_BITS);

    let expected_signature = inputs.generator.scalar_mul_le(bits.iter())?;
    enforce_projective_equality(&expected_signature, &inputs.signature)
}
