use ark_ff::PrimeField;
use ark_r1cs_std::{
    alloc::{AllocVar, AllocationMode},
    convert::ToBitsGadget,
    eq::EqGadget,
    fields::{emulated_fp::EmulatedFpVar, fp::FpVar, FieldVar},
    select::CondSelectGadget,
    GR1CSVar,
};
use ark_relations::gr1cs::{Namespace, SynthesisError};
use core::borrow::Borrow;

use crate::utils::vec::SparseMatrix;

/// `EquivalenceGadget` enforces that two in-circuit variables are equivalent,
/// where the equivalence relation is parameterized by `M`:
/// - For `FpVar`, it is simply an equality relation, and `M` is unused.
/// - For `NonNativeUintVar`, we consider equivalence as a congruence relation,
///   in terms of modular arithmetic, so `M` specifies the modulus.
pub trait EquivalenceGadget<M> {
    fn enforce_equivalent(&self, other: &Self) -> Result<(), SynthesisError>;
}
impl<M, F: PrimeField> EquivalenceGadget<M> for FpVar<F> {
    fn enforce_equivalent(&self, other: &Self) -> Result<(), SynthesisError> {
        self.enforce_equal(other)
    }
}
impl<M, T: EquivalenceGadget<M>> EquivalenceGadget<M> for [T] {
    fn enforce_equivalent(&self, other: &Self) -> Result<(), SynthesisError> {
        self.iter()
            .zip(other)
            .try_for_each(|(a, b)| a.enforce_equivalent(b))
    }
}

pub trait MatrixGadget<FV> {
    fn mul_vector(&self, v: &[FV]) -> Result<Vec<FV>, SynthesisError>;
}

pub trait VectorGadget<FV> {
    fn add(&self, other: &Self) -> Result<Vec<FV>, SynthesisError>;

    fn mul_scalar(&self, other: &FV) -> Result<Vec<FV>, SynthesisError>;

    fn hadamard(&self, other: &Self) -> Result<Vec<FV>, SynthesisError>;
}

impl<F: PrimeField> VectorGadget<FpVar<F>> for [FpVar<F>] {
    fn add(&self, other: &Self) -> Result<Vec<FpVar<F>>, SynthesisError> {
        if self.len() != other.len() {
            return Err(SynthesisError::Unsatisfiable);
        }
        Ok(self.iter().zip(other.iter()).map(|(a, b)| a + b).collect())
    }

    fn mul_scalar(&self, c: &FpVar<F>) -> Result<Vec<FpVar<F>>, SynthesisError> {
        Ok(self.iter().map(|a| a * c).collect())
    }

    fn hadamard(&self, other: &Self) -> Result<Vec<FpVar<F>>, SynthesisError> {
        if self.len() != other.len() {
            return Err(SynthesisError::Unsatisfiable);
        }
        Ok(self.iter().zip(other.iter()).map(|(a, b)| a * b).collect())
    }
}

#[derive(Debug, Clone)]
pub struct SparseMatrixVar<FV> {
    pub n_rows: usize,
    pub n_cols: usize,
    // same format as the native SparseMatrix (which follows ark_relations::gr1cs::Matrix format
    pub coeffs: Vec<Vec<(FV, usize)>>,
}

impl<F: PrimeField, CF: PrimeField, FV: AllocVar<F, CF>> AllocVar<SparseMatrix<F>, CF>
    for SparseMatrixVar<FV>
{
    fn new_variable<T: Borrow<SparseMatrix<F>>>(
        cs: impl Into<Namespace<CF>>,
        f: impl FnOnce() -> Result<T, SynthesisError>,
        mode: AllocationMode,
    ) -> Result<Self, SynthesisError> {
        f().and_then(|val| {
            let cs = cs.into();

            let mut coeffs: Vec<Vec<(FV, usize)>> = Vec::new();
            for row in val.borrow().coeffs.iter() {
                let mut rowVar: Vec<(FV, usize)> = Vec::new();
                for &(value, col_i) in row.iter() {
                    let coeffVar = FV::new_variable(cs.clone(), || Ok(value), mode)?;
                    rowVar.push((coeffVar, col_i));
                }
                coeffs.push(rowVar);
            }

            Ok(Self {
                n_rows: val.borrow().n_rows,
                n_cols: val.borrow().n_cols,
                coeffs,
            })
        })
    }
}

impl<F: PrimeField> MatrixGadget<FpVar<F>> for SparseMatrixVar<FpVar<F>> {
    fn mul_vector(&self, v: &[FpVar<F>]) -> Result<Vec<FpVar<F>>, SynthesisError> {
        Ok(self
            .coeffs
            .iter()
            .map(|row| {
                let products = row
                    .iter()
                    .map(|(value, col_i)| value * &v[*col_i])
                    .collect::<Vec<_>>();
                if products.is_constant() {
                    FpVar::constant(products.value().unwrap_or_default().into_iter().sum())
                } else {
                    products.iter().sum()
                }
            })
            .collect())
    }
}

/// Interprets the given vector v as the evaluations of a dense multilinear extension of n_vars,
/// and evaluates it at the given point. This method mimics the behavior of
/// `utils/mle.rs#dense_vec_to_dense_mle` + `DenseMultilinearExtension::evaluate` but in R1CS
/// constraints, since dense multilinear extensions are not supported in ark_r1cs_std.
pub fn eval_mle<F: PrimeField>(
    // n_vars indicates the number of variables in the MLE
    n_vars: usize,
    // v is the vector of the evaluations of the dense multilinear extension (MLE)
    v: Vec<FpVar<F>>,
    // point is the point at which we want to evaluate the MLE
    point: Vec<FpVar<F>>,
) -> FpVar<F> {
    // pad to 2^n_vars
    let mut poly = v;
    poly.resize(1 << n_vars, FpVar::zero());

    for i in 1..n_vars + 1 {
        let r = point[i - 1].clone();
        for b in 0..(1 << (n_vars - 1)) {
            let left = poly[b << 1].clone();
            let right = poly[(b << 1) + 1].clone();
            poly[b] = left.clone() + r.clone() * (right - left);
        }
    }
    poly[0].clone()
}

/// Compute `base^exponent` inside the circuit using double-and-add.
///
/// * `base` is an `EmulatedFpVar` representing the base element in the emulated field.
/// * `exponent` is a native `FpVar` whose first `num_bits` bits encode the exponent value.
/// * Bits above `num_bits` are constrained to be zero to ensure a well-defined 120-bit exponent.
pub fn pow_emulated_fp<TargetF, BaseF>(
    base: &EmulatedFpVar<TargetF, BaseF>,
    exponent: &FpVar<BaseF>,
    num_bits: usize,
) -> Result<EmulatedFpVar<TargetF, BaseF>, SynthesisError>
where
    TargetF: PrimeField,
    BaseF: PrimeField,
{
    let mut bits = exponent.to_bits_le()?;
    if bits.len() < num_bits {
        return Err(SynthesisError::Unsatisfiable);
    }

    bits.truncate(num_bits);

    let mut result = EmulatedFpVar::<TargetF, BaseF>::one();
    let mut acc = base.clone();

    for bit in bits.into_iter() {
        let candidate = result.clone() * &acc;
        result = EmulatedFpVar::conditionally_select(&bit, &candidate, &result)?;
        acc = acc.clone() * &acc;
    }

    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::pow_emulated_fp;
    use ark_bn254::{Fq, Fr};
    use ark_ff::{Field, PrimeField};
    use ark_relations::gr1cs::ConstraintSystem;
    use ark_r1cs_std::{
        alloc::AllocVar,
        fields::{emulated_fp::EmulatedFpVar, fp::FpVar},
        GR1CSVar,
    };

    #[test]
    fn test_pow_emulated_fp() {
        let cs = ConstraintSystem::<Fr>::new_ref();
        let base_value = Fq::from(5u64);
        let exponent_u128 = (1u128 << 119) + 12345u128;
        let exponent_bytes = exponent_u128.to_le_bytes();
        let exponent_value = Fr::from_le_bytes_mod_order(&exponent_bytes);

        let base = EmulatedFpVar::<Fq, Fr>::new_witness(cs.clone(), || Ok(base_value)).unwrap();
        let exponent = FpVar::<Fr>::new_witness(cs.clone(), || Ok(exponent_value)).unwrap();

        let result = pow_emulated_fp::<Fq, Fr>(&base, &exponent, 120).unwrap();

        assert!(cs.is_satisfied().unwrap());

        let expected = base_value.pow(exponent_value.into_bigint());
        assert_eq!(result.value().unwrap(), expected);
    }
}
