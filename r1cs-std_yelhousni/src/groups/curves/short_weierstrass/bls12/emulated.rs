use ark_ec::short_weierstrass::{Affine as SWAffine, Projective as SWProjective, SWCurveConfig};
use ark_ec::{AffineRepr, CurveConfig, CurveGroup};
use ark_ff::{AdditiveGroup, Field, One, PrimeField, Zero};
use ark_relations::gr1cs::{ConstraintSystemRef, Namespace, SynthesisError};
use ark_std::borrow::Borrow;

use crate::{boolean::Boolean, fields::emulated_fp::EmulatedFpVar, prelude::*};

/// A projective representation of a G1 point over a non-native constraint field.
#[derive(Debug)]
#[must_use]
pub struct G1VarNonNative<P: ark_ec::bls12::Bls12Config, ConstraintF: PrimeField> {
    /// The x-coordinate.
    pub x: EmulatedFpVar<P::Fp, ConstraintF>,
    /// The y-coordinate.
    pub y: EmulatedFpVar<P::Fp, ConstraintF>,
    /// The z-coordinate.
    pub z: EmulatedFpVar<P::Fp, ConstraintF>,
}

impl<P: ark_ec::bls12::Bls12Config, ConstraintF: PrimeField> Clone
    for G1VarNonNative<P, ConstraintF>
{
    fn clone(&self) -> Self {
        Self {
            x: self.x.clone(),
            y: self.y.clone(),
            z: self.z.clone(),
        }
    }
}

impl<P: ark_ec::bls12::Bls12Config, ConstraintF: PrimeField> G1VarNonNative<P, ConstraintF> {
    /// Constructs a new point from projective coordinates.
    pub fn new(
        x: EmulatedFpVar<P::Fp, ConstraintF>,
        y: EmulatedFpVar<P::Fp, ConstraintF>,
        z: EmulatedFpVar<P::Fp, ConstraintF>,
    ) -> Self {
        Self { x, y, z }
    }

    /// Returns the identity element of the group.
    pub fn zero() -> Self {
        Self {
            x: EmulatedFpVar::zero(),
            y: EmulatedFpVar::one(),
            z: EmulatedFpVar::zero(),
        }
    }

    /// Computes the negation of this point.
    pub fn negate(&self) -> Result<Self, SynthesisError> {
        Ok(Self {
            x: self.x.clone(),
            y: self.y.negate()?,
            z: self.z.clone(),
        })
    }

    /// Performs point doubling.
    pub fn double(&self) -> Result<Self, SynthesisError> {
        let three_b_native = <P::G1Config as SWCurveConfig>::COEFF_B.double()
            + &<P::G1Config as SWCurveConfig>::COEFF_B;
        let three_b = EmulatedFpVar::constant(three_b_native);

        let xx = self.x.square()?; // 1
        let yy = self.y.square()?; // 2
        let zz = self.z.square()?; // 3
        let xy2 = (&self.x * &self.y).double()?; // 4, 5
        let xz2 = (&self.x * &self.z).double()?; // 6, 7

        let axz2 = mul_by_coeff_a::<P, ConstraintF>(&xz2);

        let bzz3_part = &axz2 + &zz * &three_b; // 9, 10
        let yy_m_bzz3 = &yy - &bzz3_part; // 11
        let yy_p_bzz3 = &yy + &bzz3_part; // 12
        let y_frag = &yy_p_bzz3 * &yy_m_bzz3; // 13
        let x_frag = &yy_m_bzz3 * &xy2; // 14

        let bxz3 = &xz2 * &three_b; // 15
        let azz = mul_by_coeff_a::<P, ConstraintF>(&zz); // 16
        let b3_xz_pairs = mul_by_coeff_a::<P, ConstraintF>(&(&xx - &azz)) + &bxz3; // 15, 16, 17, 18, 19
        let xx3 = xx.double()? + &xx; // 23, 24
        let xx3_p_azz = (&xx3 + &azz) * &b3_xz_pairs; // 25

        let y = y_frag + &xx3_p_azz; // 26, 27
        let yz2 = (&self.y * &self.z).double()?; // 28, 29
        let x = x_frag - &(&b3_xz_pairs * &yz2); // 30, 31
        let z = (yz2 * &yy).double()?.double()?; // 32, 33, 34

        Ok(Self::new(x, y, z))
    }

    /// Doubles the point in-place.
    pub fn double_in_place(&mut self) -> Result<(), SynthesisError> {
        *self = self.double()?;
        Ok(())
    }

    /// Adds `other` to `self` using a complete addition formula.
    pub fn add(&self, other: &Self) -> Result<Self, SynthesisError> {
        let three_b_native = <P::G1Config as SWCurveConfig>::COEFF_B.double()
            + &<P::G1Config as SWCurveConfig>::COEFF_B;
        let three_b = EmulatedFpVar::constant(three_b_native);

        let (x1, y1, z1) = (&self.x, &self.y, &self.z);
        let (x2, y2, z2) = (&other.x, &other.y, &other.z);

        let xx = x1 * x2; // 1
        let yy = y1 * y2; // 2
        let zz = z1 * z2; // 3
        let xy_pairs = ((x1 + y1) * &(x2 + y2)) - (&xx + &yy); // 4-8
        let xz_pairs = ((x1 + z1) * &(x2 + z2)) - (&xx + &zz); // 9-13
        let yz_pairs = ((y1 + z1) * &(y2 + z2)) - (&yy + &zz); // 14-18

        let axz = mul_by_coeff_a::<P, ConstraintF>(&xz_pairs); // 19
        let bzz3_part = &axz + &zz * &three_b; // 20, 21

        let yy_m_bzz3 = &yy - &bzz3_part; // 22
        let yy_p_bzz3 = &yy + &bzz3_part; // 23

        let azz = mul_by_coeff_a::<P, ConstraintF>(&zz);
        let xx3 = xx.double()? + &xx; // 25, 26
        let xx3_p_azz = &xx3 + &azz; // 27, 29

        let bxz3 = &xz_pairs * &three_b; // 28
        let b3_xz_pairs = mul_by_coeff_a::<P, ConstraintF>(&(&xx - &azz)) + &bxz3; // 30-32

        let x = (&yy_m_bzz3 * &xy_pairs) - &yz_pairs * &b3_xz_pairs; // 35, 39, 40
        let y = (&yy_p_bzz3 * &yy_m_bzz3) + &(&xx3_p_azz * &b3_xz_pairs); // 24, 36-38
        let z = (&yy_p_bzz3 * &yz_pairs) + &xy_pairs * xx3_p_azz; // 41-43

        Ok(Self::new(x, y, z))
    }

    /// Adds `other` in-place.
    pub fn add_in_place(&mut self, other: &Self) -> Result<(), SynthesisError> {
        *self = self.add(other)?;
        Ok(())
    }

    /// Performs a little-endian double-and-add scalar multiplication.
    pub fn scalar_mul_le<'a, I>(&self, bits: I) -> Result<Self, SynthesisError>
    where
        I: IntoIterator<Item = &'a Boolean<ConstraintF>>,
    {
        let mut bits_vec: Vec<Boolean<ConstraintF>> = bits.into_iter().cloned().collect();
        if bits_vec.is_empty() {
            return Ok(Self::zero());
        }

        // Remove leading constant zeros to save work.
        while matches!(bits_vec.last(), Some(Boolean::Constant(false))) {
            bits_vec.pop();
        }

        if bits_vec.is_empty() {
            return Ok(Self::zero());
        }

        let mut result = Self::zero();
        let mut multiple = self.clone();
        for bit in bits_vec.iter() {
            let tmp = result.add(&multiple)?;
            result = Self::select(bit, &tmp, &result)?;
            multiple.double_in_place()?;
        }
        Ok(result)
    }

    /// Multiplies by a scalar provided as an emulated field element.
    pub fn scalar_mul(
        &self,
        scalar: &EmulatedFpVar<<P::G1Config as CurveConfig>::ScalarField, ConstraintF>,
    ) -> Result<Self, SynthesisError> {
        let bits = scalar.to_bits_le()?;
        self.scalar_mul_le(bits.iter())
    }

    fn select(
        cond: &Boolean<ConstraintF>,
        true_value: &Self,
        false_value: &Self,
    ) -> Result<Self, SynthesisError> {
        let x = cond.select(&true_value.x, &false_value.x)?;
        let y = cond.select(&true_value.y, &false_value.y)?;
        let z = cond.select(&true_value.z, &false_value.z)?;
        Ok(Self::new(x, y, z))
    }
}

impl<P: ark_ec::bls12::Bls12Config, ConstraintF: PrimeField> GR1CSVar<ConstraintF>
    for G1VarNonNative<P, ConstraintF>
{
    type Value = SWProjective<P::G1Config>;

    fn cs(&self) -> ConstraintSystemRef<ConstraintF> {
        self.x.cs().or(self.y.cs()).or(self.z.cs())
    }

    fn value(&self) -> Result<Self::Value, SynthesisError> {
        let x = self.x.value()?;
        let y = self.y.value()?;
        let z = self.z.value()?;

        let result = if let Some(z_inv) = z.inverse() {
            let x_affine = x * &z_inv;
            let y_affine = y * &z_inv;
            SWAffine::<P::G1Config>::new(x_affine, y_affine)
        } else {
            SWAffine::<P::G1Config>::identity()
        };

        Ok(result.into())
    }
}

impl<P: ark_ec::bls12::Bls12Config, ConstraintF: PrimeField>
    AllocVar<SWProjective<P::G1Config>, ConstraintF> for G1VarNonNative<P, ConstraintF>
{
    fn new_variable<T: Borrow<SWProjective<P::G1Config>>>(
        cs: impl Into<Namespace<ConstraintF>>,
        f: impl FnOnce() -> Result<T, SynthesisError>,
        mode: AllocationMode,
    ) -> Result<Self, SynthesisError> {
        let ns = cs.into();
        let cs = ns.cs();

        let affine = f().map(|g| g.borrow().into_affine());

        let x = EmulatedFpVar::new_variable(
            ark_relations::ns!(cs, "x"),
            || {
                affine
                    .as_ref()
                    .map(|p| if p.is_zero() { P::Fp::zero() } else { p.x })
                    .map_err(|_| SynthesisError::AssignmentMissing)
            },
            mode,
        )?;

        let y = EmulatedFpVar::new_variable(
            ark_relations::ns!(cs, "y"),
            || {
                affine
                    .as_ref()
                    .map(|p| if p.is_zero() { P::Fp::one() } else { p.y })
                    .map_err(|_| SynthesisError::AssignmentMissing)
            },
            mode,
        )?;

        let z = EmulatedFpVar::new_variable(
            ark_relations::ns!(cs, "z"),
            || {
                affine
                    .as_ref()
                    .map(|p| {
                        if p.is_zero() {
                            P::Fp::zero()
                        } else {
                            P::Fp::one()
                        }
                    })
                    .map_err(|_| SynthesisError::AssignmentMissing)
            },
            mode,
        )?;

        let point = Self::new(x, y, z);

        if mode != AllocationMode::Constant {
            point.enforce_on_curve()?;
        }

        Ok(point)
    }
}

impl<P: ark_ec::bls12::Bls12Config, ConstraintF: PrimeField> G1VarNonNative<P, ConstraintF> {
    fn enforce_on_curve(&self) -> Result<(), SynthesisError> {
        // Enforce that Y^2 * Z = X^3 + aXZ^2 + bZ^3
        let x2 = self.x.square()?;
        let y2 = self.y.square()?;
        let z2 = self.z.square()?;
        let z3 = &z2 * &self.z;

        let lhs = &y2 * &self.z;

        let xz2 = &self.x * &z2;
        let axz2 = mul_by_coeff_a::<P, ConstraintF>(&xz2);
        let x3 = &x2 * &self.x;
        let bz3 = EmulatedFpVar::constant(<P::G1Config as SWCurveConfig>::COEFF_B) * z3;

        let rhs = x3 + &axz2 + &bz3;
        lhs.enforce_equal(&rhs)
    }
}

fn mul_by_coeff_a<P, ConstraintF>(
    f: &EmulatedFpVar<P::Fp, ConstraintF>,
) -> EmulatedFpVar<P::Fp, ConstraintF>
where
    P: ark_ec::bls12::Bls12Config,
    ConstraintF: PrimeField,
{
    if <P::G1Config as SWCurveConfig>::COEFF_A.is_zero() {
        EmulatedFpVar::zero()
    } else {
        f.clone() * EmulatedFpVar::constant(<P::G1Config as SWCurveConfig>::COEFF_A)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ark_bls12_381::{Config as Bls12_381, Fr as ConstraintField, G1Projective};
    use ark_ec::PrimeGroup;
    use ark_relations::gr1cs::ConstraintSystem;

    #[test]
    fn test_non_native_add_and_scalar_mul() {
        let cs = ConstraintSystem::<ConstraintField>::new_ref();

        let p_native = G1Projective::generator();
        let q_native = G1Projective::generator().double();

        let p = G1VarNonNative::<Bls12_381, ConstraintField>::new_witness(cs.clone(), || {
            Ok(p_native.clone())
        })
        .unwrap();
        let q = G1VarNonNative::<Bls12_381, ConstraintField>::new_witness(cs.clone(), || {
            Ok(q_native.clone())
        })
        .unwrap();

        let sum_var = p.add(&q).unwrap();
        let sum_val = sum_var.value().unwrap();
        assert_eq!(sum_val, p_native + q_native);

        type G1Curve = <Bls12_381 as ark_ec::bls12::Bls12Config>::G1Config;
        type ScalarField = <G1Curve as ark_ec::CurveConfig>::ScalarField;
        let scalar = ScalarField::from(5000u64);
        let scalar_var = EmulatedFpVar::<ScalarField, ConstraintField>::constant(scalar);

        let mul_var = p.scalar_mul(&scalar_var).unwrap();
        let mul_val = mul_var.value().unwrap();
        assert_eq!(mul_val, p_native * scalar);

        assert!(cs.is_satisfied().unwrap());
    }
}
