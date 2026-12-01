/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-!
# Reciprocal quadratic resolvents

An invertible element preserving an invertible form has reciprocal quadratic resolvents.

## i. Overview

For an element of a real star algebra, the quadratic test associated with a complex number
is a monic polynomial with real coefficients. Reversal interchanges its leading and constant
coefficients. The calculation works over any field with trivial involution.

## ii. Key results

- `isUnit_reciprocal_iff` transfers invertibility between a quadratic and its reversal.

## iii. Table of contents

- A. Reversal of a quadratic

## iv. References

None.
-/

@[expose] public section

namespace Algebra.ReciprocalQuadratic

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-! ## A. Reversal of a quadratic -/

/-- The monic quadratic evaluated at an element of a possibly noncommutative algebra. -/
def eval (a : A) (b c : K) := a ^ 2 - b • a + c • (1 : A)

/-- Evaluation commutes with any algebra homomorphism. -/
lemma map_eval {B : Type*} [Ring B] [Algebra K B] (f : A →ₐ[K] B) (a : A) (b c : K) :
    f (eval a b c) = eval (f a) b c := by simp [eval]

/-- Real and imaginary parts of a spectral parameter give a shifted-square expression. -/
lemma eval_shift (a : A) (r s : K) :
    eval a (2 * r) (r * r + s * s) = (r • 1 - a) ^ 2 + (s * s) • (1 : A) := by
  simp only [eval, pow_two, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, smul_sub, smul_smul, two_mul, add_smul]
  abel

/-- Multiplying by the form and the square of the evolution reverses the quadratic
under the adjoint relation. This identity also works for a degenerate form. -/
lemma reverse_identity {a l j : A} (h : l * j * a = j) (b : K) {c : K} (hc : c ≠ 0) :
    eval l b c * (j * a ^ 2) = c • (j * eval a (b / c) c⁻¹) := by
  have h₁ : l * (j * a ^ 2) = j * a := by
    simpa only [pow_two, mul_assoc] using congrArg (· * a) h
  have h₂ : l ^ 2 * (j * a ^ 2) = j := by rw [pow_two, mul_assoc, h₁, ← mul_assoc, h]
  have hb : c * (b / c) = b := by field_simp
  simp only [eval, add_mul, sub_mul, smul_mul_assoc, one_mul, h₁, h₂, mul_add,
    mul_sub, mul_smul_comm, mul_one, smul_add, smul_sub, smul_smul, hb,
    mul_inv_cancel₀ hc, one_smul]
  abel

variable [StarRing A] [StarRing K] [TrivialStar K] [StarModule K A]

/-- For an invertible evolution preserving an invertible form, a monic quadratic with
nonzero constant term is invertible exactly when its monic reciprocal is. -/
lemma isUnit_reciprocal_iff {a j : A} (ha : IsUnit a) (hj : IsUnit j)
    (h : star a * j * a = j) (b : K) {c : K} (hc : c ≠ 0) :
    IsUnit (eval a b c) ↔ IsUnit (eval a (b / c) c⁻¹) := by
  have he := reverse_identity h b hc
  have hs : star (eval a b c) = eval (star a) b c := by simp [eval]
  rw [← hs, Algebra.smul_def, ← mul_assoc (algebraMap K A c) j] at he
  obtain ⟨u, hu⟩ := hj.mul (ha.pow 2)
  obtain ⟨v, hv⟩ := ((isUnit_iff_ne_zero.mpr hc).map (algebraMap K A)).mul hj
  rw [← hu, ← hv] at he
  simpa only [Units.isUnit_mul_units, isUnit_star, Units.isUnit_units_mul] using
    (congrArg IsUnit he).to_iff

end Algebra.ReciprocalQuadratic
