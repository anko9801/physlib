/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Unbounded.Existence.StoneReconstruction

/-!

# Uniqueness of the spectral measure

A self-adjoint operator has exactly one spectral measure resolving it together with its domain.

## i. Overview

Two spectral measures `μ` and `ν` resolving the same self-adjoint operator `T` give unitary groups
`exp(i t T)` whose orbits solve the same evolution equation, so the groups are equal. For a vector
`x`, the norms `‖x + a exp(i t T) x‖²` are integrals of `|1 + a e^{i t λ}|²` against the diagonal
measures `μₓ` and `νₓ`, so these measures have the same characteristic function and are equal.
A spectral measure is determined by its diagonal measures, hence `μ = ν`. Together with the
existence result `unboundedSpectralTheorem`, this gives the spectral theorem with uniqueness.

## ii. Key results

- `DomainAwareSelfAdjointSpectralTheorem.expUnitaryGroup_eq` : two resolutions of `T` have the same
  unitary group.
- `WOTSpectralMeasure.ext_of_diagonalMeasure_eq` : a spectral measure is determined by its diagonal
  measures.
- `DomainAwareSelfAdjointSpectralTheorem.spectralMeasure_eq` : two resolutions of `T` have the same
  spectral measure.
- `unboundedSpectralTheorem_existsUnique` : **the spectral theorem** with uniqueness.

## iii. Table of contents

- A. The unitary group of a resolution
- B. Characteristic functions of the diagonal measures
- C. Diagonal measures determine a spectral measure
- D. Uniqueness

## iv. References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Theorem VIII.6.

-/

@[expose] public section

noncomputable section

namespace PhyslibAlpha.ProbabilisticTheory

open MeasureTheory
open scoped InnerProductSpace
open QuantumMechanics.WOTSpectralMeasure

namespace QuantumMechanics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →ₗ.[ℂ] H}
variable {μS νS : QuantumMechanics.WOTSpectralMeasure ℝ H}

/-!

## A. The unitary group of a resolution

-/

namespace DomainAwareSelfAdjointSpectralTheorem

/-- The orbit of a domain vector solves `w' = i T w`. -/
lemma expUnitaryGroup_hasDerivAt_generator (D : DomainAwareSelfAdjointSpectralTheorem T μS)
    (x : T.domain) (s : ℝ) :
    HasDerivAt (fun t : ℝ => D.expUnitaryGroup t (x : H))
      (Complex.I • T ⟨D.expUnitaryGroup s (x : H), D.expUnitaryGroup_translate_mem x s⟩) s := by
  rw [D.expUnitaryGroup_translate x s, ← map_smul]
  exact D.expUnitaryGroup_hasDerivAt x s

/-- Two resolutions of `T` give the same orbits of domain vectors. -/
lemma expUnitaryGroup_eq_of_mem_domain (D : DomainAwareSelfAdjointSpectralTheorem T μS)
    (E : DomainAwareSelfAdjointSpectralTheorem T νS) (x : T.domain) (t : ℝ) :
    D.expUnitaryGroup t (x : H) = E.expUnitaryGroup t (x : H) := by
  refine hasDerivAt_generator_unique (LinearPMap.IsSelfAdjoint.isSymmetric D.isSelfAdjoint)
    (D.expUnitaryGroup_translate_mem x) (E.expUnitaryGroup_translate_mem x)
    (D.expUnitaryGroup_hasDerivAt_generator x) (E.expUnitaryGroup_hasDerivAt_generator x) ?_ t
  rw [D.expUnitaryGroup_zero, E.expUnitaryGroup_zero]

/-- Two resolutions of `T` have the same unitary group. -/
lemma expUnitaryGroup_eq (D : DomainAwareSelfAdjointSpectralTheorem T μS)
    (E : DomainAwareSelfAdjointSpectralTheorem T νS) (t : ℝ) (y : H) :
    D.expUnitaryGroup t y = E.expUnitaryGroup t y := by
  have h := Continuous.ext_on D.isSelfAdjoint.dense_domain
    (ContinuousLinearMapWOT.toCLM (D.expUnitaryGroup t)).continuous
    (ContinuousLinearMapWOT.toCLM (E.expUnitaryGroup t)).continuous
    (fun x hx => D.expUnitaryGroup_eq_of_mem_domain E ⟨x, hx⟩ t)
  exact congrFun h y

end DomainAwareSelfAdjointSpectralTheorem

/-!

## B. Characteristic functions of the diagonal measures

-/

namespace WOTSpectralMeasure

/-- `∫ |1 + a e^{i t λ}|² dμₓ = ‖x + a exp(i t T) x‖²`. -/
lemma integral_norm_one_add_smul_expFunction_sq (μ : WOTSpectralMeasure ℝ H) (a : ℂ) (t : ℝ)
    (x : H) :
    ∫ r, ‖1 + a * expFunction t r‖ ^ 2 ∂μ.diagonalMeasure x =
      ‖x + a • expIntegral μ t x‖ ^ 2 := by
  have hm : Measurable fun r => 1 + a * expFunction t r :=
    measurable_const.add (measurable_const.mul (expFunction_measurable t))
  have hb : ∃ C, ∀ r, ‖1 + a * expFunction t r‖ ≤ C :=
    ⟨1 + ‖a‖, fun r => (norm_add_le _ _).trans (by
      rw [norm_one, norm_mul, expFunction_modulus, mul_one])⟩
  have hB : μ.boundedIntegral (fun r => 1 + a * expFunction t r) hm hb =
      1 + a • expIntegral μ t := by
    calc
      _ = μ.boundedIntegral ((fun _ => (1 : ℂ)) + fun r => a * expFunction t r)
          (measurable_const.add (measurable_const.mul (expFunction_measurable t))) hb :=
        boundedIntegral_congr μ _ _ _ _ fun _ => rfl
      _ = _ := by
        rw [boundedIntegral_add μ (f := fun _ => (1 : ℂ)) (g := fun r => a * expFunction t r)
          measurable_const (measurable_const.mul (expFunction_measurable t))
          ⟨‖(1 : ℂ)‖, fun _ => le_rfl⟩
          ⟨‖a‖, fun r => by rw [norm_mul, expFunction_modulus, mul_one]⟩, boundedIntegral_const,
          boundedIntegral_smul, one_smul]
        rfl
  rw [← boundedIntegral_norm_sq_eq_integral μ hm hb, hB]
  rfl

lemma integrable_norm_one_add_smul_expFunction_sq (μ : WOTSpectralMeasure ℝ H) (a : ℂ) (t : ℝ)
    (x : H) :
    Integrable (fun r => ‖1 + a * expFunction t r‖ ^ 2) (μ.diagonalMeasure x) := by
  refine Integrable.of_bound ((measurable_const.add (measurable_const.mul
    (expFunction_measurable t))).norm.pow_const 2).aestronglyMeasurable ((1 + ‖a‖) ^ 2)
    (ae_of_all _ fun r => ?_)
  rw [norm_pow, norm_norm]
  gcongr
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, expFunction_modulus, mul_one]

/-- The real part of `a e^{i t λ}` integrates to a quantity fixed by the unitary group. -/
lemma integral_re_smul_expFunction (μ : WOTSpectralMeasure ℝ H) (a : ℂ) (t : ℝ) (x : H) :
    ∫ r, (a * expFunction t r).re ∂μ.diagonalMeasure x =
      (‖x + a • expIntegral μ t x‖ ^ 2 - ‖x + (-a) • expIntegral μ t x‖ ^ 2) / 4 := by
  have h (r : ℝ) : (a * expFunction t r).re =
      (‖1 + a * expFunction t r‖ ^ 2 - ‖1 + -a * expFunction t r‖ ^ 2) / 4 := by
    rw [neg_mul, ← sub_eq_add_neg, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
      Complex.mul_im, zero_add, Complex.sub_re, Complex.sub_im, zero_sub, neg_add_rev]
    ring
  simp_rw [h]
  rw [integral_div, integral_sub (integrable_norm_one_add_smul_expFunction_sq μ a t x)
    (integrable_norm_one_add_smul_expFunction_sq μ (-a) t x),
    integral_norm_one_add_smul_expFunction_sq, integral_norm_one_add_smul_expFunction_sq]

lemma integrable_expFunction (μ : WOTSpectralMeasure ℝ H) (t : ℝ) (x : H) :
    Integrable (expFunction t) (μ.diagonalMeasure x) :=
  Integrable.of_bound (expFunction_measurable t).aestronglyMeasurable 1
    (ae_of_all _ fun r => (expFunction_modulus t r).le)

/-- Spectral measures with the same unitary group have diagonal measures with the same
characteristic function. -/
lemma charFun_diagonalMeasure_eq {μ ν : WOTSpectralMeasure ℝ H}
    (h : ∀ t y, expIntegral μ t y = expIntegral ν t y) (x : H) :
    charFun (μ.diagonalMeasure x) = charFun (ν.diagonalMeasure x) := by
  funext t
  have he : (fun r : ℝ => Complex.exp (t * r * Complex.I)) = expFunction t := by
    funext r
    simp [expFunction]
  have hre (κ : WOTSpectralMeasure ℝ H) :
      ∫ r, (expFunction t r).re ∂κ.diagonalMeasure x =
        ∫ r, ((1 : ℂ) * expFunction t r).re ∂κ.diagonalMeasure x := by
    simp
  have him (κ : WOTSpectralMeasure ℝ H) :
      ∫ r, (expFunction t r).im ∂κ.diagonalMeasure x =
        ∫ r, (-Complex.I * expFunction t r).re ∂κ.diagonalMeasure x := by
    simp
  rw [charFun_apply_real, charFun_apply_real, he,
    ← integral_re_add_im (integrable_expFunction μ t x),
    ← integral_re_add_im (integrable_expFunction ν t x)]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex]
  rw [hre, hre, him, him,
    integral_re_smul_expFunction, integral_re_smul_expFunction, integral_re_smul_expFunction,
    integral_re_smul_expFunction, h]

/-- Spectral measures with the same unitary group have the same diagonal measures. -/
lemma diagonalMeasure_eq_of_expIntegral_eq {μ ν : WOTSpectralMeasure ℝ H}
    (h : ∀ t y, expIntegral μ t y = expIntegral ν t y) (x : H) :
    μ.diagonalMeasure x = ν.diagonalMeasure x :=
  Measure.ext_of_charFun (charFun_diagonalMeasure_eq h x)

/-!

## C. Diagonal measures determine a spectral measure

-/

/-- `⟪x, μ S x⟫ = ‖μ S x‖²`. -/
lemma inner_apply_self_eq_norm_sq {α : Type*} [MeasurableSpace α] (μ : WOTSpectralMeasure α H)
    (S : Set α) (x : H) :
    ⟪x, μ S x⟫_ℂ = ((‖μ S x‖ ^ 2 : ℝ) : ℂ) := by
  rw [μ.inner_eq_inner_projection, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- A spectral measure is determined by its diagonal measures. -/
lemma ext_of_diagonalMeasure_eq {α : Type*} [MeasurableSpace α] {μ ν : WOTSpectralMeasure α H}
    (h : ∀ x, μ.diagonalMeasure x = ν.diagonalMeasure x) : μ = ν := by
  refine ext_of_scalarMeasure_eq fun x y => VectorMeasure.ext fun S hS => ?_
  have hop : ContinuousLinearMapWOT.toCLM (μ S) = ContinuousLinearMapWOT.toCLM (ν S) := by
    refine ContinuousLinearMap.coe_injective ((ext_inner_map _ _).mp fun v => ?_)
    have hv := h v
    rw [Measure.ext_iff] at hv
    have hn := hv S hS
    rw [μ.diagonalMeasure_apply_eq_norm_sq v S hS, ν.diagonalMeasure_apply_eq_norm_sq v S hS,
      ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at hn
    rw [← inner_conj_symm, ← inner_conj_symm (𝕜 := ℂ) (ContinuousLinearMap.toLinearMap _ v)]
    change (starRingEnd ℂ) ⟪v, μ S v⟫_ℂ = (starRingEnd ℂ) ⟪v, ν S v⟫_ℂ
    rw [inner_apply_self_eq_norm_sq, inner_apply_self_eq_norm_sq, hn]
  rw [scalarMeasure_apply, scalarMeasure_apply]
  exact congrArg (fun A : H →L[ℂ] H => ⟪y, A x⟫_ℂ) hop

end WOTSpectralMeasure

/-!

## D. Uniqueness

-/

namespace DomainAwareSelfAdjointSpectralTheorem

/-- Two spectral measures resolving the same self-adjoint operator together with its domain are
equal. -/
lemma spectralMeasure_eq (D : DomainAwareSelfAdjointSpectralTheorem T μS)
    (E : DomainAwareSelfAdjointSpectralTheorem T νS) : μS = νS :=
  WOTSpectralMeasure.ext_of_diagonalMeasure_eq
    (WOTSpectralMeasure.diagonalMeasure_eq_of_expIntegral_eq (D.expUnitaryGroup_eq E))

end DomainAwareSelfAdjointSpectralTheorem

/-- **The spectral theorem.** A self-adjoint operator `T` has a unique spectral measure `μ` on `ℝ`
resolving it together with its domain: `⟪y, T x⟫ = ∫ λ d⟪y, μ x⟫` for `x` in the domain of `T`,
and the domain of `T` is the set of vectors `x` with `∫ λ² dμₓ < ∞`. -/
theorem unboundedSpectralTheorem_existsUnique (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) :
    ∃! μS : WOTSpectralMeasure ℝ H, Nonempty (DomainAwareSelfAdjointSpectralTheorem T μS) :=
  ⟨cayleyRealSpectralMeasure T hT, ⟨unboundedSpectralTheorem T hT⟩,
    fun _ ⟨E⟩ => E.spectralMeasure_eq (unboundedSpectralTheorem T hT)⟩

end QuantumMechanics

end PhyslibAlpha.ProbabilisticTheory

end
