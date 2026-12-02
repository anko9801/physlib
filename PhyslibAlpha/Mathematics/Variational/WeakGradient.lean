/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Weak gradients in `L²` and cutoff localization

A function `u ∈ L²(E)` has weak gradient `g ∈ L²(E; E)` if `∫ u ∂ᵥφ = -∫ ⟪g, v⟫ φ` for every
smooth compactly supported test function `φ` and every direction `v`. These pairs are the
elements of `H¹(E)`. Multiplying by a smooth cutoff with bounded gradient preserves this
class, with the product rule for the weak gradient.

## i. Overview

The concentration-compactness method splits a function of `H¹(ℝ^d)` into a piece near the
concentration point and a piece far away, using a partition `χ₁² + χ₂² = 1`. The product
rule gives the weak gradients of the pieces, and the IMS localization formula
`|∇(χ₁ u)|² + |∇(χ₂ u)|² = |∇u|² + (|∇χ₁|² + |∇χ₂|²) u²` holds pointwise. Integrating it
shows that the kinetic energy splits up to an error controlled by the gradients of the
cutoffs, which tends to zero when the cutoffs are stretched to large radii.

## ii. Key results

- `HasWeakGrad` : `g` is a weak gradient of `u`, both in `L²`.
- `HasWeakGrad.mul_left` : the product rule for a smooth cutoff with bounded gradient.
- `norm_sq_add_norm_sq_localized` : the pointwise IMS localization formula.
- `smul_gradient_add_smul_gradient` : `χ₁ ∇χ₁ + χ₂ ∇χ₂ = 0` for `χ₁² + χ₂² = 1`.
- `HasWeakGrad.integral_localized` : the integrated IMS localization bound.

## iii. Table of contents

- A. Weak gradients
- B. The product rule for cutoffs
- C. IMS localization

## iv. References

- E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS (2001), Ch. 6–7.
- P.-L. Lions, *The concentration-compactness principle in the calculus of variations. The
  locally compact case. Part I*, Ann. Inst. H. Poincaré Anal. Non Linéaire 1 (1984), 109–145.
-/

@[expose] public noncomputable section

namespace ConcentrationCompactness

open MeasureTheory InnerProductSpace
open scoped ContDiff Gradient RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## A. Weak gradients -/

/-- `g` is a weak gradient of `u` in `L²`: both are square integrable and
`∫ u ∂ᵥφ = -∫ ⟪g, v⟫ φ` for every smooth compactly supported `φ` and every direction `v`. -/
structure HasWeakGrad (u : E → ℝ) (g : E → E) : Prop where
  /-- The function is square integrable. -/
  memLp : MemLp u 2
  /-- The weak gradient is square integrable. -/
  memLp_grad : MemLp g 2
  /-- Integration by parts against test functions. -/
  integral_eq : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : E,
    ∫ x, u x * fderiv ℝ φ x v = -∫ x, ⟪g x, v⟫ * φ x

/-- A square-integrable function is integrable against a continuous compactly supported
function. -/
lemma integrable_mul_of_memLp_two {u φ : E → ℝ} (hu : MemLp u 2) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) : Integrable (fun x => u x * φ x) := by
  simpa [smul_eq_mul] using
    (hu.locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport hφ hφc

/-- The inner product of a square-integrable vector field with a fixed vector is square
integrable. -/
lemma MemLp.inner_const {g : E → E} (hg : MemLp g 2) (v : E) : MemLp (fun x => ⟪g x, v⟫) 2 :=
  hg.of_le_mul (c := ‖v‖) (hg.aestronglyMeasurable.inner aestronglyMeasurable_const)
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, mul_comm]; exact abs_real_inner_le_norm _ _)

/-! ## B. The product rule for cutoffs -/

omit [MeasurableSpace E] [BorelSpace E] in
lemma inner_gradient_eq_fderiv (χ : E → ℝ) (x v : E) : ⟪∇ χ x, v⟫ = fderiv ℝ χ x v := by
  rw [← toDual_apply_apply, toDual_gradient]

omit [MeasurableSpace E] [BorelSpace E] in
lemma continuous_gradient {χ : E → ℝ} (hχ : ContDiff ℝ 1 χ) : Continuous (∇ χ) := by
  have : ∇ χ = fun x => (toDual ℝ E).symm (fderiv ℝ χ x) := by
    funext x; rw [← toDual_gradient, LinearIsometryEquiv.symm_apply_apply]
  rw [this]
  exact (toDual ℝ E).symm.continuous.comp (hχ.continuous_fderiv one_ne_zero)

variable {u : E → ℝ} {g : E → E}

/-- The product rule: multiplying by a smooth function `χ` with `|χ| ≤ C` and `‖∇χ‖ ≤ C`
gives the weak gradient `χ g + u ∇χ`. -/
theorem HasWeakGrad.mul_left (h : HasWeakGrad u g) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {C : ℝ} (hχb : ∀ x, |χ x| ≤ C) (hχ'b : ∀ x, ‖∇ χ x‖ ≤ C) :
    HasWeakGrad (fun x => χ x * u x) (fun x => χ x • g x + u x • ∇ χ x) := by
  have hχc : Continuous χ := hχ.continuous
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by exact_mod_cast le_top)
  have hgc : Continuous (∇ χ) := continuous_gradient hχ1
  refine ⟨?_, ?_, ?_⟩
  · refine h.memLp.of_le_mul (c := C)
      (hχc.aestronglyMeasurable.mul h.memLp.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs (χ x)]; gcongr; exact hχb x
  · refine MemLp.add ?_ ?_
    · refine h.memLp_grad.of_le_mul (c := C)
        (hχc.aestronglyMeasurable.smul h.memLp_grad.aestronglyMeasurable) ?_
      exact Filter.Eventually.of_forall fun x => by
        rw [norm_smul, Real.norm_eq_abs (χ x)]; gcongr; exact hχb x
    · refine h.memLp.of_le_mul (c := C)
        (h.memLp.aestronglyMeasurable.smul hgc.aestronglyMeasurable) ?_
      exact Filter.Eventually.of_forall fun x => by
        rw [norm_smul, mul_comm]; gcongr; exact hχ'b x
  · intro φ hφ hφc v
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
    have hψ : ContDiff ℝ ∞ (χ * φ) := hχ.mul hφ
    have hψc : HasCompactSupport (χ * φ) := hφc.mul_left
    have hderiv : ∀ x, fderiv ℝ (χ * φ) x v = χ x * fderiv ℝ φ x v + φ x * fderiv ℝ χ x v :=
      fun x => by
        rw [fderiv_mul (hχ1.differentiable one_ne_zero x) (hφ1.differentiable one_ne_zero x)]
        simp
    have key := h.integral_eq _ hψ hψc v
    simp only [hderiv, Pi.mul_apply] at key
    have hdφ : Continuous fun x => fderiv ℝ φ x v :=
      (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdφc : HasCompactSupport fun x => fderiv ℝ φ x v :=
      (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] ℝ => L v) (by simp)
    have hdχ : Continuous fun x => fderiv ℝ χ x v :=
      (hχ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have i1 : Integrable fun x => u x * (χ x * fderiv ℝ φ x v) :=
      integrable_mul_of_memLp_two h.memLp (hχc.mul hdφ) hdφc.mul_left
    have i2 : Integrable fun x => u x * (φ x * fderiv ℝ χ x v) :=
      integrable_mul_of_memLp_two h.memLp (hφ.continuous.mul hdχ) hφc.mul_right
    have i3 : Integrable fun x => ⟪g x, v⟫ * (χ x * φ x) :=
      integrable_mul_of_memLp_two (h.memLp_grad.inner_const v) (hχc.mul hφ.continuous)
        hφc.mul_left
    have e1 : ∫ x, u x * (χ x * fderiv ℝ φ x v + φ x * fderiv ℝ χ x v) =
        (∫ x, u x * (χ x * fderiv ℝ φ x v)) + ∫ x, u x * (φ x * fderiv ℝ χ x v) := by
      rw [← integral_add i1 i2]; congr 1; funext x; ring
    have e2 : ∫ x, ⟪χ x • g x + u x • ∇ χ x, v⟫ * φ x =
        (∫ x, ⟪g x, v⟫ * (χ x * φ x)) + ∫ x, u x * (φ x * fderiv ℝ χ x v) := by
      rw [← integral_add i3 i2]; congr 1; funext x
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_gradient_eq_fderiv]; ring
    rw [e2]
    have e3 : ∫ x, χ x * u x * fderiv ℝ φ x v = ∫ x, u x * (χ x * fderiv ℝ φ x v) := by
      congr 1; funext x; ring
    rw [e3]
    linarith

/-! ## C. IMS localization -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The pointwise IMS localization formula: for `χ₁² + χ₂² = 1` with
`χ₁ ∇χ₁ + χ₂ ∇χ₂ = 0`, the localized gradients satisfy
`|χ₁ g + u ∇χ₁|² + |χ₂ g + u ∇χ₂|² = |g|² + (|∇χ₁|² + |∇χ₂|²) u²`. -/
lemma norm_sq_add_norm_sq_localized (a b u : ℝ) (g p q : E) (habc : a ^ 2 + b ^ 2 = 1)
    (hpq : a • p + b • q = 0) :
    ‖a • g + u • p‖ ^ 2 + ‖b • g + u • q‖ ^ 2 = ‖g‖ ^ 2 + (‖p‖ ^ 2 + ‖q‖ ^ 2) * u ^ 2 := by
  have hcross : a * ⟪p, g⟫ + b * ⟪q, g⟫ = 0 := by
    have := congrArg (fun w => ⟪w, g⟫) hpq
    simpa [inner_add_left, real_inner_smul_left] using this
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm p g, real_inner_comm q g]
  linear_combination ⟪g, g⟫ * habc + 2 * u * hcross

omit [MeasurableSpace E] [BorelSpace E] in
/-- For a partition `χ₁² + χ₂² = 1`, differentiating gives `χ₁ ∇χ₁ + χ₂ ∇χ₂ = 0`. -/
lemma smul_gradient_add_smul_gradient {χ₁ χ₂ : E → ℝ} (h₁ : ContDiff ℝ 1 χ₁)
    (h₂ : ContDiff ℝ 1 χ₂) (h : ∀ x, χ₁ x ^ 2 + χ₂ x ^ 2 = 1) (x : E) :
    χ₁ x • ∇ χ₁ x + χ₂ x • ∇ χ₂ x = 0 := by
  have d₁ := (h₁.differentiable one_ne_zero x).hasFDerivAt
  have d₂ := (h₂.differentiable one_ne_zero x).hasFDerivAt
  have hd := (d₁.mul d₁).add (d₂.mul d₂)
  have hfun : χ₁ * χ₁ + χ₂ * χ₂ = fun _ => (1 : ℝ) := by
    funext y; simp only [Pi.add_apply, Pi.mul_apply]; rw [← h y]; ring
  rw [hfun] at hd
  have h0 := hd.unique (hasFDerivAt_const 1 x)
  refine ext_inner_right ℝ fun v => ?_
  have := congrArg (fun L : E →L[ℝ] ℝ => L v) h0
  simp only [add_apply, smul_apply, smul_eq_mul,
    zero_apply] at this
  rw [inner_zero_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_gradient_eq_fderiv, inner_gradient_eq_fderiv]
  linarith

/-- The integrated IMS localization formula: for a smooth partition `χ₁² + χ₂² = 1` whose
pieces have gradients bounded by `L`, the localized pieces of `u` have weak gradients whose
squared `L²` norms add up to that of `∇u` plus an error at most `2 L² ‖u‖₂²`. -/
theorem HasWeakGrad.integral_localized (h : HasWeakGrad u g) {χ₁ χ₂ : E → ℝ}
    (h₁ : ContDiff ℝ ∞ χ₁) (h₂ : ContDiff ℝ ∞ χ₂) (hχ : ∀ x, χ₁ x ^ 2 + χ₂ x ^ 2 = 1)
    {L : ℝ} (hL₁ : ∀ x, ‖∇ χ₁ x‖ ≤ L) (hL₂ : ∀ x, ‖∇ χ₂ x‖ ≤ L) :
    HasWeakGrad (fun x => χ₁ x * u x) (fun x => χ₁ x • g x + u x • ∇ χ₁ x) ∧
    HasWeakGrad (fun x => χ₂ x * u x) (fun x => χ₂ x • g x + u x • ∇ χ₂ x) ∧
    (∫ x, ‖χ₁ x • g x + u x • ∇ χ₁ x‖ ^ 2) + ∫ x, ‖χ₂ x • g x + u x • ∇ χ₂ x‖ ^ 2 ≤
      (∫ x, ‖g x‖ ^ 2) + 2 * L ^ 2 * ∫ x, u x ^ 2 := by
  have hb₁ : ∀ x, |χ₁ x| ≤ max 1 L := fun x => ((sq_le_one_iff_abs_le_one _).1
    (by nlinarith [hχ x, sq_nonneg (χ₂ x)])).trans (le_max_left _ _)
  have hb₂ : ∀ x, |χ₂ x| ≤ max 1 L := fun x => ((sq_le_one_iff_abs_le_one _).1
    (by nlinarith [hχ x, sq_nonneg (χ₁ x)])).trans (le_max_left _ _)
  have k₁ := h.mul_left h₁ hb₁ fun x => (hL₁ x).trans (le_max_right _ _)
  have k₂ := h.mul_left h₂ hb₂ fun x => (hL₂ x).trans (le_max_right _ _)
  refine ⟨k₁, k₂, ?_⟩
  have c₁ : ContDiff ℝ 1 χ₁ := h₁.of_le (by exact_mod_cast le_top)
  have c₂ : ContDiff ℝ 1 χ₂ := h₂.of_le (by exact_mod_cast le_top)
  have i₁ := (memLp_two_iff_integrable_sq_norm k₁.memLp_grad.aestronglyMeasurable).1
    k₁.memLp_grad
  have i₂ := (memLp_two_iff_integrable_sq_norm k₂.memLp_grad.aestronglyMeasurable).1
    k₂.memLp_grad
  have ig := (memLp_two_iff_integrable_sq_norm h.memLp_grad.aestronglyMeasurable).1
    h.memLp_grad
  have iu := h.memLp.integrable_sq
  rw [← integral_add i₁ i₂, ← integral_const_mul, ← integral_add ig (iu.const_mul _)]
  refine integral_mono (i₁.add i₂) (ig.add (iu.const_mul _)) fun x => ?_
  rw [norm_sq_add_norm_sq_localized _ _ _ _ _ _ (hχ x)
    (smul_gradient_add_smul_gradient c₁ c₂ hχ x)]
  have hp : ‖∇ χ₁ x‖ ^ 2 + ‖∇ χ₂ x‖ ^ 2 ≤ 2 * L ^ 2 := by
    have := (norm_nonneg _).trans (hL₁ x)
    nlinarith [hL₁ x, hL₂ x, norm_nonneg (∇ χ₁ x), norm_nonneg (∇ χ₂ x)]
  gcongr

end ConcentrationCompactness
