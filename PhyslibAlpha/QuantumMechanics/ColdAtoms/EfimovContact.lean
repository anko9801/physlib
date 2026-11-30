/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.Efimov
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jacobi coordinates and the Efimov contact condition

Cyclic permutations of the three atoms determine the nonlocal hyperangular contact term.

## i. Overview

The mass-scaled Jacobi coordinates of three equal masses are formed from the pair
separation and the spectator displacement from the pair centre. At coincidence of
one pair the other two Jacobi hyperangles equal `π/3`, independently of the spectator
separation. In the symmetric (s)-wave Faddeev ansatz, the three angular amplitudes
each carry a denominator `sin(2α)`. Multiplication by the vanishing pair distance
regularizes the singular component. Differentiation at zero pair separation gives the
unitary Bethe–Peierls condition with coefficient `8/√3`.

## ii. Key results

- `jacobi_cyclic` and `jacobi_anticyclic` derive the other two sets of Jacobi coordinates.
- `hyperangles_at_pair_contact` computes the two complementary hyperangles.
- `hasDerivAt_contactProfile` derives the linear contact term from the three amplitudes.

## iii. Table of contents

- A. Jacobi coordinates and the complementary hyperangles
- B. Differentiating the Faddeev contact profile

## iv. References

- E. Braaten and H.-W. Hammer, *Universality in few-body systems with large scattering
  length*, Phys. Rep. 428, 259 (2006), section 5, https://arxiv.org/abs/cond-mat/0410417.
-/

@[expose] public noncomputable section

namespace ColdAtoms.EfimovContact

open Real

/-- Ordinary three-dimensional position of an atom. -/
abbrev Position := EuclideanSpace ℝ (Fin 3)

/-!
## A. Jacobi coordinates and the complementary hyperangles
-/

/-- Pair and spectator coordinates for the pair formed by atoms two and three. -/
def jacobi (r₁ r₂ r₃ : Position) : Position × Position :=
  ((sqrt 2)⁻¹ • (r₂ - r₃), (sqrt 6)⁻¹ • ((2 : ℝ) • r₁ - r₂ - r₃))

private lemma sqrt_six : sqrt 6 = sqrt 2 * sqrt 3 := by
  rw [← sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- A cyclic relabeling gives the Jacobi coordinates of the next pair. -/
lemma jacobi_cyclic (r₁ r₂ r₃ : Position) :
    jacobi r₂ r₃ r₁ =
      ((-1/2 : ℝ) • (jacobi r₁ r₂ r₃).1 - (sqrt 3 / 2) • (jacobi r₁ r₂ r₃).2,
        (sqrt 3 / 2) • (jacobi r₁ r₂ r₃).1 - (1/2 : ℝ) • (jacobi r₁ r₂ r₃).2) := by
  have h₂ : sqrt (2 : ℝ) ≠ 0 := by positivity
  have h₃ : sqrt (3 : ℝ) ≠ 0 := by positivity
  have hs : sqrt (3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
  apply Prod.ext
  all_goals
    ext i
    simp only [jacobi, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [sqrt_six]
    field_simp [h₂, h₃]
    try rw [hs]
    ring

/-- The reverse cycling of labels gives the third Jacobi pair. -/
lemma jacobi_anticyclic (r₁ r₂ r₃ : Position) :
    jacobi r₃ r₁ r₂ =
      ((-1/2 : ℝ) • (jacobi r₁ r₂ r₃).1 + (sqrt 3 / 2) • (jacobi r₁ r₂ r₃).2,
        -(sqrt 3 / 2) • (jacobi r₁ r₂ r₃).1 - (1/2 : ℝ) • (jacobi r₁ r₂ r₃).2) := by
  have h₂ : sqrt (2 : ℝ) ≠ 0 := by positivity
  have h₃ : sqrt (3 : ℝ) ≠ 0 := by positivity
  have hs : sqrt (3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
  apply Prod.ext
  all_goals
    ext i
    simp only [jacobi, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [sqrt_six]
    field_simp [h₂, h₃]
    try rw [hs]
    ring

/-- Jacobi hyperangle on the chart where the spectator coordinate is nonzero. -/
def hyperangle (p : Position × Position) : ℝ := arctan (‖p.1‖ / ‖p.2‖)

/-- At one pair coincidence the two other Faddeev channels sample the angle `π/3`. -/
lemma hyperangles_at_pair_contact (r₁ r₂ : Position) (h : r₁ ≠ r₂) :
    hyperangle (jacobi r₂ r₂ r₁) = π / 3 ∧ hyperangle (jacobi r₂ r₁ r₂) = π / 3 := by
  let y := (jacobi r₁ r₂ r₂).2
  have hzero : (jacobi r₁ r₂ r₂).1 = 0 := by simp [jacobi]
  have hy : y ≠ 0 := by
    unfold y jacobi
    refine smul_ne_zero (by positivity) (fun hn => h ?_)
    have hn' : (2 : ℝ) • r₁ = r₂ + r₂ := by
      have h' := sub_eq_zero.mp hn
      exact sub_eq_iff_eq_add.mp h'
    rw [← two_smul ℝ r₂] at hn'
    exact (smul_right_injective Position (by norm_num : (2 : ℝ) ≠ 0)) hn'
  have hnorm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [jacobi_cyclic r₁ r₂ r₂, jacobi_anticyclic r₁ r₂ r₂, hzero]
  have hratio : (sqrt 3 / 2 * ‖y‖) / (1 / 2 * ‖y‖) = sqrt 3 := by
    field_simp [hnorm]
  have hval : arctan ((sqrt 3 / 2 * ‖y‖) / (1 / 2 * ‖y‖)) = π / 3 := by
    rw [hratio, arctan_sqrt_three]
  constructor <;>
    simpa [hyperangle, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg 3), y] using hval

/-!
## B. Differentiating the Faddeev contact profile
-/

/-- A regular Faddeev component at an angle away from the end points. -/
def component (f : ℝ → ℝ) (α : ℝ) : ℝ := f α / sin (2 * α)

/-- The three-channel amplitude times the vanishing pair distance, continued through zero.
The first term uses `sin α / sin(2α) = 1/(2 cos α)`. -/
def contactProfile (f θ₁ θ₂ : ℝ → ℝ) (α : ℝ) : ℝ :=
  f α / (2 * cos α) + sin α * (component f (θ₁ α) + component f (θ₂ α))

/-- The regularized angular profile agrees away from contact with the distance-weighted
sum of the three Faddeev components. -/
lemma contactProfile_eq (f θ₁ θ₂ : ℝ → ℝ) {α : ℝ} (hs : sin α ≠ 0) (hc : cos α ≠ 0) :
    contactProfile f θ₁ θ₂ α =
      sin α * (component f α + component f (θ₁ α) + component f (θ₂ α)) := by
  have hh : f α / (2 * cos α) = sin α * component f α := by
    unfold component
    rw [sin_two_mul]
    field_simp [hs, hc]
  rw [contactProfile, hh]
  ring

private lemma sin_double_contact : sin (2 * (π / 3)) = sqrt 3 / 2 := by
  rw [sin_two_mul, sin_pi_div_three, cos_pi_div_three]
  ring

private lemma differentiableAt_component {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f (π / 3)) :
    DifferentiableAt ℝ (component f) (π / 3) := by
  unfold component
  have hs : sin (2 * (π / 3)) ≠ 0 := by rw [sin_double_contact]; positivity
  exact hf.div (by fun_prop) hs

/-- Differentiation at pair coincidence produces the unitary Bethe–Peierls boundary term. -/
lemma hasDerivAt_contactProfile {f θ₁ θ₂ : ℝ → ℝ} {a : ℝ}
    (hf₀ : HasDerivAt f a 0) (hf : DifferentiableAt ℝ f (π / 3))
    (h₁ : θ₁ 0 = π / 3) (h₂ : θ₂ 0 = π / 3)
    (hθ₁ : DifferentiableAt ℝ θ₁ 0) (hθ₂ : DifferentiableAt ℝ θ₂ 0) :
    HasDerivAt (contactProfile f θ₁ θ₂) (a / 2 + (4 / sqrt 3) * f (π / 3)) 0 := by
  have hd₁ := (h₁ ▸ (differentiableAt_component hf)).comp 0 hθ₁
  have hd₂ := (h₂ ▸ (differentiableAt_component hf)).comp 0 hθ₂
  have hd_cos := (hasDerivAt_cos (0 : ℝ)).const_mul 2
  have hden : 2 * cos (0 : ℝ) ≠ 0 := by simp
  have hd := (hf₀.div hd_cos hden).add
    ((hasDerivAt_sin 0).mul (hd₁.add hd₂).hasDerivAt)
  convert hd using 1
  · rfl
  · simp only [Pi.add_apply, Function.comp_apply, h₁, h₂, cos_zero, sin_zero, neg_zero,
      mul_zero, mul_one, one_mul, sub_zero]
    rw [component, sin_double_contact]
    have hs : sqrt (3 : ℝ) ≠ 0 := by positivity
    field_simp [hs]
    ring

/-- With the regular hyperangular mode, the derived Bethe–Peierls condition selects
the unique positive Efimov exponent. -/
lemma contactProfile_angularMode_iff {s : ℝ} (hs : 0 < s) {θ₁ θ₂ : ℝ → ℝ}
    (h₁ : θ₁ 0 = π / 3) (h₂ : θ₂ 0 = π / 3)
    (hθ₁ : DifferentiableAt ℝ θ₁ 0) (hθ₂ : DifferentiableAt ℝ θ₂ 0) :
    deriv (contactProfile (Efimov.angularMode s) θ₁ θ₂) 0 = 0 ↔ Efimov.IsExponent s := by
  have hf : Differentiable ℝ (Efimov.angularMode s) := by unfold Efimov.angularMode; fun_prop
  rw [(hasDerivAt_contactProfile (hf 0).hasDerivAt (hf _) h₁ h₂ hθ₁ hθ₂).deriv,
    ← Efimov.angularMode_contact_iff hs]
  rw [show deriv (Efimov.angularMode s) 0 / 2 + 4 / sqrt 3 * Efimov.angularMode s (π / 3) =
    (deriv (Efimov.angularMode s) 0 + 8 / sqrt 3 * Efimov.angularMode s (π / 3)) / 2 by ring]
  simp

end ColdAtoms.EfimovContact
