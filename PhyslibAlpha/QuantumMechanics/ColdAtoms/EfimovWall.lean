/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.EfimovRadial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Efimov three-body parameter from a short-distance wall

A scale-free wall at the three-body cutoff fixes the Efimov three-body parameter.

## i. Overview

In `ColdAtoms.EfimovRadial` the zero-energy solutions of the inverse-square radial equation
are the standing waves `thresholdWave s r₀ r = √r sin(s log(r/r₀))`, labelled by a boundary
length `r₀`. Here we impose a scale-free short-distance boundary condition at the cutoff
`R₀`, labelled by an angle `ϑ` (the hard wall is `ϑ = 0`). On a standing wave it is
equivalent to `sin(s log(R₀/r₀) - ϑ) = 0`, so it fixes `r₀` up to powers of `exp(π/s)`.

A trimer with binding wave number `κ` has, at short distance, the form
`√(κR) sin(s log(κR) + γ)` with a universal long-distance phase `γ`; this is a dilation of a
standing wave. Imposing the wall on it is equivalent to the phase condition
`sin(s log(κ₀/κ)) = 0` of `ColdAtoms.Efimov`, with the explicit three-body parameter
`κ₀ = exp((ϑ - γ)/s) / R₀`, hence to `κ` lying on the geometric tower below `κ₀`. Moving
the wall from `R₀` to `exp(π/s) R₀` shifts the tower by one level.

Not formalized here: the reduction of the three-body Schrödinger equation to the
inverse-square hyperradial equation (Faddeev decomposition and adiabatic hyperspherical
expansion), and the small-argument asymptotics of the decaying solution `√x K_{is}(x)`, which
identifies `γ`. The latter enters only through the definition of `shortDistanceForm`.

## ii. Key results

- `wall_thresholdWave_iff` reduces the wall condition on a standing wave to a phase condition.
- `wall_thresholdWave_iff_exists_int` fixes the boundary length modulo `exp(π/s)`.
- `wall_shortDistanceForm_iff` derives the Efimov phase condition with explicit `κ₀`.
- `wall_shortDistanceForm_iff_waveNumber` gives the geometric tower from the wall.
- `threeBodyParameter_exp_mul` shows that moving the wall shifts the tower by one level.

## iii. Table of contents

- A. The scale-free wall condition
- B. The three-body parameter

## iv. References

- V. Efimov, *Energy levels arising from resonant two-body forces in a three-body system*,
  Phys. Lett. B 33, 563 (1970), https://doi.org/10.1016/0370-2693(70)90349-7.
- E. Braaten and H.-W. Hammer, *Universality in few-body systems with large scattering
  length*, Phys. Rep. 428, 259 (2006), section 5, https://arxiv.org/abs/cond-mat/0410417.
-/

@[expose] public noncomputable section

namespace ColdAtoms.EfimovWall

open Real ColdAtoms.Efimov ColdAtoms.EfimovRadial

/-!
## A. The scale-free wall condition
-/

/-- The scale-free short-distance boundary condition at the three-body cutoff `R₀`,
`s cos ϑ f(R₀) = sin ϑ (R₀ f'(R₀) - f(R₀)/2)`. The angle `ϑ = 0` is the hard wall. -/
def SatisfiesWall (s ϑ R₀ : ℝ) (f : ℝ → ℝ) : Prop :=
  s * cos ϑ * f R₀ = sin ϑ * (R₀ * deriv f R₀ - f R₀ / 2)

/-- The wall condition is homogeneous, so it ignores the normalization. -/
lemma satisfiesWall_const_mul_iff {s ϑ R₀ c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) :
    SatisfiesWall s ϑ R₀ (fun R => c * f R) ↔ SatisfiesWall s ϑ R₀ f := by
  unfold SatisfiesWall
  rw [deriv_const_mul_field]
  constructor <;> intro h
  · apply mul_left_cancel₀ hc
    linear_combination h
  · linear_combination c * h

/-- On a standing wave the wall condition is a condition on its phase at the wall. -/
lemma wall_thresholdWave_iff {s ϑ R₀ r₀ : ℝ} (hs : s ≠ 0) (hR : 0 < R₀) (h₀ : 0 < r₀) :
    SatisfiesWall s ϑ R₀ (thresholdWave s r₀) ↔ sin (s * log (R₀ / r₀) - ϑ) = 0 := by
  have hq : 0 < sqrt R₀ := sqrt_pos.mpr hR
  have hfac : s * sqrt R₀ ≠ 0 := mul_ne_zero hs hq.ne'
  unfold SatisfiesWall
  rw [(hasDerivAt_thresholdWave s h₀ hR).deriv, sin_sub]
  unfold thresholdWave
  have hkey : R₀ * ((sin (s * log (R₀ / r₀)) / 2 + s * cos (s * log (R₀ / r₀))) / sqrt R₀) -
      sqrt R₀ * sin (s * log (R₀ / r₀)) / 2 = s * sqrt R₀ * cos (s * log (R₀ / r₀)) := by
    have hsq : sqrt R₀ ^ 2 = R₀ := sq_sqrt hR.le
    generalize sin (s * log (R₀ / r₀)) = a
    generalize cos (s * log (R₀ / r₀)) = b
    generalize sqrt R₀ = q at hq hsq ⊢
    subst hsq
    field_simp
    ring
  rw [hkey]
  constructor <;> intro h
  · apply mul_left_cancel₀ hfac
    linear_combination h
  · linear_combination s * sqrt R₀ * h

/-- The wall fixes the phase of a standing wave modulo `π`: `s log(R₀/r₀) = ϑ + nπ`. -/
lemma wall_thresholdWave_iff_exists_int {s ϑ R₀ r₀ : ℝ} (hs : s ≠ 0) (hR : 0 < R₀)
    (h₀ : 0 < r₀) : SatisfiesWall s ϑ R₀ (thresholdWave s r₀) ↔
      ∃ n : ℤ, s * log (R₀ / r₀) = ϑ + n * π := by
  rw [wall_thresholdWave_iff hs hR h₀, sin_eq_zero_iff]
  exact exists_congr fun n => ⟨fun h => by linarith, fun h => by linarith⟩

/-- Equivalently, the wall fixes the boundary length `r₀` of the standing wave modulo powers
of the discrete scale factor `exp(π/s)`. -/
lemma wall_thresholdWave_iff_exists_length {s ϑ R₀ r₀ : ℝ} (hs : s ≠ 0) (hR : 0 < R₀)
    (h₀ : 0 < r₀) : SatisfiesWall s ϑ R₀ (thresholdWave s r₀) ↔
      ∃ n : ℤ, r₀ = R₀ * exp (-((ϑ + n * π) / s)) := by
  rw [wall_thresholdWave_iff_exists_int hs hR h₀]
  refine exists_congr fun n => ?_
  rw [exp_neg, ← div_eq_mul_inv, eq_div_iff (exp_pos _).ne']
  constructor
  · intro h
    have hlog : log (R₀ / r₀) = (ϑ + n * π) / s := eq_div_of_mul_eq hs (by linarith)
    rw [← hlog, exp_log (div_pos hR h₀)]
    field_simp
  · intro h
    rw [← h, mul_div_cancel_left₀ _ h₀.ne', log_exp]
    field_simp

/-- Moving the wall by the discrete scale factor `exp(π/s)` leaves the wall condition on every
standing wave unchanged. -/
lemma wall_exp_mul_thresholdWave_iff {s ϑ R₀ r₀ : ℝ} (hs : s ≠ 0) (hR : 0 < R₀)
    (h₀ : 0 < r₀) : SatisfiesWall s ϑ (exp (π / s) * R₀) (thresholdWave s r₀) ↔
      SatisfiesWall s ϑ R₀ (thresholdWave s r₀) := by
  rw [wall_thresholdWave_iff hs (mul_pos (exp_pos _) hR) h₀, wall_thresholdWave_iff hs hR h₀,
    mul_div_assoc, log_mul (exp_pos _).ne' (div_pos hR h₀).ne', log_exp]
  have harg : s * (π / s + log (R₀ / r₀)) - ϑ = s * log (R₀ / r₀) - ϑ + π := by
    field_simp
    ring
  rw [harg, sin_add_pi, neg_eq_zero]

/-!
## B. The three-body parameter
-/

/-- Dilating a standing wave by `κ` rescales its boundary length to `r₀/κ` and its amplitude
by `√κ`. -/
lemma dilate_thresholdWave (s : ℝ) {κ : ℝ} (hκ : 0 < κ) (r₀ : ℝ) :
    dilate κ (thresholdWave s r₀) = fun R => sqrt κ * thresholdWave s (r₀ / κ) R := by
  funext R
  unfold dilate thresholdWave
  rw [sqrt_mul hκ.le, div_div_eq_mul_div, mul_comm R κ]
  ring

/-- The short-distance form of a trimer with binding wave number `κ` and universal
long-distance phase `γ`. It is the dilation by `κ` of the standing wave with boundary length
`exp(-γ/s)`, i.e. `√(κR) sin(s log(κR) + γ)` (see `shortDistanceForm_apply`). -/
def shortDistanceForm (s γ κ : ℝ) : ℝ → ℝ := dilate κ (thresholdWave s (exp (-γ / s)))

lemma shortDistanceForm_apply {s : ℝ} (hs : s ≠ 0) (γ κ : ℝ) {R : ℝ} (hR : 0 < κ * R) :
    shortDistanceForm s γ κ R = sqrt (κ * R) * sin (s * log (κ * R) + γ) := by
  unfold shortDistanceForm dilate thresholdWave
  rw [log_div hR.ne' (exp_pos _).ne', log_exp]
  congr 2
  field_simp
  ring

/-- The three-body parameter fixed by the wall position `R₀`, the wall angle `ϑ`, and the
long-distance phase `γ`. -/
def threeBodyParameter (s ϑ γ R₀ : ℝ) : ℝ := exp ((ϑ - γ) / s) / R₀

lemma threeBodyParameter_pos (s ϑ γ : ℝ) {R₀ : ℝ} (hR : 0 < R₀) :
    0 < threeBodyParameter s ϑ γ R₀ :=
  div_pos (exp_pos _) hR

/-- The wall condition on the trimer's short-distance form is exactly the Efimov phase
condition `sin(s log(κ₀/κ)) = 0` with `κ₀` the three-body parameter. -/
lemma wall_shortDistanceForm_iff {s ϑ γ R₀ κ : ℝ} (hs : s ≠ 0) (hR : 0 < R₀) (hκ : 0 < κ) :
    SatisfiesWall s ϑ R₀ (shortDistanceForm s γ κ) ↔
      sin (phase s (threeBodyParameter s ϑ γ R₀) κ) = 0 := by
  have hρ : 0 < exp (-γ / s) / κ := div_pos (exp_pos _) hκ
  rw [shortDistanceForm, dilate_thresholdWave s hκ,
    satisfiesWall_const_mul_iff (sqrt_pos.mpr hκ).ne', wall_thresholdWave_iff hs hR hρ]
  have harg : phase s (threeBodyParameter s ϑ γ R₀) κ =
      -(s * log (R₀ / (exp (-γ / s) / κ)) - ϑ) := by
    rw [phase, threeBodyParameter, log_div (div_pos (exp_pos _) hR).ne' hκ.ne',
      log_div (exp_pos _).ne' hR.ne', log_exp, log_div hR.ne' hρ.ne',
      log_div (exp_pos _).ne' hκ.ne', log_exp]
    field_simp
    ring
  rw [harg, sin_neg, neg_eq_zero]

/-- The wall singles out exactly the geometric Efimov tower on the shallow side of the
three-body parameter. -/
lemma wall_shortDistanceForm_iff_waveNumber {s ϑ γ R₀ κ : ℝ} (hs : 0 < s) (hR : 0 < R₀)
    (hκ : 0 < κ) (hle : κ ≤ threeBodyParameter s ϑ γ R₀) :
    SatisfiesWall s ϑ R₀ (shortDistanceForm s γ κ) ↔
      ∃! n : ℕ, κ = waveNumber s (threeBodyParameter s ϑ γ R₀) n := by
  rw [wall_shortDistanceForm_iff hs.ne' hR hκ, quantized_iff hs hκ hle]

/-- Moving the wall outward by `exp(π/s)` lowers the three-body parameter by one step of the
tower. -/
lemma threeBodyParameter_exp_mul (s ϑ γ R₀ : ℝ) :
    threeBodyParameter s ϑ γ (exp (π / s) * R₀) =
      waveNumber s (threeBodyParameter s ϑ γ R₀) 1 := by
  rw [waveNumber, momentumRatio, threeBodyParameter, threeBodyParameter, pow_one, neg_div,
    exp_neg]
  ring

end ColdAtoms.EfimovWall
