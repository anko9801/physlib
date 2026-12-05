/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The breathing mode of a two-dimensional condensate in an axisymmetric trap

In two dimensions with a contact interaction, the mean square radius of a condensate in a
harmonic trap oscillates at exactly twice the trap frequency, whatever the interaction strength,
the initial state and the amount of rotation it carries (Pitaevskii–Rosch).

## i. Overview

Let `I(t) = ⟨r²⟩` per atom (`ħ = m = 1`) in an isotropic trap of frequency `ω`. For the
two-dimensional Gross–Pitaevskii equation with contact coupling, the Ehrenfest equations give the
exact virial identity

`I'' = 4 (E_kin + E_int) - 4 E_trap = 4 H - 4 ω² I`,

where `H` is the conserved lab-frame energy per atom (the interaction energy scales like the
kinetic energy in two dimensions, the `SO(2,1)` symmetry). A trap rotating about its symmetry
axis is invisible to the equation, so a stirred and vortex-laden cloud obeys the same identity
once the stirring anisotropy is switched off; its angular momentum enters only through `H`. We
take the identity as the hypothesis and prove:

* the breathing invariant `Q = I'² + 4 ω² (I - H / ω²)²` is conserved;
* the unique solution is `I(t) = H/ω² + (I(0) - H/ω²) cos 2ωt + I'(0)/(2ω) sin 2ωt`;
* `I` is periodic with period `π / ω`: the breathing frequency is exactly `2ω`;
* `I` stays within `√Q / (2ω)` of its mean `H / ω²`;
* the time average over a period equals `H / ω²`, a virial statement `ω² ⟨I⟩ = H`.

## ii. Key results

- `IsBreathing.invariant_const` : conservation of the breathing invariant.
- `IsBreathing.eq_explicit` : the explicit solution.
- `IsBreathing.periodic` : period `π / ω`.
- `IsBreathing.abs_sub_le` : the amplitude bound.
- `IsBreathing.integral_period` : the period average.

## iii. Table of contents

- A. The virial equation and its invariant
- B. The explicit solution
- C. Consequences

## iv. References

- L. P. Pitaevskii and A. Rosch, *Breathing modes and hidden symmetry of trapped atoms in two
  dimensions*, Phys. Rev. A 55 (1997), R853. https://doi.org/10.1103/PhysRevA.55.R853
- F. Chevy, V. Bretin, P. Rosenbusch, K. W. Madison and J. Dalibard, *Transverse breathing mode
  of an elongated Bose–Einstein condensate*, Phys. Rev. Lett. 88 (2002), 250402.
-/

@[expose] public noncomputable section

namespace ColdAtoms.RotatingBreathing

open Real

/-! ## A. The virial equation and its invariant -/

/-- `I` with derivative `J` obeys the two-dimensional virial identity `I'' = 4 H - 4 ω² I`. -/
structure IsBreathing (ω H : ℝ) (I J : ℝ → ℝ) : Prop where
  hasDerivAt_I : ∀ t, HasDerivAt I (J t) t
  hasDerivAt_J : ∀ t, HasDerivAt J (4 * H - 4 * ω ^ 2 * I t) t

/-- The breathing invariant `I'² + 4 ω² (I - H/ω²)²`, written without division as
`I'² + 4 (ω² I - H)² / ω²`. -/
def invariant (ω H : ℝ) (I J : ℝ → ℝ) (t : ℝ) : ℝ :=
  J t ^ 2 + 4 * (ω ^ 2 * I t - H) ^ 2 / ω ^ 2

namespace IsBreathing

variable {ω H : ℝ} {I J : ℝ → ℝ} (h : IsBreathing ω H I J)
include h

lemma hasDerivAt_invariant (hω : ω ≠ 0) (t : ℝ) : HasDerivAt (invariant ω H I J) 0 t := by
  have hI := h.hasDerivAt_I t
  have hJ := h.hasDerivAt_J t
  have := (hJ.pow 2).add ((((hI.const_mul (ω ^ 2)).sub_const H).pow 2).const_mul 4 |>.div_const
    (ω ^ 2))
  refine this.congr_deriv ?_
  field_simp
  ring

/-- **Conservation of the breathing invariant.** -/
lemma invariant_const (hω : ω ≠ 0) (t s : ℝ) :
    invariant ω H I J t = invariant ω H I J s :=
  is_const_of_deriv_eq_zero (fun t => (h.hasDerivAt_invariant hω t).differentiableAt)
    (fun t => (h.hasDerivAt_invariant hω t).deriv) t s

/-! ## B. The explicit solution -/

omit h in
/-- The explicit breathing solution with initial data `I(0) = a`, `I'(0) = b`. -/
def explicit (ω H a b : ℝ) (t : ℝ) : ℝ :=
  H / ω ^ 2 + (a - H / ω ^ 2) * cos (2 * ω * t) + b / (2 * ω) * sin (2 * ω * t)

omit h in
/-- The derivative of the explicit solution. -/
def explicitDeriv (ω H a b : ℝ) (t : ℝ) : ℝ :=
  -(2 * ω * (a - H / ω ^ 2)) * sin (2 * ω * t) + b * cos (2 * ω * t)

omit h in
lemma isBreathing_explicit (hω : ω ≠ 0) (a b : ℝ) :
    IsBreathing ω H (explicit ω H a b) (explicitDeriv ω H a b) := by
  have hl : ∀ t, HasDerivAt (fun t => 2 * ω * t) (2 * ω) t := fun t => by
    simpa using (hasDerivAt_id t).const_mul (2 * ω)
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have := (((hl t).cos.const_mul (a - H / ω ^ 2)).const_add (H / ω ^ 2)).add
      ((hl t).sin.const_mul (b / (2 * ω)))
    refine this.congr_deriv ?_
    simp only [explicitDeriv]
    field_simp
  · have := ((hl t).sin.const_mul (-(2 * ω * (a - H / ω ^ 2)))).add
      ((hl t).cos.const_mul b)
    refine this.congr_deriv ?_
    simp only [explicit]
    field_simp
    ring

/-- **Uniqueness.** Every solution of the virial identity is the explicit breathing solution
determined by its data at `t = 0`. -/
theorem eq_explicit (hω : ω ≠ 0) (t : ℝ) : I t = explicit ω H (I 0) (J 0) t := by
  have he := isBreathing_explicit (H := H) hω (I 0) (J 0)
  set D := fun t => I t - explicit ω H (I 0) (J 0) t
  set D' := fun t => J t - explicitDeriv ω H (I 0) (J 0) t
  have hD : IsBreathing ω 0 D D' := by
    refine ⟨fun t => (h.hasDerivAt_I t).sub (he.hasDerivAt_I t), fun t => ?_⟩
    refine ((h.hasDerivAt_J t).sub (he.hasDerivAt_J t)).congr_deriv ?_
    simp only [D]; ring
  have h0 : invariant ω 0 D D' 0 = 0 := by
    simp only [invariant, D, D', explicit, explicitDeriv, mul_zero, cos_zero, sin_zero]
    field_simp
    ring
  have ht := hD.invariant_const hω t 0
  rw [h0] at ht
  simp only [invariant] at ht
  have hω2 : 0 < ω ^ 2 := by positivity
  have hsq : (ω ^ 2 * D t - 0) ^ 2 = 0 := by
    have h1 : 0 ≤ D' t ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 4 * (ω ^ 2 * D t - 0) ^ 2 / ω ^ 2 := by positivity
    have : 4 * (ω ^ 2 * D t - 0) ^ 2 / ω ^ 2 = 0 := by linarith
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · linarith
    · exact absurd h hω2.ne'
  have : D t = 0 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
    rw [sub_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hω2.ne'
  simpa [D, sub_eq_zero] using this

/-! ## C. Consequences -/

/-- **Breathing at exactly `2ω`.** The mean square radius is periodic with period `π / ω`. -/
theorem periodic (hω : ω ≠ 0) (t : ℝ) : I (t + π / ω) = I t := by
  rw [h.eq_explicit hω, h.eq_explicit hω t]
  simp only [explicit]
  have : 2 * ω * (t + π / ω) = 2 * ω * t + 2 * π := by field_simp
  rw [this, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- **Amplitude bound.** `|I - H/ω²| ≤ √Q / (2|ω|)`, with `Q` the breathing invariant. -/
lemma abs_sub_le (hω : ω ≠ 0) (t : ℝ) :
    |I t - H / ω ^ 2| ≤ √(invariant ω H I J 0) / (2 * |ω|) := by
  rw [← h.invariant_const hω t 0]
  have hω2 : 0 < ω ^ 2 := by positivity
  have hpos : 0 < 2 * |ω| := by positivity
  rw [le_div_iff₀ hpos]
  have key : (2 * |ω| * |I t - H / ω ^ 2|) ^ 2 ≤ invariant ω H I J t := by
    rw [mul_pow, mul_pow, sq_abs, sq_abs, invariant]
    have : 2 ^ 2 * ω ^ 2 * (I t - H / ω ^ 2) ^ 2 = 4 * (ω ^ 2 * I t - H) ^ 2 / ω ^ 2 := by
      field_simp; ring
    nlinarith [sq_nonneg (J t)]
  calc |I t - H / ω ^ 2| * (2 * |ω|) = 2 * |ω| * |I t - H / ω ^ 2| := by ring
    _ = √((2 * |ω| * |I t - H / ω ^ 2|) ^ 2) := (sqrt_sq (by positivity)).symm
    _ ≤ √(invariant ω H I J t) := sqrt_le_sqrt key

/-- **Virial on average.** Over one breathing period the mean of `ω² I` is the energy `H`. -/
theorem integral_period (hω : 0 < ω) :
    ∫ t in (0 : ℝ)..π / ω, I t = π / ω * (H / ω ^ 2) := by
  have e : I = explicit ω H (I 0) (J 0) := funext (h.eq_explicit hω.ne')
  rw [show (∫ t in (0 : ℝ)..π / ω, I t) = ∫ t in (0 : ℝ)..π / ω, explicit ω H (I 0) (J 0) t by
    rw [← e]]
  have hl : ∀ t, HasDerivAt (fun t => 2 * ω * t) (2 * ω) t := fun t => by
    simpa using (hasDerivAt_id t).const_mul (2 * ω)
  set F : ℝ → ℝ := fun t => H / ω ^ 2 * t + (I 0 - H / ω ^ 2) / (2 * ω) * sin (2 * ω * t) -
    J 0 / (2 * ω) / (2 * ω) * cos (2 * ω * t)
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) (π / ω),
      HasDerivAt F (explicit ω H (I 0) (J 0) x) x := by
    intro x _
    have := (((hasDerivAt_id x).const_mul (H / ω ^ 2)).add
      ((hl x).sin.const_mul ((I 0 - H / ω ^ 2) / (2 * ω)))).sub
      ((hl x).cos.const_mul (J 0 / (2 * ω) / (2 * ω)))
    refine this.congr_deriv ?_
    simp only [explicit]
    field_simp
    ring
  have hc : Continuous (explicit ω H (I 0) (J 0)) := by unfold explicit; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable _ _)]
  simp only [F]
  have : 2 * ω * (π / ω) = 2 * π := by field_simp
  rw [this, sin_two_pi, cos_two_pi]
  simp only [mul_zero, sin_zero, cos_zero]
  ring

end IsBreathing

end ColdAtoms.RotatingBreathing
