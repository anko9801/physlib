/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import Physlib.QuantumMechanics.PlanckConstant
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# A saturated spin in a field rotating about the trap axis

In the frame co-rotating with the field, rotation adds a Barnett field along the rotation axis.

## i. Overview

A field `B (sin θ cos Ω t, sin θ sin Ω t, cos θ)` rotates about the trap axis `z`. Conjugating by
the joint rotation `exp (-i Ω t J_z)` removes the time dependence of the transverse Zeeman term
and adds `-ħ Ω F_z`. With Larmor angular frequency `ω_L` the spin then sees the static Larmor
vector `(ω_L sin θ, 0, ω_L cos θ - Ω)`. In field units the shift is the Barnett field
`B_Ω = ħ Ω / (g_F μ_B)` along `-z`.

A spin of fixed length `F` lowest in energy points against the Larmor vector, which is the mean
spin of the stretched state `m = -F` along that vector. Its component along the trap axis is
`-F (cos θ - x) / √(1 - 2 x cos θ + x²)` with `x = Ω / ω_L`. To first order in `x` the polarization
tilts away from the field by `x sin θ`, and reversing the sense of rotation changes `⟨F_z⟩` by
`2 F x sin² θ`. Only the component of the Barnett field transverse to the field acts on a
saturated spin.

The demagnetizing field of an axially symmetric Thomas–Fermi cloud adds an energy even in the
tilt angle. Its stationarity condition is derived at the end. It does not depend on the sense of
rotation.

## ii. Key results

- `rotatingFrame_transverse` removes the time dependence of the rotating transverse spin operator.
- `effectiveFrequency_sq_eq` and `abs_sin_le_effectiveFrequency` locate the minimal gap at
  `Ω = ω_L cos θ`.
- `isMinOn_groundSpin` and `eq_groundSpin_of_inner_eq` characterize the lowest-energy saturated
  spin.
- `groundSpin_z` gives the exact axial spin as a function of `Ω / ω_L`.
- `hasDerivAt_polarCos` and `hasDerivAt_tiltAngle` give the first-order tilt `x sin θ`.
- `hasDerivAt_axialSpin_asymmetry` gives the rotation-sense asymmetry `2 F x sin² θ`.
- `hasDerivAt_tiltEnergy` gives the stationarity condition with the demagnetizing energy.

## iii. Table of contents

- A. The rotating frame
- B. The effective Larmor vector
- C. The saturated ground spin
- D. First order in the rotation frequency
- E. Demagnetizing tilt

## iv. References

- E. A. Cornell, J. R. Ensher and C. E. Wieman, *Experiments in dilute atomic Bose–Einstein
  condensation*. https://arxiv.org/abs/cond-mat/9903459
- S. B. Prasad, T. Bland, B. C. Mulkerin, N. G. Parker and A. M. Martin, *Vortex lattice
  formation in dipolar Bose–Einstein condensates via rotation of the polarization*.
  https://doi.org/10.1103/PhysRevA.100.023625
-/

@[expose] public noncomputable section

namespace ColdAtoms.RotatingFieldSpin

open Real Filter
open scoped Topology InnerProductSpace

/-! ## A. The rotating frame -/

/-- Conjugation by a spin rotation about `z` maps the transverse operator of a field at azimuth
`φ` to `F_x`. The hypotheses are the rotation laws of `F_x` and `F_y` under
`exp (i φ F_z) (·) exp (-i φ F_z)`. -/
lemma rotatingFrame_transverse {M : Type*} [AddCommGroup M] [Module ℝ M] (R : M →ₗ[ℝ] M)
    (Fx Fy : M) (φ : ℝ) (hx : R Fx = cos φ • Fx - sin φ • Fy)
    (hy : R Fy = cos φ • Fy + sin φ • Fx) :
    R (cos φ • Fx + sin φ • Fy) = Fx := by
  rw [map_add, map_smul, map_smul, hx, hy]
  linear_combination (norm := module) (cos_sq_add_sin_sq φ) • Fx

/-- The Barnett field `ħ Ω / (g_F μ_B)` of rotation at angular frequency `Ω`, for a Zeeman
coupling `gμ = g_F μ_B`. -/
def barnettField (gμ Ω : ℝ) : ℝ := (Constants.ℏ : ℝ) * Ω / gμ

/-- In angular-frequency units the Barnett field is the rotation frequency itself. -/
lemma larmor_barnettField {gμ : ℝ} (hgμ : gμ ≠ 0) (Ω : ℝ) :
    gμ * barnettField gμ Ω / Constants.ℏ = Ω := by
  have hℏ : (Constants.ℏ : ℝ) ≠ 0 := Constants.ℏ.2.ne'
  unfold barnettField
  field_simp

/-- The axial Larmor frequency in the rotating frame is that of the field minus the Barnett
field. -/
lemma axial_sub_barnettField {gμ : ℝ} (hgμ : gμ ≠ 0) (B θ Ω : ℝ) :
    gμ * (B * cos θ - barnettField gμ Ω) / Constants.ℏ =
      gμ * B / Constants.ℏ * cos θ - Ω := by
  rw [mul_sub, sub_div, larmor_barnettField hgμ]
  ring

/-! ## B. The effective Larmor vector -/

/-- The static Larmor vector in the rotating frame, with the field in the `xz` plane. -/
def larmorVector (ωL Ω θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[ωL * sin θ, 0, ωL * cos θ - Ω]

/-- The Larmor angular frequency of the effective field. -/
def effectiveFrequency (ωL Ω θ : ℝ) : ℝ := √(ωL ^ 2 - 2 * ωL * Ω * cos θ + Ω ^ 2)

private lemma radicand_eq (ωL Ω θ : ℝ) :
    ωL ^ 2 - 2 * ωL * Ω * cos θ + Ω ^ 2 = (ωL * sin θ) ^ 2 + (ωL * cos θ - Ω) ^ 2 := by
  linear_combination (-ωL ^ 2) * sin_sq_add_cos_sq θ

lemma norm_larmorVector (ωL Ω θ : ℝ) :
    ‖larmorVector ωL Ω θ‖ = effectiveFrequency ωL Ω θ := by
  rw [EuclideanSpace.norm_eq, effectiveFrequency, radicand_eq, Fin.sum_univ_three]
  simp [larmorVector, ← abs_mul, sq_abs]

/-- The effective gap separates into the detuning `Ω - ω_L cos θ` and the transverse part. -/
lemma effectiveFrequency_sq_eq (ωL Ω θ : ℝ) :
    effectiveFrequency ωL Ω θ ^ 2 = (Ω - ωL * cos θ) ^ 2 + (ωL * sin θ) ^ 2 := by
  rw [effectiveFrequency, sq_sqrt (by rw [radicand_eq]; positivity), radicand_eq]
  ring

/-- The gap never falls below the transverse Larmor frequency, and reaches it exactly when the
rotation frequency equals `ω_L cos θ`. There the polarization lies in the plane of rotation. -/
lemma abs_sin_le_effectiveFrequency (ωL Ω θ : ℝ) :
    |ωL * sin θ| ≤ effectiveFrequency ωL Ω θ ∧
      (effectiveFrequency ωL Ω θ = |ωL * sin θ| ↔ Ω = ωL * cos θ) := by
  have hr := radicand_eq ωL Ω θ
  refine ⟨?_, ?_⟩
  · rw [effectiveFrequency, hr]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (ωL * cos θ - Ω)])
  · rw [effectiveFrequency, hr, ← Real.sqrt_sq_eq_abs,
      Real.sqrt_inj (by positivity) (sq_nonneg _)]
    constructor
    · intro h
      have h2 : (ωL * cos θ - Ω) ^ 2 = 0 := by linarith
      linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2]
    · intro h
      rw [h, sub_self]
      ring

/-- Cosine of the polar angle of the effective field. -/
def polarCos (ωL Ω θ : ℝ) : ℝ := (ωL * cos θ - Ω) / effectiveFrequency ωL Ω θ

/-- The polar cosine depends on the field and the rotation only through `x = Ω / ω_L`. -/
lemma polarCos_eq {ωL : ℝ} (hωL : 0 < ωL) (Ω θ : ℝ) :
    polarCos ωL Ω θ =
      (cos θ - Ω / ωL) / √(1 - 2 * (Ω / ωL) * cos θ + (Ω / ωL) ^ 2) := by
  have hq : ωL ^ 2 - 2 * ωL * Ω * cos θ + Ω ^ 2 =
      ωL ^ 2 * (1 - 2 * (Ω / ωL) * cos θ + (Ω / ωL) ^ 2) := by
    field_simp
  rw [polarCos, effectiveFrequency, hq, sqrt_mul (sq_nonneg _), sqrt_sq hωL.le]
  rw [show ωL * cos θ - Ω = ωL * (cos θ - Ω / ωL) by field_simp, mul_div_mul_left _ _ hωL.ne']

/-! ## C. The saturated ground spin -/

/-- The spin of length `F` pointing against the Larmor vector. -/
def groundSpin (F : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -(F / ‖v‖) • v

lemma norm_groundSpin {F : ℝ} (hF : 0 ≤ F) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    ‖groundSpin F v‖ = F := by
  rw [groundSpin, norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_nonneg hF,
    abs_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]

lemma inner_groundSpin (F : ℝ) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    ⟪v, groundSpin F v⟫_ℝ = -F * ‖v‖ := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  rw [groundSpin, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp

/-- Among spins of length `F`, the Zeeman energy `⟪v, S⟫` is lowest for `groundSpin F v`. -/
lemma isMinOn_groundSpin (F : ℝ) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    IsMinOn (fun S => ⟪v, S⟫_ℝ) {S | ‖S‖ = F} (groundSpin F v) := by
  intro S hS
  simp only [Set.mem_ofPred_eq] at hS ⊢
  rw [inner_groundSpin F hv]
  have h := real_inner_le_norm v (-S)
  rw [inner_neg_right, norm_neg, hS] at h
  linarith

/-- The lowest-energy spin of length `F` is unique. -/
lemma eq_groundSpin_of_inner_eq {F : ℝ} {v S : EuclideanSpace ℝ (Fin 3)}
    (hv : v ≠ 0) (hS : ‖S‖ = F) (h : ⟪v, S⟫_ℝ = -F * ‖v‖) : S = groundSpin F v := by
  have h' : ⟪v, -S⟫_ℝ = ‖v‖ * ‖-S‖ := by rw [inner_neg_right, norm_neg, hS, h]; ring
  rw [inner_eq_norm_mul_iff_real, norm_neg, hS] at h'
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hS' : S = ‖v‖⁻¹ • (‖v‖ • S) := by rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
  rw [groundSpin, hS', show ‖v‖ • S = -(F • v) by rw [h', smul_neg, neg_neg], smul_neg,
    smul_smul, ← neg_smul, inv_mul_eq_div]

/-- The axial component of the ground spin is `-F` times the polar cosine. -/
lemma groundSpin_z (F ωL Ω θ : ℝ) :
    groundSpin F (larmorVector ωL Ω θ) 2 = -F * polarCos ωL Ω θ := by
  rw [groundSpin, norm_larmorVector]
  simp [larmorVector, polarCos]
  ring

/-- The exact axial spin in terms of `x = Ω / ω_L`. -/
lemma groundSpin_z_eq (F : ℝ) {ωL : ℝ} (hωL : 0 < ωL) (Ω θ : ℝ) :
    groundSpin F (larmorVector ωL Ω θ) 2 =
      -F * ((cos θ - Ω / ωL) / √(1 - 2 * (Ω / ωL) * cos θ + (Ω / ωL) ^ 2)) := by
  rw [groundSpin_z, polarCos_eq hωL]

/-! ## D. First order in the rotation frequency -/

/-- Polar cosine of the effective field as a function of `x = Ω / ω_L`. -/
def polarCosOf (θ x : ℝ) : ℝ := (cos θ - x) / √(1 - 2 * x * cos θ + x ^ 2)

private lemma hasDerivAt_radicand (θ : ℝ) :
    HasDerivAt (fun x : ℝ => 1 - 2 * x * cos θ + x ^ 2) (-2 * cos θ) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).mul_const (2 * cos θ)).const_sub 1 |>.add
    ((hasDerivAt_id (0 : ℝ)).pow 2)
  convert h using 1
  · ext x; simp; ring
  · simp

/-- To first order the polar cosine decreases by `x sin² θ`. -/
lemma hasDerivAt_polarCos (θ : ℝ) :
    HasDerivAt (polarCosOf θ) (-sin θ ^ 2) 0 := by
  have hs := (hasDerivAt_radicand θ).sqrt (by norm_num)
  have h := ((hasDerivAt_id (0 : ℝ)).const_sub (cos θ)).div hs (by norm_num)
  convert h using 1
  · funext x
    simp [polarCosOf]
  · rw [show (1 : ℝ) - 2 * 0 * cos θ + 0 ^ 2 = 1 by ring, Real.sqrt_one]
    simp only [mul_one, id_eq, sub_zero, neg_mul, one_pow, div_one]
    linear_combination (-1 : ℝ) * sin_sq_add_cos_sq θ

lemma polarCosOf_zero (θ : ℝ) : polarCosOf θ 0 = cos θ := by simp [polarCosOf]

/-- The polar angle of the effective field. -/
def tiltAngle (θ x : ℝ) : ℝ := arccos (polarCosOf θ x)

/-- Away from the poles the polarization tilts by `x sin θ` to first order. -/
lemma hasDerivAt_tiltAngle {θ : ℝ} (h₀ : 0 < θ) (hπ : θ < π) :
    HasDerivAt (tiltAngle θ) (sin θ) 0 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h₀ hπ
  have hc₁ : cos θ ≠ 1 := fun h => by
    have := sin_sq_add_cos_sq θ; rw [h] at this; nlinarith
  have hc₂ : cos θ ≠ -1 := fun h => by
    have := sin_sq_add_cos_sq θ; rw [h] at this; nlinarith
  have ha : HasDerivAt arccos (-(1 / √(1 - cos θ ^ 2))) (polarCosOf θ 0) := by
    rw [polarCosOf_zero]; exact hasDerivAt_arccos hc₂ hc₁
  have h : HasDerivAt (tiltAngle θ) _ 0 := ha.comp (0 : ℝ) (hasDerivAt_polarCos θ)
  have hsq : √(1 - cos θ ^ 2) = sin θ := (sin_eq_sqrt_one_sub_cos_sq h₀.le hπ.le).symm
  convert h using 1
  rw [hsq]
  field_simp

/-- Reversing the sense of rotation changes the axial ground spin by `2 F x sin² θ` to first
order in `x`. -/
lemma hasDerivAt_axialSpin_asymmetry (F θ : ℝ) :
    HasDerivAt (fun x => -F * polarCosOf θ x - -F * polarCosOf θ (-x))
      (2 * F * sin θ ^ 2) 0 := by
  have h := hasDerivAt_polarCos θ
  have h' : HasDerivAt (polarCosOf θ) (-sin θ ^ 2) (-(0 : ℝ)) := by simpa using h
  have hneg : HasDerivAt (fun x => polarCosOf θ (-x)) (sin θ ^ 2) 0 := by
    have := h'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using this
  convert (h.const_mul (-F)).sub (hneg.const_mul (-F)) using 1
  ring

/-! ## E. Demagnetizing tilt -/

/-- Energy per atom in the rotating frame as a function of the polarization angle `θ'`. The
last term is the dipolar energy of a uniformly polarized Thomas–Fermi spheroid with interaction
`g n₀`, relative dipolar strength `ε_dd` and shape factor `f`. -/
def tiltEnergy (F ωL Ω θ εdd gn f : ℝ) (θ' : ℝ) : ℝ :=
  -F * Constants.ℏ * ωL * cos (θ' - θ) + F * Constants.ℏ * Ω * cos θ' +
    -(2 / 7) * εdd * gn * f * ((3 * cos θ' ^ 2 - 1) / 2)

/-- The torque balance on the polarization angle. -/
lemma hasDerivAt_tiltEnergy (F ωL Ω θ εdd gn f θ' : ℝ) :
    HasDerivAt (tiltEnergy F ωL Ω θ εdd gn f)
      (F * Constants.ℏ * ωL * sin (θ' - θ) - F * Constants.ℏ * Ω * sin θ' +
        3 / 7 * εdd * gn * f * sin (2 * θ')) θ' := by
  have h₁ := ((hasDerivAt_cos (θ' - θ)).comp θ' ((hasDerivAt_id θ').sub_const θ)).const_mul
    (-F * Constants.ℏ * ωL)
  have h₂ := (hasDerivAt_cos θ').const_mul (F * Constants.ℏ * Ω)
  have h₃ := (((hasDerivAt_cos θ').pow 2).const_mul 3 |>.sub_const 1 |>.div_const 2).const_mul
    (-(2 / 7) * εdd * gn * f)
  convert (h₁.add h₂).add h₃ using 1
  · funext y
    simp [tiltEnergy]
  · rw [sin_two_mul]
    simp only [neg_mul, mul_one, mul_neg, neg_neg, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring

/-- At a stationary polarization angle the Zeeman, Barnett and demagnetizing torques balance. -/
lemma tiltEnergy_stationary {F ωL Ω θ εdd gn f θ' : ℝ}
    (h : IsLocalMin (tiltEnergy F ωL Ω θ εdd gn f) θ') :
    F * Constants.ℏ * ωL * sin (θ' - θ) - F * Constants.ℏ * Ω * sin θ' +
      3 / 7 * εdd * gn * f * sin (2 * θ') = 0 :=
  IsLocalMin.hasDerivAt_eq_zero h (hasDerivAt_tiltEnergy F ωL Ω θ εdd gn f θ')

end ColdAtoms.RotatingFieldSpin
