/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DopplerCooling
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Sisyphus cooling in a polarization gradient

The delayed optical-pumping response in lin⊥lin molasses produces velocity-dependent friction.

## i. Overview

Two counterpropagating beams of orthogonal linear polarization couple a ground doublet
with angular momentum 1/2 to an excited manifold with angular momentum 3/2. We use the
semiclassical, weak-excitation rate model in which the excited manifold follows the ground
populations adiabatically. The velocity is prescribed during one spatial average and its
Doppler shift is small compared with the natural linewidth.

Write `θ = 2kz`, `u = 2kv/γ`, where `γ` is the ground-state pumping rate and `k > 0`.
The state-dependent energies are measured relative to their common light shift. For red
detuning their modulation has amplitude `A > 0`. The population imbalance is the minus-state
population minus the plus-state population.

Section C uses the additional far-red-detuned approximation in which dipole-force switching
dominates momentum diffusion. It uses the stationary two-state force variance times the
pumping correlation time, uniform spatial averaging, and the small-velocity Einstein balance.
Its thermal energy is an estimate within that closure. Applying it requires velocities in the
linear friction range and a momentum spread large compared with a single photon recoil.

## ii. Key results

- `imbalance_rate_equation` checks the phase lag against the optical-pumping equation.
- `transient_imbalance` shows that any solution approaches this response exponentially.
- `meanForce_eq` integrates the mechanical force over one polarization period.
- `drag_max_iff` locates peak drag at `2kv = γ`.
- `thermalEnergy_lt_doppler_iff` gives the sub-Doppler condition in the diffusion model.

## iii. Table of contents

- A. Light shifts and optical pumping
- B. Velocity-dependent force
- C. Dipole-force diffusion and thermal energy

## iv. References

* J. Dalibard and C. Cohen-Tannoudji, *Laser cooling below the Doppler limit by polarization
  gradients: simple theoretical models*, J. Opt. Soc. Am. B 6, 2023–2045 (1989),
  section 4, equations (4.13)–(4.19) and (4.24)–(4.39).
  https://doi.org/10.1364/JOSAB.6.002023

-/

@[expose] public noncomputable section

namespace ColdAtoms.SubDoppler

open Constants Real

/-!

## A. Light shifts and optical pumping

-/

/-- Amplitude of the differential modulation for laser detuning `δ` and the
detuning-dependent saturation parameter `s₀` of Dalibard and Cohen-Tannoudji. -/
def amplitude (δ s₀ : ℝ) : ℝ := -(ℏ : ℝ) * δ * s₀ / 3

/-- Total optical-pumping rate of the ground doublet at natural linewidth `Γ`. -/
def pumpingRate (Γ s₀ : ℝ) : ℝ := 2 * Γ * s₀ / 9

/-- The two magnetic sublevels of the ground state. -/
inductive Sublevel where
  /-- Magnetic quantum number +1/2. -/
  | plus
  /-- Magnetic quantum number -1/2. -/
  | minus

/-- State-dependent potential energy after subtracting its spatially uniform offset. -/
def lightShift (m : Sublevel) (A θ : ℝ) : ℝ :=
  match m with
  | .plus => A * cos θ
  | .minus => -A * cos θ

/-- Optical-pumping rate *into* the indicated state from the opposite state. -/
def pumpInto (m : Sublevel) (γ θ : ℝ) : ℝ :=
  match m with
  | .plus => γ * (1 - cos θ) / 2
  | .minus => γ * (1 + cos θ) / 2

/-- At phase zero the laser pumps into the lower state and the reverse rate vanishes. -/
lemma pumping_at_zero (γ A : ℝ) :
    pumpInto .plus γ 0 = 0 ∧ pumpInto .minus γ 0 = γ ∧
      lightShift .plus A 0 - lightShift .minus A 0 = 2 * A := by
  simp only [pumpInto, lightShift, cos_zero]
  exact ⟨by ring, by ring, by ring⟩

/-- At the next circular-polarization point the downward pumping transition is reversed. -/
lemma pumping_at_pi (γ A : ℝ) :
    pumpInto .minus γ π = 0 ∧ pumpInto .plus γ π = γ ∧
      lightShift .minus A π - lightShift .plus A π = 2 * A := by
  simp only [pumpInto, lightShift, cos_pi]
  exact ⟨by ring, by ring, by ring⟩

/-- The two transition rates relax the population imbalance to the local value `cos θ`. -/
lemma pumping_balance (γ θ b : ℝ) :
    2 * (pumpInto .minus γ θ * ((1 - b) / 2) - pumpInto .plus γ θ * ((1 + b) / 2)) =
      γ * (cos θ - b) := by
  simp only [pumpInto]
  ring

/-- Periodic forced response of the imbalance at dimensionless velocity `u = 2kv/γ`. -/
def imbalance (u θ : ℝ) : ℝ := (cos θ + u * sin θ) / (1 + u ^ 2)

/-- The forced response gives bona fide state probabilities `(1 ± b)/2`. -/
lemma abs_imbalance_le_one (u θ : ℝ) : |imbalance u θ| ≤ 1 := by
  have h : (cos θ + u * sin θ) ^ 2 + (sin θ - u * cos θ) ^ 2 = 1 + u ^ 2 := by
    calc _ = (1 + u ^ 2) * (sin θ ^ 2 + cos θ ^ 2) := by ring
      _ = _ := by rw [sin_sq_add_cos_sq, mul_one]
  have hd : 0 < 1 + u ^ 2 := by positivity
  rw [imbalance, abs_div, abs_of_pos hd, div_le_one hd]
  apply abs_le_of_sq_le_sq _ hd.le
  nlinarith [sq_nonneg (sin θ - u * cos θ), sq_nonneg u, sq_nonneg (u ^ 2)]

lemma hasDerivAt_imbalance (u θ : ℝ) :
    HasDerivAt (imbalance u) ((-sin θ + u * cos θ) / (1 + u ^ 2)) θ :=
  ((hasDerivAt_cos θ).add ((hasDerivAt_sin θ).const_mul u)).div_const (1 + u ^ 2)

/-- Multiplying the spatial derivative by the dimensionless velocity recovers the pumping
equation along a trajectory of constant velocity. -/
lemma imbalance_rate_equation (u θ : ℝ) :
    u * deriv (imbalance u) θ = cos θ - imbalance u θ := by
  rw [(hasDerivAt_imbalance u θ).deriv, imbalance]
  field_simp [show 1 + u ^ 2 ≠ 0 by positivity]
  ring

/-- Along a constant-velocity path every solution of the optical-pumping equation differs
from the periodic response by its initial mismatch times `exp (-γt)`. -/
lemma transient_imbalance (γ u θ₀ : ℝ) {b : ℝ → ℝ}
    (hb : ∀ s, HasDerivAt b (γ * (cos (θ₀ + γ * u * s) - b s)) s) (t : ℝ) :
    b t - imbalance u (θ₀ + γ * u * t) = (b 0 - imbalance u θ₀) * exp (-(γ * t)) := by
  let p (s : ℝ) := imbalance u (θ₀ + γ * u * s)
  have hp (s : ℝ) : HasDerivAt p (γ * (cos (θ₀ + γ * u * s) - p s)) s := by
    have hd := (hasDerivAt_imbalance u (θ₀ + γ * u * s)).differentiableAt.hasDerivAt
    have ht := ((hasDerivAt_id s).const_mul (γ * u)).const_add θ₀
    convert hd.comp s ht using 1
    · rfl
    · dsimp only [p]
      rw [← imbalance_rate_equation]
      ring
  have hd (s : ℝ) : HasDerivAt (fun t => (b t - p t) * exp (γ * t)) 0 s := by
    have he := ((hasDerivAt_id s).const_mul γ).exp
    convert ((hb s).sub (hp s)).mul he using 1
    · rfl
    · simp only [Pi.sub_apply, id_eq]
      ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [exp_neg, ← div_eq_mul_inv, eq_div_iff (exp_pos _).ne']
  simpa only [p, mul_zero, add_zero, exp_zero, mul_one] using hc

/-!

## B. Velocity-dependent force

-/

/-- Population-weighted dipole force along the beam axis at phase `θ`. -/
def force (A k u θ : ℝ) : ℝ := -(2 * A * k) * sin θ * imbalance u θ

/-- This force averages the two physical gradients, with `dθ/dz = 2k`. -/
lemma force_eq_weighted_gradients (A k u θ : ℝ) :
    force A k u θ = -(2 * k) *
      (((1 - imbalance u θ) / 2) * deriv (lightShift .plus A) θ +
        ((1 + imbalance u θ) / 2) * deriv (lightShift .minus A) θ) := by
  change force A k u θ = -(2 * k) * (((1 - imbalance u θ) / 2) * deriv (fun y => A * cos y) θ +
    ((1 + imbalance u θ) / 2) * deriv (fun y => -A * cos y) θ)
  rw [((hasDerivAt_cos θ).const_mul A).deriv, ((hasDerivAt_cos θ).const_mul (-A)).deriv, force]
  ring

/-- Uniform spatial average over one period in the polarization phase. -/
def phaseMean (f : ℝ → ℝ) : ℝ := (∫ θ in 0..(2 * π), f θ) / (2 * π)

/-- Dipole force averaged over a complete polarization period at fixed velocity. -/
def meanForce (A k u : ℝ) : ℝ := phaseMean (force A k u)

/-- The out-of-phase sine component of the optical-pumping response produces the mean force. -/
lemma meanForce_eq (A k u : ℝ) : meanForce A k u = -(A * k) * u / (1 + u ^ 2) := by
  have hf : force A k u = fun θ =>
      (-(2 * A * k) / (1 + u ^ 2)) * (sin θ * cos θ + u * sin θ ^ 2) := by
    funext θ
    unfold force imbalance
    ring
  rw [meanForce, phaseMean, hf, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (f := fun x : ℝ => sin x * cos x)
      (g := fun x : ℝ => u * sin x ^ 2)
      (continuous_sin.mul continuous_cos |>.intervalIntegrable ..)
      ((continuous_const.mul (continuous_sin.pow 2)).intervalIntegrable ..),
    intervalIntegral.integral_const_mul, integral_sin_mul_cos₁, integral_sin_sq]
  simp only [sin_zero, sin_two_pi, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero, zero_div,
    zero_add]
  field_simp [pi_ne_zero, show 1 + u ^ 2 ≠ 0 by positivity]

/-- In a red-detuned lattice every nonzero velocity experiences negative mean mechanical power. -/
lemma meanForce_mul_velocity_neg {A k γ v : ℝ} (hA : 0 < A) (hk : 0 < k) (hγ : 0 < γ)
    (hv : v ≠ 0) : meanForce A k (2 * k * v / γ) * v < 0 := by
  rw [meanForce_eq]
  have hform : -(A * k) * (2 * k * v / γ) / (1 + (2 * k * v / γ) ^ 2) * v =
      -(2 * A * k ^ 2 * v ^ 2) / γ / (1 + (2 * k * v / γ) ^ 2) := by ring
  rw [hform]
  exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hγ)
    (by positivity)

/-- The drag in the positive direction never exceeds half the force scale `Ak`. -/
lemma drag_le_half {A k : ℝ} (hA : 0 ≤ A) (hk : 0 ≤ k) (u : ℝ) :
    -meanForce A k u ≤ A * k / 2 := by
  simp only [meanForce_eq, neg_mul, neg_div, neg_neg]
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [mul_nonneg (mul_nonneg hA hk) (sq_nonneg (u - 1))]

/-- The sharp maximum drag occurs at `u = 1`, or `v = γ/(2k)`. -/
lemma drag_max_iff {A k : ℝ} (hA : 0 < A) (hk : 0 < k) (u : ℝ) :
    -meanForce A k u = A * k / 2 ↔ u = 1 := by
  simp only [meanForce_eq, neg_mul, neg_div, neg_neg]
  rw [div_eq_iff (by positivity)]
  constructor
  · intro h
    have hz : A * k * (u - 1) ^ 2 = 0 := by nlinarith only [h]
    have hs := (mul_eq_zero.mp hz).resolve_left (mul_pos hA hk).ne'
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hs)
  · rintro rfl
    ring

/-- Friction coefficient in physical velocity, given by the negative zero-speed slope. -/
def friction (A k γ : ℝ) : ℝ := 2 * A * k ^ 2 / γ

lemma hasDerivAt_meanForce_zero (A k γ : ℝ) :
    HasDerivAt (fun v => meanForce A k (2 * k * v / γ)) (-friction A k γ) 0 := by
  have hscaled : HasDerivAt (fun v : ℝ => 2 * k * v / γ) (2 * k / γ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * k)).div_const γ
  have hnum := hscaled.const_mul (-(A * k))
  have hden := (hscaled.pow 2).const_add 1
  simp_rw [meanForce_eq]
  convert hnum.div hden (by simp) using 1
  simp [friction]
  ring

/-- In the weak-excitation model the light shift and pumping rate are both proportional to
intensity, so the friction slope at zero velocity is independent of `s₀ > 0`. -/
lemma friction_eq (δ k : ℝ) {Γ s₀ : ℝ} (hΓ : 0 < Γ) (hs : 0 < s₀) :
    friction (amplitude δ s₀) k (pumpingRate Γ s₀) = -3 * (ℏ : ℝ) * k ^ 2 * δ / Γ := by
  unfold friction amplitude pumpingRate
  field_simp [hΓ.ne', hs.ne']
  ring

/-!

## C. Dipole-force diffusion and thermal energy

-/

/-- Local contribution of ground-state switching to momentum diffusion at rest. For opposite
forces `±2Ak sin θ` the force variance is the squared force times `1 - b²`. The two-state
correlation time is `1/γ`. Photon-recoil diffusion is neglected in this far-detuned model. -/
def switchingDiffusion (A k γ θ : ℝ) : ℝ :=
  (2 * A * k * sin θ) ^ 2 * (1 - (imbalance 0 θ) ^ 2) / γ

private lemma integral_sin_four_period :
    (∫ θ in 0..(2 * π), sin θ ^ 4) = 3 * π / 4 := by
  rw [show 4 = 2 + 2 by decide, integral_sin_pow 2, integral_sin_sq]
  norm_num [sin_two_pi]
  ring

/-- Averaging the switching contribution to diffusion over a complete polarization period. -/
lemma phaseMean_switchingDiffusion (A k γ : ℝ) :
    phaseMean (switchingDiffusion A k γ) = 3 * (A * k) ^ 2 / (2 * γ) := by
  have hf : switchingDiffusion A k γ = fun θ => ((2 * A * k) ^ 2 / γ) * sin θ ^ 4 := by
    funext θ
    simp only [switchingDiffusion, imbalance, zero_pow (by decide : 2 ≠ 0), zero_mul,
      add_zero, div_one]
    rw [show 1 - cos θ ^ 2 = sin θ ^ 2 by linarith only [sin_sq_add_cos_sq θ]]
    ring
  rw [phaseMean, hf, intervalIntegral.integral_const_mul, integral_sin_four_period]
  field_simp [pi_ne_zero]
  ring

/-- The Einstein estimate of `kBT` when the leading far-detuned diffusion mechanism is
switching between the two dipole forces. -/
def thermalEnergy (A k γ : ℝ) : ℝ := phaseMean (switchingDiffusion A k γ) / friction A k γ

/-- The predicted thermal energy is set by the light-shift modulation. -/
lemma thermalEnergy_eq {A k γ : ℝ} (hA : 0 < A) (hk : 0 < k) (hγ : 0 < γ) :
    thermalEnergy A k γ = 3 * A / 4 := by
  rw [thermalEnergy, phaseMean_switchingDiffusion, friction]
  field_simp [hA.ne', hk.ne', hγ.ne']
  ring

/-- In the far-detuned switching-only closure, the thermal energy falls below the two-level
Doppler benchmark precisely when `|δ| s₀ < 2Γ`. -/
lemma thermalEnergy_lt_doppler_iff {δ s₀ k Γ : ℝ} (hδ : δ < 0) (hs : 0 < s₀) (hk : 0 < k)
    (hΓ : 0 < Γ) :
    thermalEnergy (amplitude δ s₀) k (pumpingRate Γ s₀) < (ℏ : ℝ) * Γ / 2 ↔
      |δ| * s₀ < 2 * Γ := by
  have hA : 0 < amplitude δ s₀ := by
    unfold amplitude
    exact div_pos (mul_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr ℏ_pos) hδ) hs) (by norm_num)
  have hγ : 0 < pumpingRate Γ s₀ := by unfold pumpingRate; positivity
  rw [thermalEnergy_eq hA hk hγ, amplitude, abs_of_neg hδ]
  have heq : 3 * (-(ℏ : ℝ) * δ * s₀ / 3) / 4 = ((ℏ : ℝ) / 4) * (-δ * s₀) := by ring
  have hD : (ℏ : ℝ) * Γ / 2 = ((ℏ : ℝ) / 4) * (2 * Γ) := by ring
  rw [heq, hD, mul_lt_mul_iff_right₀ (div_pos ℏ_pos (by norm_num))]

/-- Comparison in temperature units with the optimum of the two-level Doppler model at the
same linewidth. The two cooling schemes use their respective equilibrium closures. -/
lemma temperature_lt_optimal_doppler_iff (kB : BoltzmannConstant) {δ s₀ k Γ : ℝ}
    (hδ : δ < 0) (hs : 0 < s₀) (hk : 0 < k) (hΓ : 0 < Γ) :
    thermalEnergy (amplitude δ s₀) k (pumpingRate Γ s₀) / (kB : ℝ) <
      DopplerCooling.dopplerTemperature kB Γ (-Γ / 2) ↔ |δ| * s₀ < 2 * Γ := by
  have hopt := (DopplerCooling.dopplerTemperature_eq_limit_iff kB hΓ
    (show -Γ / 2 < 0 by linarith)).2 rfl
  rw [hopt, div_lt_iff₀ kB.val_pos]
  have hcancel : (ℏ : ℝ) * Γ / (2 * (kB : ℝ)) * (kB : ℝ) = (ℏ : ℝ) * Γ / 2 := by
    field_simp [kB.val_ne_zero]
  rw [hcancel, thermalEnergy_lt_doppler_iff hδ hs hk hΓ]

end ColdAtoms.SubDoppler
