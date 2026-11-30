/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.OpticalLattice
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.SigmaPolarizationCooling
import Mathlib.Topology.Algebra.Ring.Basic

/-!

# Temperature of counterpropagating circular-polarization molasses

The friction of σ⁺–σ⁻ molasses and a diffusion model give the equilibrium thermal energy.

## i. Overview

The module `SigmaPolarizationCooling` derives the linear velocity slope of the mean force in
one-dimensional σ⁺–σ⁻ molasses from the reduced stationary optical Bloch equations. With
`d = δ/Γ` that slope is `120/17 · ℏ k² d / (5 + 4 d²)`. We call its negative the friction
coefficient `α`. It is positive at red detuning and independent of intensity.

Balancing friction against momentum diffusion `D` gives the Einstein estimate `k_B T = D/α`.
We do not derive `D`. As a stated assumption we take the weak-excitation form
`D = ℏ² k² c_D Γ s₀` with a positive parameter `c_D`. The intensity of σ⁺–σ⁻ light is uniform,
so `D` needs no spatial average. For results at fixed detuning `c_D` may stand for any
detuning-dependent coefficient. The bound in terms of the Rabi frequency `Ω` uses one value of
`c_D` for all detunings. Under this assumption `k_B T` is linear in the saturation parameter
`s₀` and vanishes as the intensity goes to zero. With `s₀ = 2Ω²/(4δ² + Γ²)` it lies between
`17 c_D/60 · ℏΩ²/|δ|` and `17 c_D/12 · ℏΩ²/|δ|` for every red detuning.

Section C proves a recoil bound for any linear-friction model. If the force at the edge `v_c`
of the linear range is at most `ℏ k R`, if `D ≥ ℏ² k² R`, and if `v_c ≥ ℏ k / M`, then
`D/α ≥ 2 E_R` with `E_R = ℏ² k² / (2M)`. The force of `SigmaPolarizationCooling` does not fix
`v_c` or `R` without a further choice, so this bound is kept general. Its contrapositive says
that where `D/α < 2 E_R`, the hypotheses fail. For the σ⁺–σ⁻ estimate this happens at low
enough intensity.

Two steps remain. One is the derivation of `D` from the full optical Bloch equations for the
transition with ground angular momentum one and excited angular momentum two. The other is a
fully quantum treatment of the low-velocity regime, where the semiclassical estimate falls
below the recoil scale.

## ii. Key results

- `hasDerivAt_force_zero_eq_neg_friction` identifies the friction coefficient.
- `thermalEnergy_eq` shows `k_B T` is linear in the saturation parameter.
- `thermalEnergy_saturation_le` bounds `k_B T` by `17 c_D/12 · ℏΩ²/|δ|`.
- `thermalEnergy_lt_doppler_iff` gives the sub-Doppler condition on the saturation parameter.
- `two_recoilEnergy_le` is the general recoil bound `2 E_R ≤ D/α`.

## iii. Table of contents

- A. Friction coefficient
- B. Diffusion and thermal energy
- C. The recoil scale

## iv. References

* J. Dalibard and C. Cohen-Tannoudji, *Laser cooling below the Doppler limit by polarization
  gradients: simple theoretical models*, J. Opt. Soc. Am. B 6, 2023–2045 (1989).
  https://doi.org/10.1364/JOSAB.6.002023
-/

@[expose] public noncomputable section

namespace ColdAtoms.SigmaPolarizationTemperature

open Constants Filter Topology
open ColdAtoms.SigmaPolarizationCooling (force hasDerivAt_force_zero)
open ColdAtoms.OpticalLattice (recoilEnergy)

/-! ## A. Friction coefficient -/

/-- Friction coefficient `α` of σ⁺–σ⁻ molasses at detuning `d = δ/Γ` and wave number `k`,
with the convention that the force is `-α v` near zero velocity. -/
def friction (d k : ℝ) : ℝ := -(120 / 17 * ℏ * k ^ 2 * d / (5 + 4 * d ^ 2))

/-- The velocity slope of the reduced force at rest is minus the friction coefficient. -/
lemma hasDerivAt_force_zero_eq_neg_friction (d k : ℝ) {Γ s₀ : ℝ} (hΓ : 0 < Γ)
    (hs : 0 < s₀) : HasDerivAt (force d k Γ s₀) (-friction d k) 0 := by
  simpa [friction] using hasDerivAt_force_zero d k hΓ hs

lemma friction_pos {d k : ℝ} (hd : d < 0) (hk : k ≠ 0) : 0 < friction d k := by
  have := ℏ_pos
  have : 0 < -d := by linarith
  have : 0 < 5 + 4 * d ^ 2 := by positivity
  have : 0 < k ^ 2 := by positivity
  rw [friction, ← neg_div, ← mul_neg]
  positivity

/-! ## B. Diffusion and thermal energy -/

/-- Assumed momentum diffusion coefficient `ℏ² k² c_D Γ s₀` in weak, uniform σ⁺–σ⁻ light. -/
def diffusion (cD k Γ s₀ : ℝ) : ℝ := (ℏ : ℝ) ^ 2 * k ^ 2 * cD * Γ * s₀

/-- Einstein estimate `D/α` of the equilibrium thermal energy `k_B T`. -/
def thermalEnergy (cD d k Γ s₀ : ℝ) : ℝ := diffusion cD k Γ s₀ / friction d k

/-- Thermal energy per unit saturation parameter. -/
def thermalSlope (cD d Γ : ℝ) : ℝ := 17 * cD * ℏ * Γ * (5 + 4 * d ^ 2) / (120 * -d)

/-- The thermal energy is the thermal slope times the saturation parameter. -/
lemma thermalEnergy_eq (cD : ℝ) {d k : ℝ} (hd : d < 0) (hk : k ≠ 0) (Γ s₀ : ℝ) :
    thermalEnergy cD d k Γ s₀ = thermalSlope cD d Γ * s₀ := by
  have := ℏ_pos
  have : 5 + 4 * d ^ 2 ≠ 0 := by positivity
  rw [thermalEnergy, diffusion, friction, thermalSlope]
  field_simp [hd.ne, hk]

lemma thermalSlope_pos {cD d Γ : ℝ} (hcD : 0 < cD) (hd : d < 0) (hΓ : 0 < Γ) :
    0 < thermalSlope cD d Γ := by
  have := ℏ_pos
  have : 0 < -d := by linarith
  unfold thermalSlope
  positivity

/-- The thermal energy vanishes as the intensity goes to zero. -/
lemma tendsto_thermalEnergy_zero (cD : ℝ) {d k : ℝ} (hd : d < 0) (hk : k ≠ 0) (Γ : ℝ) :
    Tendsto (thermalEnergy cD d k Γ) (𝓝 0) (𝓝 0) := by
  have h : thermalEnergy cD d k Γ = fun s₀ => thermalSlope cD d Γ * s₀ :=
    funext (thermalEnergy_eq cD hd hk Γ)
  rw [h]
  simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (thermalSlope cD d Γ)

/-- Saturation parameter `2Ω²/(4δ² + Γ²)` of one beam with Rabi frequency `Ω`. -/
def saturation (Ω δ Γ : ℝ) : ℝ := 2 * Ω ^ 2 / (4 * δ ^ 2 + Γ ^ 2)

/-- In terms of the Rabi frequency the thermal energy is `ℏΩ²/|δ|` times a factor that moves
from `17 c_D/12` on resonance to `17 c_D/60` at large detuning. -/
lemma thermalEnergy_saturation_eq (cD k Ω : ℝ) {δ Γ : ℝ} (hδ : δ < 0) (hΓ : 0 < Γ)
    (hk : k ≠ 0) :
    thermalEnergy cD (δ / Γ) k Γ (saturation Ω δ Γ) =
      17 * cD / 60 * ((ℏ : ℝ) * Ω ^ 2 / |δ|) * ((5 * Γ ^ 2 + 4 * δ ^ 2) / (4 * δ ^ 2 + Γ ^ 2)) := by
  have hd : δ / Γ < 0 := div_neg_of_neg_of_pos hδ hΓ
  have : 0 < 4 * δ ^ 2 + Γ ^ 2 := by positivity
  rw [thermalEnergy_eq cD hd hk, thermalSlope, saturation, abs_of_neg hδ]
  field_simp [hδ.ne, hΓ.ne']
  ring

/-- Uniformly in red detuning, `k_B T ≤ 17 c_D/12 · ℏΩ²/|δ|`. -/
lemma thermalEnergy_saturation_le {cD : ℝ} (hcD : 0 ≤ cD) (k Ω : ℝ) {δ Γ : ℝ} (hδ : δ < 0)
    (hΓ : 0 < Γ) (hk : k ≠ 0) :
    thermalEnergy cD (δ / Γ) k Γ (saturation Ω δ Γ) ≤ 17 * cD / 12 * ((ℏ : ℝ) * Ω ^ 2 / |δ|) := by
  have := ℏ_pos
  have hD : 0 < 4 * δ ^ 2 + Γ ^ 2 := by positivity
  have hc : 0 ≤ 17 * cD / 60 * ((ℏ : ℝ) * Ω ^ 2 / |δ|) := by positivity
  have hr : (5 * Γ ^ 2 + 4 * δ ^ 2) / (4 * δ ^ 2 + Γ ^ 2) ≤ 5 := by
    rw [div_le_iff₀ hD]
    nlinarith [sq_nonneg δ]
  rw [thermalEnergy_saturation_eq cD k Ω hδ hΓ hk]
  calc _ ≤ 17 * cD / 60 * ((ℏ : ℝ) * Ω ^ 2 / |δ|) * 5 := mul_le_mul_of_nonneg_left hr hc
    _ = _ := by ring

/-- Uniformly in red detuning, `17 c_D/60 · ℏΩ²/|δ| ≤ k_B T`, so the scaling is sharp. -/
lemma le_thermalEnergy_saturation {cD : ℝ} (hcD : 0 ≤ cD) (k Ω : ℝ) {δ Γ : ℝ} (hδ : δ < 0)
    (hΓ : 0 < Γ) (hk : k ≠ 0) :
    17 * cD / 60 * ((ℏ : ℝ) * Ω ^ 2 / |δ|) ≤ thermalEnergy cD (δ / Γ) k Γ (saturation Ω δ Γ) := by
  have := ℏ_pos
  have hD : 0 < 4 * δ ^ 2 + Γ ^ 2 := by positivity
  have hc : 0 ≤ 17 * cD / 60 * ((ℏ : ℝ) * Ω ^ 2 / |δ|) := by positivity
  have hr : 1 ≤ (5 * Γ ^ 2 + 4 * δ ^ 2) / (4 * δ ^ 2 + Γ ^ 2) := by
    rw [le_div_iff₀ hD]
    nlinarith [sq_nonneg Γ]
  rw [thermalEnergy_saturation_eq cD k Ω hδ hΓ hk]
  simpa using mul_le_mul_of_nonneg_left hr hc

/-- The σ⁺–σ⁻ estimate lies below the two-level Doppler limit `ℏΓ/2` exactly when
`s₀ < 60 |d| / (17 c_D (5 + 4 d²))`. -/
lemma thermalEnergy_lt_doppler_iff {cD d k Γ : ℝ} (hcD : 0 < cD) (hd : d < 0) (hk : k ≠ 0)
    (hΓ : 0 < Γ) (s₀ : ℝ) :
    thermalEnergy cD d k Γ s₀ < (ℏ : ℝ) * Γ / 2 ↔
      s₀ < 60 * -d / (17 * cD * (5 + 4 * d ^ 2)) := by
  have := ℏ_pos
  have : 0 < -d := by linarith
  have h5 : 0 < 5 + 4 * d ^ 2 := by positivity
  have hq : 0 < 60 * -d / (17 * cD * (5 + 4 * d ^ 2)) := by positivity
  have hT : thermalSlope cD d Γ = (ℏ : ℝ) * Γ / 2 / (60 * -d / (17 * cD * (5 + 4 * d ^ 2))) := by
    rw [thermalSlope]
    field_simp
    ring
  rw [thermalEnergy_eq cD hd hk, hT, div_mul_eq_mul_div, div_lt_iff₀ hq]
  exact mul_lt_mul_iff_right₀ (by positivity)

/-! ## C. The recoil scale -/

/-- General recoil bound on the Einstein estimate. Suppose the linear force `α v_c` at the edge
`v_c` of its range is at most `ℏ k R`, that `D` contains the recoil diffusion `ℏ² k² R`, and
that `v_c` is at least the recoil velocity `ℏ k / M`. Then `2 E_R ≤ D/α`. -/
lemma two_recoilEnergy_le {α D R vc M k : ℝ} (hα : 0 < α) (hM : 0 < M) (hk : 0 < k)
    (hF : α * vc ≤ (ℏ : ℝ) * k * R) (hD : (ℏ : ℝ) ^ 2 * k ^ 2 * R ≤ D)
    (hvc : (ℏ : ℝ) * k / M ≤ vc) : 2 * recoilEnergy M k ≤ D / α := by
  have hℏ := ℏ_pos
  have hv : (ℏ : ℝ) * k * ((ℏ : ℝ) * k / M) ≤ (ℏ : ℝ) * k * vc :=
    mul_le_mul_of_nonneg_left hvc (by positivity)
  have hαv : α * ((ℏ : ℝ) * k * vc) ≤ (ℏ : ℝ) ^ 2 * k ^ 2 * R := by
    nlinarith [mul_le_mul_of_nonneg_left hF (by positivity : (0 : ℝ) ≤ (ℏ : ℝ) * k)]
  rw [recoilEnergy, le_div_iff₀ hα]
  have he : 2 * (((ℏ : ℝ) * k) ^ 2 / (2 * M)) = (ℏ : ℝ) * k * ((ℏ : ℝ) * k / M) := by
    field_simp
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left hv hα.le]

/-- Where the Einstein estimate is below `2 E_R` and the force and diffusion hypotheses of
`two_recoilEnergy_le` hold, the linear range is narrower than one recoil velocity. -/
lemma lt_recoilVelocity_of_lt {α D R vc M k : ℝ} (hα : 0 < α) (hM : 0 < M) (hk : 0 < k)
    (hF : α * vc ≤ (ℏ : ℝ) * k * R) (hD : (ℏ : ℝ) ^ 2 * k ^ 2 * R ≤ D)
    (hT : D / α < 2 * recoilEnergy M k) : vc < (ℏ : ℝ) * k / M :=
  lt_of_not_ge fun hvc => (two_recoilEnergy_le hα hM hk hF hD hvc).not_gt hT

/-- The σ⁺–σ⁻ estimate falls below `2 E_R` exactly at low enough saturation. -/
lemma thermalEnergy_lt_two_recoilEnergy_iff {cD d k Γ : ℝ} (hcD : 0 < cD) (hd : d < 0)
    (hk : k ≠ 0) (hΓ : 0 < Γ) (M s₀ : ℝ) :
    thermalEnergy cD d k Γ s₀ < 2 * recoilEnergy M k ↔
      s₀ < 2 * recoilEnergy M k / thermalSlope cD d Γ := by
  rw [thermalEnergy_eq cD hd hk, lt_div_iff₀ (thermalSlope_pos hcD hd hΓ), mul_comm]

end ColdAtoms.SigmaPolarizationTemperature
