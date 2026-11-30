/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Physlib.QuantumMechanics.PlanckConstant
public import Physlib.StatisticalMechanics.BoltzmannConstant

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination

/-!

# Doppler cooling in optical molasses

Two counterpropagating beams damp motion of a red-detuned atom in the weak-excitation model.

## i. Overview

Take a two-level atom and two plane waves of equal intensity. The linewidth is `Γ > 0`,
the laser detuning is `δ = ωlaser − ωatom`, and the wave number is `k > 0`. Work to leading
order in the on-resonance saturation parameter `s = I/I₀`. In this limit the beams scatter
independently with a Lorentzian line profile. Use the variables `x = 2δ/Γ` and `u = 2kv/Γ`,
and measure force in units of `ℏkΓs/2`. The full velocity dependence of this model gives the
sign of the mechanical power and the derivative at rest.

For the thermal balance, use linear friction, the zero-velocity scattering rate and the
small-recoil approximation. The diffusion coefficient below is for axial emission in an
ideal one-dimensional model. It also gives the per-axis coefficient for equivalent axes
in balanced three-dimensional molasses with isotropic spontaneous emission.

## ii. Key results

- `force_mul_velocity_neg` gives strict mechanical energy loss at every nonzero velocity.
- `hasDerivAt_force_zero` identifies the friction coefficient from the derivative.
- `friction_eq_max_iff` locates maximum damping at fixed low intensity.
- `temperature_eq_half_iff` characterizes the unique optimum of the thermal balance.
- `dopplerTemperature_eq_limit_iff` expresses the optimum in dimensional variables.

## iii. Table of contents

- A. Scattering force and friction
- B. Diffusion and equilibrium temperature

## iv. References

* P. D. Lett et al., [Optical molasses](https://doi.org/10.1364/JOSAB.6.002084),
  J. Opt. Soc. Am. B 6, 2084–2107 (1989), section 2, equations (1)–(4) and (8)–(13).

-/

@[expose] public section

namespace ColdAtoms.DopplerCooling

open Constants

noncomputable section

/-!

## A. Scattering force and friction

-/

/-- Single-beam scattering rate divided by its on-resonance value `Γs/2`. -/
def lineProfile (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹

/-- The signed net force in units of `ℏkΓs/2`. The two beams see opposite Doppler shifts. -/
def force (x u : ℝ) : ℝ := lineProfile (x - u) - lineProfile (x + u)

/-- Reversing the velocity exchanges the two beams. -/
@[simp] lemma force_neg_velocity (x u : ℝ) : force x (-u) = -force x u := by
  simp [force, sub_eq_add_neg, add_comm]

/-- Equal scattering rates cancel at rest. -/
@[simp] lemma force_zero (x : ℝ) : force x 0 = 0 := by simp [force]

/-- Factoring the force isolates the detuning and the velocity in the numerator. -/
lemma force_eq_factorized (x u : ℝ) :
    force x u = 4 * x * u / ((1 + (x - u) ^ 2) * (1 + (x + u) ^ 2)) := by
  unfold force lineProfile
  have hsub : 1 + (x - u) ^ 2 ≠ 0 := by positivity
  have hadd : 1 + (x + u) ^ 2 ≠ 0 := by positivity
  field_simp [hsub, hadd]
  ring

/-- For red detuning the force extracts kinetic energy at every nonzero velocity. -/
lemma force_mul_velocity_neg {x u : ℝ} (hx : x < 0) (hu : u ≠ 0) : force x u * u < 0 := by
  rw [force_eq_factorized, div_mul_eq_mul_div]
  apply div_neg_of_neg_of_pos _ (by positivity)
  calc 4 * x * u * u = (4 * x) * u ^ 2 := by ring
    _ < 0 := mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hu)

/-- Linear friction coefficient in units of `ℏk²s`, with force convention `F = -αv`. -/
def friction (x : ℝ) : ℝ := -(4 * x) / (1 + x ^ 2) ^ 2

lemma friction_pos {x : ℝ} (hx : x < 0) : 0 < friction x := by
  exact div_pos (by linarith) (by positivity)

/-- The slope of the single-beam Lorentzian. -/
lemma hasDerivAt_lineProfile (x : ℝ) :
    HasDerivAt lineProfile (-(2 * x) / (1 + x ^ 2) ^ 2) x := by
  have hd : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_add 1
  exact hd.inv (by dsimp; positivity)

/-- Differentiating the two shifted scattering rates at rest gives linear friction. -/
lemma hasDerivAt_force_zero (x : ℝ) : HasDerivAt (force x) (-friction x) 0 := by
  have hminus := (hasDerivAt_lineProfile (x - 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_sub x)
  have hplus := (hasDerivAt_lineProfile (x + 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add x)
  convert hminus.sub hplus using 1
  · rfl
  · unfold friction
    simp only [sub_zero, add_zero, mul_neg, mul_one]
    ring

private lemma friction_gap_factor (r x : ℝ) (hr : r ^ 2 = 3) :
    9 * r * (1 + x ^ 2) ^ 2 + 48 * x =
      r * (1 + r * x) ^ 2 * ((1 - r * x) ^ 2 + 8) := by
  linear_combination -(16 * x + 6 * r * x ^ 2 + r * (3 + r ^ 2) * x ^ 4) * hr

/-- The damping coefficient at fixed intensity has a sharp upper bound. -/
lemma friction_le_max (x : ℝ) : friction x ≤ 3 * Real.sqrt 3 / 4 := by
  rw [friction, div_le_iff₀ (by positivity)]
  have h := friction_gap_factor (Real.sqrt 3) x (Real.sq_sqrt (by norm_num))
  have hpos : 0 ≤ Real.sqrt 3 * (1 + Real.sqrt 3 * x) ^ 2 *
      ((1 - Real.sqrt 3 * x) ^ 2 + 8) := by positivity
  nlinarith only [h, hpos]

/-- Maximum damping is attained at `δ = -Γ/(2√3)` for fixed low intensity. -/
lemma friction_eq_max_iff (x : ℝ) :
    friction x = 3 * Real.sqrt 3 / 4 ↔ x = -1 / Real.sqrt 3 := by
  have hr : 0 < Real.sqrt 3 := by positivity
  have hp : 0 < (1 - Real.sqrt 3 * x) ^ 2 + 8 := by positivity
  have h := friction_gap_factor (Real.sqrt 3) x (Real.sq_sqrt (by norm_num))
  rw [friction, div_eq_iff (by positivity), eq_div_iff hr.ne']
  constructor
  · intro he
    have hz : Real.sqrt 3 * (1 + Real.sqrt 3 * x) ^ 2 *
        ((1 - Real.sqrt 3 * x) ^ 2 + 8) = 0 := by linarith only [h, he]
    have hs := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp.ne')).resolve_left hr.ne'
    linarith [eq_zero_of_pow_eq_zero hs]
  · intro he
    have hz : 1 + Real.sqrt 3 * x = 0 := by linarith
    rw [hz] at h
    linarith

/-!

## B. Diffusion and equilibrium temperature

-/

/-- The ratio `kBT/(ℏΓ)` obtained by balancing diffusion against linear friction. In units
of `ℏ²k²Γs`, the momentum diffusion coefficient at rest equals `lineProfile x`. -/
def temperature (x : ℝ) : ℝ := lineProfile x / friction x

/-- The normalized Einstein relation has a unique equilibrium for red detuning. -/
lemma equilibrium_iff {x t : ℝ} (hx : x < 0) :
    t * friction x = lineProfile x ↔ t = temperature x := by
  exact (eq_div_iff (friction_pos hx).ne').symm

/-- Temperature as a function of the signed detuning. -/
lemma temperature_eq {x : ℝ} (hx : x < 0) : temperature x = (1 + x ^ 2) / (-(4 * x)) := by
  unfold temperature lineProfile friction
  have hden : 1 + x ^ 2 ≠ 0 := by positivity
  field_simp [hden, hx.ne]

/-- The normalized Doppler temperature is bounded below by one half. -/
lemma half_le_temperature {x : ℝ} (hx : x < 0) : 1 / 2 ≤ temperature x := by
  rw [temperature_eq hx, le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg (x + 1)]

/-- The minimum occurs precisely one half-linewidth below resonance. -/
lemma temperature_eq_half_iff {x : ℝ} (hx : x < 0) : temperature x = 1 / 2 ↔ x = -1 := by
  rw [temperature_eq hx, div_eq_iff (by linarith)]
  constructor
  · intro h
    have hs : (x + 1) ^ 2 = 0 := by nlinarith
    have hz := eq_zero_of_pow_eq_zero hs
    linarith
  · rintro rfl
    norm_num

/-- Equilibrium temperature for linewidth `Γ` and detuning `δ` in radians per second.
Use `kB` in joules per temperature unit and Physlib's `ℏ` in joule-seconds. -/
def dopplerTemperature (kB : BoltzmannConstant) (Γ δ : ℝ) : ℝ :=
  (ℏ : ℝ) * Γ / (kB : ℝ) * temperature (2 * δ / Γ)

/-- With a positive linewidth and red detuning, the Doppler lower bound is `ℏΓ/(2kB)`. -/
lemma le_dopplerTemperature (kB : BoltzmannConstant) {Γ δ : ℝ} (hΓ : 0 < Γ) (hδ : δ < 0) :
    (ℏ : ℝ) * Γ / (2 * (kB : ℝ)) ≤ dopplerTemperature kB Γ δ := by
  have hx : 2 * δ / Γ < 0 := div_neg_of_neg_of_pos (by linarith) hΓ
  calc (ℏ : ℝ) * Γ / (2 * (kB : ℝ)) = (ℏ : ℝ) * Γ / (kB : ℝ) * (1 / 2) := by ring
    _ ≤ dopplerTemperature kB Γ δ :=
      mul_le_mul_of_nonneg_left (half_le_temperature hx) (div_pos (mul_pos ℏ_pos hΓ) kB.val_pos).le

/-- At fixed linewidth, exactly the detuning `δ = -Γ/2` realizes the Doppler limit. -/
lemma dopplerTemperature_eq_limit_iff (kB : BoltzmannConstant) {Γ δ : ℝ}
    (hΓ : 0 < Γ) (hδ : δ < 0) :
    dopplerTemperature kB Γ δ = (ℏ : ℝ) * Γ / (2 * (kB : ℝ)) ↔ δ = -Γ / 2 := by
  have hx : 2 * δ / Γ < 0 := div_neg_of_neg_of_pos (by linarith) hΓ
  have hscale := div_pos (mul_pos ℏ_pos hΓ) kB.val_pos
  rw [dopplerTemperature, show (ℏ : ℝ) * Γ / (2 * (kB : ℝ)) =
      (ℏ : ℝ) * Γ / (kB : ℝ) * (1 / 2) by ring, mul_right_inj' hscale.ne',
    temperature_eq_half_iff hx, div_eq_iff hΓ.ne']
  constructor <;> intro h <;> linarith

end

end ColdAtoms.DopplerCooling
