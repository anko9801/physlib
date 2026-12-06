/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.RotatingTrapHydrodynamics
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Landau thresholds of surface modes and the quadrupole bifurcation

A Thomas–Fermi condensate in an isotropic harmonic trap has surface modes of frequency
`ω_l = √l ω`. Their energetic (Landau) thresholds under rotation, the resonance of an elliptic
stirrer and the bifurcation of the stationary quadrupolar flow all meet at `Ω = ω / √2`.

## i. Overview

In the frame rotating at `Ω` a surface mode of angular momentum `l` has frequency
`ω_l - l Ω`, which is negative, so that the mode lowers the rotating-frame energy, exactly when
`Ω > ω_l / l = ω / √l`. These Landau thresholds decrease strictly with `l` and tend to zero; the
quadrupole `l = 2` threshold is `ω / √2`.

An elliptic deformation rotating at `Ω` drives the `l = 2` mode at frequency `2 Ω` in the lab
frame, so it is resonant at `2 Ω = ω₂`, again at `Ω = ω / √2`. Finally, the stationary cubic of
`RotatingTrapHydrodynamics` (in units `ω = 1`) has, for a vanishing trap anisotropy, a
nonzero quadrupolar flow exactly when `Ω² > 1 / 2`: the symmetry-breaking branch bifurcates
at the quadrupole Landau threshold. The two non-trivial flows are `a = ±√(2 Ω² - 1)`.

The surface-mode frequencies `ω_l = √l ω` are the Thomas–Fermi hydrodynamic result
(Stringari 1996) and enter as a definition.

## ii. Key results

- `rotatingFrequency_neg_iff` : the Landau threshold `Ω > ω / √l`.
- `landauThreshold_strictAnti` and `landauThreshold_two` : thresholds decrease, quadrupole at
  `ω / √2`.
- `quadrupole_resonance_iff` : the elliptic stirrer is resonant at `Ω = ω / √2`.
- `exists_nonzero_flow_iff` and `stationary_flow_eq` : the bifurcation of the quadrupolar flow at
  `Ω² = 1 / 2`.

## iii. Table of contents

- A. Landau thresholds
- B. Resonance and bifurcation

## iv. References

- S. Stringari, *Collective excitations of a trapped Bose-condensed gas*, Phys. Rev. Lett. 77
  (1996), 2360. https://doi.org/10.1103/PhysRevLett.77.2360
- F. Dalfovo and S. Stringari, *Shape deformations and angular-momentum transfer in trapped
  Bose–Einstein condensates*, Phys. Rev. A 63 (2001), 011601.
- A. Recati, F. Zambelli and S. Stringari, *Overcritical rotation of a trapped Bose–Einstein
  condensate*, Phys. Rev. Lett. 86 (2001), 377.
-/

@[expose] public noncomputable section

namespace ColdAtoms.RotatingSurfaceModes

open Real

/-! ## A. Landau thresholds -/

/-- The Thomas–Fermi surface-mode frequency `ω_l = √l ω`. -/
def surfaceFrequency (ω : ℝ) (l : ℕ) : ℝ := √l * ω

/-- The surface-mode frequency in the frame rotating at `Ω`. -/
def rotatingFrequency (ω Ω : ℝ) (l : ℕ) : ℝ := surfaceFrequency ω l - l * Ω

/-- The Landau threshold `ω / √l` of the mode `l`. -/
def landauThreshold (ω : ℝ) (l : ℕ) : ℝ := ω / √l

/-- **Landau criterion.** For `l ≥ 1` the mode `l` has negative frequency in the rotating frame
exactly above its threshold `ω / √l`. -/
lemma rotatingFrequency_neg_iff {ω : ℝ} (Ω : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    rotatingFrequency ω Ω l < 0 ↔ landauThreshold ω l < Ω := by
  have hs : 0 < √(l : ℝ) := sqrt_pos.2 (by exact_mod_cast hl)
  have hsq : √(l : ℝ) * √(l : ℝ) = l := mul_self_sqrt (Nat.cast_nonneg l)
  have hlΩ : (l : ℝ) * Ω = √(l : ℝ) * (Ω * √(l : ℝ)) := by linear_combination (-Ω) * hsq
  unfold rotatingFrequency surfaceFrequency landauThreshold
  rw [div_lt_iff₀ hs, sub_neg, hlΩ]
  exact ⟨fun h => lt_of_mul_lt_mul_left h hs.le, fun h => mul_lt_mul_of_pos_left h hs⟩

/-- **Thresholds decrease.** For `ω > 0` the Landau thresholds are strictly decreasing in `l`. -/
lemma landauThreshold_strictAnti {ω : ℝ} (hω : 0 < ω) {l m : ℕ} (hl : 1 ≤ l) (hlm : l < m) :
    landauThreshold ω m < landauThreshold ω l := by
  unfold landauThreshold
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  apply div_lt_div_of_pos_left hω (sqrt_pos.2 hl')
  exact sqrt_lt_sqrt hl'.le (by exact_mod_cast hlm)

/-- The thresholds tend to zero: every rotation exceeds the threshold of some mode. -/
lemma exists_landauThreshold_lt {ω Ω : ℝ} (hω : 0 < ω) (hΩ : 0 < Ω) :
    ∃ l : ℕ, 1 ≤ l ∧ landauThreshold ω l < Ω := by
  obtain ⟨l, hl⟩ := exists_nat_gt ((ω / Ω) ^ 2)
  have hl1 : 1 ≤ l := by
    rcases Nat.eq_zero_or_pos l with rfl | h
    · simp at hl; nlinarith [sq_nonneg (ω / Ω)]
    · exact h
  refine ⟨l, hl1, ?_⟩
  unfold landauThreshold
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl1
  rw [div_lt_iff₀ (sqrt_pos.2 hl')]
  have h1 : ω / Ω < √(l : ℝ) := by
    rw [← sqrt_sq (div_pos hω hΩ).le]; exact sqrt_lt_sqrt (sq_nonneg _) hl
  rw [div_lt_iff₀ hΩ] at h1
  linarith

/-- The quadrupole threshold is `ω / √2`. -/
lemma landauThreshold_two (ω : ℝ) : landauThreshold ω 2 = ω / √2 := by
  simp [landauThreshold]

/-! ## B. Resonance and bifurcation -/

/-- **Quadrupole resonance.** An elliptic deformation rotating at `Ω ≥ 0` drives the quadrupole
mode at `2 Ω`; it is resonant exactly at the quadrupole Landau threshold. -/
lemma quadrupole_resonance_iff {ω Ω : ℝ} :
    2 * Ω = surfaceFrequency ω 2 ↔ Ω = landauThreshold ω 2 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsq : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  simp only [surfaceFrequency, landauThreshold, Nat.cast_ofNat]
  rw [eq_div_iff h2.ne']
  constructor
  · intro h; linear_combination (√2 / 2) * h + (ω / 2) * hsq
  · intro h; linear_combination √2 * h - Ω * hsq

open RotatingTrapHydrodynamics in
/-- **Bifurcation of the quadrupolar flow.** In an isotropic trap (`ε = 0`, units `ω = 1`) a
stationary Thomas–Fermi state with a nonzero quadrupolar flow exists exactly when `Ω² > 1 / 2`,
that is above the quadrupole Landau threshold. -/
lemma exists_nonzero_flow_iff (μ Ω : ℝ) :
    (∃ a ≠ 0, ∀ x y, bernoulli μ 0 Ω a x y = μ ∧ fluxDivergence μ 0 Ω a x y = 0) ↔
      1 / 2 < Ω ^ 2 := by
  simp only [stationary_iff, zero_mul, add_zero]
  constructor
  · rintro ⟨a, ha, h⟩
    have : a ^ 2 = 2 * Ω ^ 2 - 1 := by
      have := (mul_eq_zero.1 (show a * (a ^ 2 + (1 - 2 * Ω ^ 2)) = 0 by linear_combination h))
      rcases this with h | h
      · exact absurd h ha
      · linarith
    nlinarith [sq_pos_of_ne_zero ha]
  · intro h
    refine ⟨√(2 * Ω ^ 2 - 1), (sqrt_pos.2 (by linarith)).ne', ?_⟩
    have hs : √(2 * Ω ^ 2 - 1) ^ 2 = 2 * Ω ^ 2 - 1 := sq_sqrt (by linarith)
    linear_combination √(2 * Ω ^ 2 - 1) * hs

open RotatingTrapHydrodynamics in
/-- The nonzero flows of the bifurcated branch are `a = ±√(2 Ω² - 1)`. -/
lemma stationary_flow_eq {Ω a : ℝ} (ha : a ≠ 0) (h : a ^ 3 + (1 - 2 * Ω ^ 2) * a + 0 * Ω = 0) :
    a = √(2 * Ω ^ 2 - 1) ∨ a = -√(2 * Ω ^ 2 - 1) := by
  have hsq : a ^ 2 = 2 * Ω ^ 2 - 1 := by
    rcases mul_eq_zero.1 (show a * (a ^ 2 + (1 - 2 * Ω ^ 2)) = 0 by linear_combination h) with
      h | h
    · exact absurd h ha
    · linarith
  rcases le_or_gt 0 a with h0 | h0
  · left; rw [← hsq, sqrt_sq h0]
  · right; rw [← hsq, sqrt_sq_eq_abs, abs_of_neg h0]; ring

end ColdAtoms.RotatingSurfaceModes
