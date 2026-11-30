/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Physlib.StatisticalMechanics.CanonicalEnsemble.TwoState

/-!
# Occupation of an ideal Bose or Fermi mode

Grand-canonical weights determine the mean atom number in a single spin-resolved mode.

## i. Overview

Write `x = β (ε - μ)` for the energy of a mode relative to the chemical potential in
thermal units. For bosons, occupations are natural numbers and their weights form a
geometric distribution when `x > 0`. For fermions, the Pauli constraint leaves two
states with effective energies `0` and `ε - μ`. We express their probabilities with
Physlib's two-state canonical ensemble. The slopes of both occupation functions are
derived in terms of the occupations themselves.

## ii. Key results

- `hasSum_boseProbability` and `hasSum_boseOccupation` establish normalization and mean.
- `twoState_probability_eq_fermiOccupation` identifies the occupied-state probability.
- `hasDerivAt_boseOccupation` and `hasDerivAt_fermiOccupation` give the thermal responses.
- `tendsto_fermiOccupation_of_lt` and `tendsto_fermiOccupation_of_gt` give the zero-temperature
  limit away from the chemical potential.

## iii. Table of contents

- A. Bose occupation
- B. Fermi occupation

## iv. References

- W. Ketterle and N. J. van Druten, *Bose-Einstein condensation of a finite number of
  particles trapped in one or three dimensions*, Phys. Rev. A 54, 656 (1996).
  https://doi.org/10.1103/PhysRevA.54.656
- E. Fermi, *Zur Quantelung des idealen einatomigen Gases*, Z. Phys. 36, 902 (1926).
  https://doi.org/10.1007/BF01400221
-/

@[expose] public noncomputable section

namespace ColdAtoms.QuantumStatistics

open Real

/-! ## A. Bose occupation -/

/-- The Bose-Einstein mean occupation at positive reduced energy. -/
def boseOccupation (x : ℝ) : ℝ := (exp x - 1)⁻¹

/-- Grand-canonical probability of finding exactly `n` bosons in the mode for `x > 0`. -/
def boseProbability (x : ℝ) (n : ℕ) : ℝ := (1 - exp (-x)) * exp (-x) ^ n

private lemma norm_boltzmannFactor_lt_one {x : ℝ} (hx : 0 < x) : ‖exp (-x)‖ < 1 := by
  rw [norm_of_nonneg (exp_pos _).le, exp_lt_one_iff]
  exact neg_lt_zero.mpr hx

lemma boseProbability_nonneg {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 ≤ boseProbability x n := by
  exact mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hx.le))) (by positivity)

/-- The full occupation-number distribution has total probability one. -/
lemma hasSum_boseProbability {x : ℝ} (hx : 0 < x) : HasSum (boseProbability x) 1 := by
  have h := hasSum_geometric_of_norm_lt_one (norm_boltzmannFactor_lt_one hx)
  have hd := (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))).ne'
  change HasSum (fun n : ℕ => (1 - exp (-x)) * exp (-x) ^ n) 1
  simpa [hd] using h.mul_left (1 - exp (-x))

/-- Summing occupation against the normalized geometric weights gives the Bose-Einstein law. -/
lemma hasSum_boseOccupation {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => (n : ℝ) * boseProbability x n) (boseOccupation x) := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (norm_boltzmannFactor_lt_one hx)).mul_left
    (1 - exp (-x))
  have hd := (sub_pos.mpr (one_lt_exp_iff.mpr hx)).ne'
  convert h using 1
  · funext n
    unfold boseProbability
    ring
  · rw [boseOccupation, exp_neg]
    field_simp [hd]

/-- The Bose occupation responds to reduced energy with slope `-n (1+n)`. -/
lemma hasDerivAt_boseOccupation {x : ℝ} (hx : 0 < x) :
    HasDerivAt boseOccupation (-(boseOccupation x * (1 + boseOccupation x))) x := by
  have hd := (sub_pos.mpr (one_lt_exp_iff.mpr hx)).ne'
  convert ((hasDerivAt_exp x).sub_const 1).inv hd using 1
  · ext t
    rfl
  · unfold boseOccupation
    field_simp [hd]
    ring

/-! ## B. Fermi occupation -/

/-- The Fermi-Dirac mean occupation for a spin-resolved fermion mode. -/
def fermiOccupation (x : ℝ) : ℝ := (exp x + 1)⁻¹

/-- For positive temperature the grand-canonical occupied-state probability is Fermi-Dirac. -/
lemma twoState_probability_eq_fermiOccupation (kB : BoltzmannConstant) {T : Temperature}
    (_hT : 0 < T.val) (ε μ : ℝ) :
    (CanonicalEnsemble.twoState 0 (ε - μ)).probability kB T 1 =
      fermiOccupation (T.β kB * (ε - μ)) := by
  rw [CanonicalEnsemble.probability, CanonicalEnsemble.mathematicalPartitionFunction_of_fintype,
    Fin.sum_univ_two]
  simp only [CanonicalEnsemble.twoState_energy_fst, CanonicalEnsemble.twoState_energy_snd,
    mul_zero, exp_zero, neg_mul, exp_neg, fermiOccupation]
  have hp := exp_pos ((T.β kB : ℝ) * (ε - μ))
  field_simp

/-- Finite reduced energy gives an occupation strictly between zero and one. -/
lemma fermiOccupation_mem_Ioo (x : ℝ) : fermiOccupation x ∈ Set.Ioo 0 1 := by
  have hp := exp_pos x
  constructor
  · exact inv_pos.mpr (by linarith)
  · exact inv_lt_one_of_one_lt₀ (by linarith)

/-- Interchanging particle and hole energies complements the Fermi probability. -/
lemma fermiOccupation_neg (x : ℝ) : fermiOccupation (-x) = 1 - fermiOccupation x := by
  have hp := exp_pos x
  rw [fermiOccupation, fermiOccupation, exp_neg]
  field_simp
  ring

/-- The Fermi occupation responds to reduced energy with slope `-n (1-n)`. -/
lemma hasDerivAt_fermiOccupation (x : ℝ) :
    HasDerivAt fermiOccupation (-(fermiOccupation x * (1 - fermiOccupation x))) x := by
  have hd : exp x + 1 ≠ 0 := by positivity
  convert ((hasDerivAt_exp x).add_const 1).inv hd using 1
  · ext t
    rfl
  · unfold fermiOccupation
    field_simp [hd]
    ring

open Filter Topology

/-- Strictly above the chemical potential the fermion mode empties as inverse temperature grows. -/
lemma tendsto_fermiOccupation_of_gt {ε μ : ℝ} (h : μ < ε) :
    Tendsto (fun b : ℝ => fermiOccupation (b * (ε - μ))) atTop (𝓝 0) := by
  have hb : Tendsto (fun b : ℝ => (ε - μ) * b) atTop atTop :=
    tendsto_id.const_mul_atTop (sub_pos.mpr h)
  have he := tendsto_atTop_add_const_right atTop 1 (tendsto_exp_atTop.comp hb)
  simpa [fermiOccupation, Function.comp_def, Pi.inv_def, mul_comm] using he.inv_tendsto_atTop

/-- Strictly below the chemical potential the fermion mode fills as inverse temperature grows. -/
lemma tendsto_fermiOccupation_of_lt {ε μ : ℝ} (h : ε < μ) :
    Tendsto (fun b : ℝ => fermiOccupation (b * (ε - μ))) atTop (𝓝 1) := by
  have hlim := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (tendsto_fermiOccupation_of_gt h)
  simp only [sub_zero] at hlim
  refine hlim.congr fun b => ?_
  rw [← fermiOccupation_neg]
  congr 1
  ring

/-- A level at the chemical potential is half occupied at every finite inverse temperature. -/
@[simp] lemma fermiOccupation_zero : fermiOccupation 0 = (1 : ℝ) / 2 := by
  norm_num [fermiOccupation]

end ColdAtoms.QuantumStatistics
