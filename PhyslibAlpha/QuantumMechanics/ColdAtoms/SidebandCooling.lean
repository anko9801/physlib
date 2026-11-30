/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quantum motional sideband cooling

The birth–death dynamics of a trapped atom give an exact stationary occupation and detuning.

## i. Overview

The weak-drive, first-order Lamb–Dicke model retains the first red and blue motional
sidebands of one harmonic mode. Their rate coefficients `A₋` and `A₊` multiply `n`
and `n+1`, respectively. The reflecting boundary at the ground state forces the
stationary probability current to vanish throughout the ladder. The unique normalized
distribution is geometric and its mean is `A₊/(A₋ - A₊)`.

With Lorentzian sideband coefficients of half-width `γ = Γ/2` and equal prefactors,
red detuning gives a stationary distribution. We optimize its mean occupation over all
red detunings. The effective rate model keeps the first motional sidebands and assumes
that there is no additional carrier-recoil heating or external noise.

## ii. Key results

- `existsUnique_stationary` derives the normalized distribution on the infinite ladder.
- `hasSum_occupation` evaluates the mean as a convergent geometric moment.
- `meanOccupation_eq` gives the Lorentzian sideband temperature in phonon units.
- `minimum_meanOccupation` and `meanOccupation_eq_minimum_iff` give the sharp optimum.

## iii. Table of contents

- A. Probability current on the motional ladder
- B. Sideband rates and optimal detuning

## iv. References

- D. J. Wineland and W. M. Itano, *Laser cooling of atoms*, Phys. Rev. A 20, 1521
  (1979), https://doi.org/10.1103/PhysRevA.20.1521.
- F. Diedrich et al., *Laser cooling to the zero-point energy of motion*,
  Phys. Rev. Lett. 62, 403 (1989), https://tf.nist.gov/general/pdf/960.pdf.
-/

@[expose] public noncomputable section

namespace ColdAtoms.SidebandCooling

/-!
## A. Probability current on the motional ladder
-/

/-- Net probability current from motional level `n` to level `n+1`. -/
def current (down up : ℝ) (P : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * (up * P n - down * P (n + 1))

/-- Stationarity is current balance at each level, including the bottom of the ladder. -/
def Stationary (down up : ℝ) (P : ℕ → ℝ) : Prop :=
  current down up P 0 = 0 ∧ ∀ n, current down up P (n + 1) = current down up P n

/-- For `q = A₊/A₋ < 1`, the normalized geometric weights on the motional levels. -/
def population (q : ℝ) (n : ℕ) : ℝ := (1 - q) * q ^ n

lemma population_nonneg {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    0 ≤ population q n := mul_nonneg (sub_nonneg.mpr hq'.le) (pow_nonneg hq _)

lemma hasSum_population {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) : HasSum (population q) 1 := by
  have hs := (hasSum_geometric_of_abs_lt_one (by rwa [abs_of_nonneg hq])).mul_left (1 - q)
  unfold population
  simpa [sub_ne_zero.mpr hq'.ne'] using hs

/-- The reflecting boundary and stationarity imply detailed balance on every transition. -/
lemma stationary_iff_current_zero (down up : ℝ) (P : ℕ → ℝ) :
    Stationary down up P ↔ ∀ n, current down up P n = 0 := by
  constructor
  · rintro ⟨hzero, hstep⟩ n
    induction n with
    | zero => exact hzero
    | succ n ih => exact (hstep n).trans ih
  · intro h
    exact ⟨h 0, fun n => (h (n + 1)).trans (h n).symm⟩

/-- When cooling dominates heating there is a unique stationary probability distribution. -/
lemma existsUnique_stationary {down up : ℝ} (hup : 0 ≤ up) (hdown : up < down) :
    ∃! P : ℕ → ℝ, Stationary down up P ∧ (∀ n, 0 ≤ P n) ∧ HasSum P 1 := by
  let q := up / down
  have hd : 0 < down := hup.trans_lt hdown
  have hq : 0 ≤ q := div_nonneg hup hd.le
  have hq' : q < 1 := (div_lt_one hd).2 hdown
  have hqd : down * q = up := by dsimp [q]; field_simp
  refine ⟨population q, ⟨(stationary_iff_current_zero _ _ _).2 ?_, population_nonneg hq hq',
    hasSum_population hq hq'⟩, ?_⟩
  · intro n
    have hn : down * population q (n + 1) = up * population q n := by
      unfold population
      rw [pow_succ]
      linear_combination ((1 - q) * q ^ n) * hqd
    rw [current, hn, sub_self, mul_zero]
  · intro P hP
    have hrec (n : ℕ) : P (n + 1) = q * P n := by
      have hn := (stationary_iff_current_zero _ _ _).1 hP.1 n
      have hp : 0 < (n : ℝ) + 1 := by positivity
      have hb := (mul_eq_zero.mp hn).resolve_left hp.ne'
      apply (mul_right_inj' hd.ne').mp
      linear_combination -hb - (P n) * hqd
    have heq : P = fun n : ℕ => P 0 * q ^ n := by
      funext n
      induction n with
      | zero => simp
      | succ n ih => rw [hrec, ih, pow_succ]; ring
    have hs := (hasSum_geometric_of_abs_lt_one (by rwa [abs_of_nonneg hq])).mul_left (P 0)
    have hnorm := hP.2.2
    rw [heq] at hnorm
    have hp : 1 = P 0 * (1 - q)⁻¹ := hnorm.unique hs
    have hp₀ : P 0 = 1 - q := by field_simp [sub_ne_zero.mpr hq'.ne'] at hp; linarith
    change P = fun n => (1 - q) * q ^ n
    simpa [hp₀] using heq

/-- The stationary mean occupation is the first moment of the geometric distribution. -/
lemma hasSum_occupation {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    HasSum (fun n : ℕ => (n : ℝ) * population q n) (q / (1 - q)) := by
  have hn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq]
  have hs := (hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left (1 - q)
  convert hs using 1
  · funext n
    unfold population
    ring
  · field_simp [sub_ne_zero.mpr hq'.ne']

/-!
## B. Sideband rates and optimal detuning
-/

/-- Unsaturated Lorentzian with half-width `γ`. The common prefactor cancels at equilibrium. -/
def line (γ δ : ℝ) : ℝ := ((γ ^ 2 + δ ^ 2))⁻¹

/-- Mean occupation for the Lorentzian heating and cooling sidebands. -/
def meanOccupation (γ ω δ : ℝ) : ℝ :=
  let q := line γ (δ - ω) / line γ (δ + ω)
  q / (1 - q)

/-- At red detuning the phonon loss coefficient exceeds the phonon gain coefficient. -/
lemma line_blue_lt_red {γ ω δ : ℝ} (hγ : 0 < γ) (hω : 0 < ω) (hδ : δ < 0) :
    line γ (δ - ω) < line γ (δ + ω) := by
  unfold line
  rw [← one_div, ← one_div]
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith [mul_neg_of_neg_of_pos hδ hω]

/-- At red detuning the mean occupation is the red-sideband Lorentzian denominator
divided by the red-blue denominator difference. -/
lemma meanOccupation_eq {γ ω δ : ℝ} (hγ : 0 < γ) (hω : 0 < ω) (hδ : δ < 0) :
    meanOccupation γ ω δ = (γ ^ 2 + (δ + ω) ^ 2) / (-(4 * δ * ω)) := by
  have hred : 0 < γ ^ 2 + (δ + ω) ^ 2 := by positivity
  have hblue : 0 < γ ^ 2 + (δ - ω) ^ 2 := by positivity
  have hratio : line γ (δ - ω) / line γ (δ + ω) =
      (γ ^ 2 + (δ + ω) ^ 2) / (γ ^ 2 + (δ - ω) ^ 2) := by
    unfold line
    field_simp
  have hdiff : γ ^ 2 + (δ - ω) ^ 2 - (γ ^ 2 + (δ + ω) ^ 2) = -(4 * δ * ω) := by ring
  unfold meanOccupation
  dsimp only
  rw [hratio, ← hdiff]
  have hden :
      1 - (γ ^ 2 + (δ + ω) ^ 2) / (γ ^ 2 + (δ - ω) ^ 2) =
        (γ ^ 2 + (δ - ω) ^ 2 - (γ ^ 2 + (δ + ω) ^ 2)) / (γ ^ 2 + (δ - ω) ^ 2) := by
    field_simp
  rw [hden]
  have hp : 0 < γ ^ 2 + (δ - ω) ^ 2 - (γ ^ 2 + (δ + ω) ^ 2) := by
    rw [hdiff]
    nlinarith [mul_neg_of_neg_of_pos hδ hω]
  field_simp [hblue.ne', hp.ne']

/-- At the first red sideband the finite-linewidth contribution is `(γ/(2ω))²`. -/
lemma meanOccupation_resonant_red {γ ω : ℝ} (hγ : 0 < γ) (hω : 0 < ω) :
    meanOccupation γ ω (-ω) = (γ / (2 * ω)) ^ 2 := by
  rw [meanOccupation_eq hγ hω (neg_lt_zero.mpr hω)]
  field_simp
  ring

private lemma meanOccupation_excess {γ ω δ : ℝ} (hγ : 0 < γ) (hω : 0 < ω) (hδ : δ < 0) :
    meanOccupation γ ω δ - (Real.sqrt (γ ^ 2 + ω ^ 2) / ω - 1) / 2 =
      (-δ - Real.sqrt (γ ^ 2 + ω ^ 2)) ^ 2 / (-(4 * δ * ω)) := by
  rw [meanOccupation_eq hγ hω hδ]
  have hs : Real.sqrt (γ ^ 2 + ω ^ 2) ^ 2 = γ ^ 2 + ω ^ 2 := Real.sq_sqrt (by positivity)
  field_simp [hω.ne', hδ.ne]
  nlinarith

/-- Lower bound on the steady motional occupation over all red detunings. -/
lemma minimum_meanOccupation {γ ω δ : ℝ} (hγ : 0 < γ) (hω : 0 < ω) (hδ : δ < 0) :
    (Real.sqrt (γ ^ 2 + ω ^ 2) / ω - 1) / 2 ≤ meanOccupation γ ω δ := by
  have hd : 0 < -(4 * δ * ω) := neg_pos.mpr
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hδ) hω)
  apply sub_nonneg.mp
  rw [meanOccupation_excess hγ hω hδ]
  exact div_nonneg (sq_nonneg _) hd.le

/-- The unique optimum includes a finite-linewidth shift away from the red sideband. -/
lemma meanOccupation_eq_minimum_iff {γ ω δ : ℝ} (hγ : 0 < γ) (hω : 0 < ω) (hδ : δ < 0) :
    meanOccupation γ ω δ = (Real.sqrt (γ ^ 2 + ω ^ 2) / ω - 1) / 2 ↔
      δ = -Real.sqrt (γ ^ 2 + ω ^ 2) := by
  rw [← sub_eq_zero, meanOccupation_excess hγ hω hδ]
  have hd : -(4 * δ * ω) ≠ 0 := by
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hδ.ne) hω.ne')
  simp [div_eq_zero_iff, hd, sub_eq_zero, neg_eq_iff_eq_neg]

/-- Adding equal recoil diffusion to the two rate coefficients leaves their difference fixed
and adds the recoil rate divided by that difference to the mean occupation. -/
lemma meanOccupation_with_recoil {down up recoil : ℝ} (hup : 0 ≤ up) (hdown : up < down)
    (hr : 0 ≤ recoil) :
    HasSum (fun n : ℕ => (n : ℝ) * population ((up + recoil) / (down + recoil)) n)
      (up / (down - up) + recoil / (down - up)) := by
  have hd : 0 < down + recoil := add_pos_of_pos_of_nonneg (hup.trans_lt hdown) hr
  have hq : 0 ≤ (up + recoil) / (down + recoil) := div_nonneg (add_nonneg hup hr) hd.le
  have hq' : (up + recoil) / (down + recoil) < 1 := (div_lt_one hd).2 (by linarith)
  convert hasSum_occupation hq hq' using 1
  have hden : 1 - (up + recoil) / (down + recoil) = (down - up) / (down + recoil) := by
    field_simp
    ring
  rw [hden, ← add_div]
  field_simp [(sub_pos.mpr hdown).ne']

end ColdAtoms.SidebandCooling
