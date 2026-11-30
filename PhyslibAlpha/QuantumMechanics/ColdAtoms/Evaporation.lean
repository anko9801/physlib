/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Physlib.QuantumMechanics.PlanckConstant
public import Physlib.StatisticalMechanics.BoltzmannConstant

/-!

# Evaporative cooling in a harmonic trap

Removing the high-energy tail lowers the mean energy of the retained atoms.

## i. Overview

A finite sample consists of atoms or energy bins carrying nonnegative occupation weights.
An energy cut retains precisely the entries at or below the threshold. Provided that some
occupation remains and some is ejected, the mean energy per particle strictly decreases.
This accounting step works for any distribution of energies.

To interpret the cut as cooling, assume the remaining gas rethermalizes at fixed energy
and particle number in a classical three-dimensional harmonic trap of fixed frequencies.
In this application the single-particle energies are measured above the trap minimum.
Equipartition gives `U/N = 3kBT`. For a dilute gas the peak phase-space density is
`D = N(ℏω̄/(kBT))³`, where `ω̄` is the geometric mean of the angular trap frequencies.
In terms of the retained atom fraction `r` and the retained energy fraction `q`, the gain
in phase-space density is `r⁴/q³`.

## ii. Key results

- `meanEnergy_after_cut_lt` proves strict cooling in mean energy for weighted finite samples.
- `temperature_after_cut_lt` gives the temperature drop under harmonic-trap rethermalization.
- `phaseSpaceDensity_gain_iff` characterizes when a cut increases the peak phase-space density.

## iii. Table of contents

- A. Energy-selective removal
- B. Rethermalization in a harmonic trap

## iv. References

* O. J. Luiten, M. W. Reynolds and J. T. M. Walraven,
  [Kinetic theory of the evaporative cooling of a trapped gas](https://doi.org/10.1103/PhysRevA.53.381),
  Phys. Rev. A 53, 381–389 (1996).

-/

@[expose] public noncomputable section

namespace ColdAtoms.Evaporation

open Constants
open scoped NNReal

variable {ι : Type*}

/-!

## A. Energy-selective removal

-/

/-- The number of atoms represented by a finite set of occupied energy bins. -/
def population (s : Finset ι) (w : ι → ℝ≥0) : ℝ := ∑ i ∈ s, (w i : ℝ)

/-- The total energy represented by the occupation weights `w` and single-particle energies `E`. -/
def totalEnergy (s : Finset ι) (w : ι → ℝ≥0) (E : ι → ℝ) : ℝ := ∑ i ∈ s, (w i : ℝ) * E i

/-- Energy per particle of a sample with positive total occupation. -/
def meanEnergy (s : Finset ι) (w : ι → ℝ≥0) (E : ι → ℝ) : ℝ := totalEnergy s w E / population s w

/-- Removing a disjoint group lowers the mean exactly when that group's mean exceeds
the mean of the retained group. -/
lemma meanEnergy_lt_union_iff [DecidableEq ι] {s t : Finset ι} (w : ι → ℝ≥0) (E : ι → ℝ)
    (hd : Disjoint s t) (hs : 0 < population s w) (ht : 0 < population t w) :
    meanEnergy s w E < meanEnergy (s ∪ t) w E ↔ meanEnergy s w E < meanEnergy t w E := by
  have hU : totalEnergy (s ∪ t) w E = totalEnergy s w E + totalEnergy t w E := Finset.sum_union hd
  have hN : population (s ∪ t) w = population s w + population t w := Finset.sum_union hd
  rw [meanEnergy, meanEnergy, meanEnergy, hU, hN, div_lt_div_iff₀ hs (add_pos hs ht),
    div_lt_div_iff₀ hs ht]
  constructor <;> intro h <;> linarith

/-- A strict energy cut decreases the mean whenever both the retained and ejected samples have
positive occupation. The threshold energy itself belongs to the retained set. -/
lemma meanEnergy_after_cut_lt (s : Finset ι) (w : ι → ℝ≥0) (E : ι → ℝ) (cut : ℝ)
    (hkeep : 0 < population (s.filter fun i => E i ≤ cut) w)
    (hloss : ∃ i ∈ s, cut < E i ∧ 0 < w i) :
    meanEnergy (s.filter fun i => E i ≤ cut) w E < meanEnergy s w E := by
  classical
  let lo := s.filter fun i => E i ≤ cut
  let hi := s.filter fun i => ¬E i ≤ cut
  obtain ⟨j, hj, hEj, hwj⟩ := hloss
  have hj' : j ∈ hi := Finset.mem_filter.mpr ⟨hj, hEj.not_ge⟩
  have hwj' : 0 < (w j : ℝ) := NNReal.coe_pos.mpr hwj
  have hhi : 0 < population hi w :=
    Finset.sum_pos' (fun i _ => (w i).coe_nonneg) ⟨j, hj', hwj'⟩
  have hlow : meanEnergy lo w E ≤ cut := by
    rw [meanEnergy, div_le_iff₀ hkeep, population, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => by
      rw [mul_comm cut]
      exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2 (w i).coe_nonneg
  have hhigh : cut < meanEnergy hi w E := by
    rw [meanEnergy, lt_div_iff₀ hhi, population, Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro i hi
      rw [mul_comm cut]
      exact mul_le_mul_of_nonneg_left (lt_of_not_ge (Finset.mem_filter.mp hi).2).le (w i).coe_nonneg
    · exact ⟨j, hj', by rw [mul_comm cut]; exact mul_lt_mul_of_pos_left hEj hwj'⟩
  have hd : Disjoint lo hi := Finset.disjoint_filter_filter_not s s _
  have hu : lo ∪ hi = s := Finset.filter_union_filter_not_eq _ _
  simpa only [hu] using (meanEnergy_lt_union_iff w E hd hkeep hhi).mpr (hlow.trans_lt hhigh)

/-!

## B. Rethermalization in a harmonic trap

-/

/-- Temperature from energy per particle for three classical harmonic degrees of freedom. -/
def harmonicTemperature (kB : BoltzmannConstant) (energyPerAtom : ℝ) : ℝ :=
  energyPerAtom / (3 * (kB : ℝ))

/-- Rethermalization at the retained energy and atom number yields a strictly lower temperature. -/
lemma temperature_after_cut_lt (kB : BoltzmannConstant) (s : Finset ι) (w E : ι → ℝ≥0)
    (cut : ℝ) (hkeep : 0 < population (s.filter fun i => (E i : ℝ) ≤ cut) w)
    (hloss : ∃ i ∈ s, cut < (E i : ℝ) ∧ 0 < w i) :
    harmonicTemperature kB (meanEnergy (s.filter fun i => (E i : ℝ) ≤ cut) w (fun i => E i)) <
      harmonicTemperature kB (meanEnergy s w (fun i => E i)) :=
  div_lt_div_of_pos_right (meanEnergy_after_cut_lt s w (fun i => E i) cut hkeep hloss)
    (mul_pos (by norm_num) kB.val_pos)

/-- Peak phase-space density of a rethermalized classical harmonic-trap gas, expressed using
total energy in joules, atom number, and the geometric-mean angular trap frequency. -/
def phaseSpaceDensity (ω N U : ℝ) : ℝ := N * (3 * (ℏ : ℝ) * ω * N / U) ^ 3

/-- Equipartition turns the energy expression into the thermal density `N(ℏω̄/(kBT))³`. -/
lemma phaseSpaceDensity_eq_thermal (kB : BoltzmannConstant) (ω : ℝ) {N U : ℝ}
    (hN : 0 < N) (hU : 0 < U) :
    phaseSpaceDensity ω N U =
      N * ((ℏ : ℝ) * ω / ((kB : ℝ) * harmonicTemperature kB (U / N))) ^ 3 := by
  unfold phaseSpaceDensity harmonicTemperature
  field_simp [hN.ne', hU.ne', kB.val_ne_zero]

/-- Fractions `r` of atoms and `q` of energy retained change the density by `r⁴/q³`. -/
lemma phaseSpaceDensity_scale (ω N U r q : ℝ) :
    phaseSpaceDensity ω (r * N) (q * U) = (r ^ 4 / q ^ 3) * phaseSpaceDensity ω N U := by
  simp only [phaseSpaceDensity, div_eq_mul_inv, mul_inv_rev]
  ring

/-- For a fixed trap, the density grows exactly when the energy fraction cubed is smaller
than the atom fraction to the fourth power. -/
lemma phaseSpaceDensity_gain_iff {ω N U r q : ℝ} (hω : 0 < ω) (hN : 0 < N) (hU : 0 < U)
    (hq : 0 < q) :
    phaseSpaceDensity ω N U < phaseSpaceDensity ω (r * N) (q * U) ↔ q ^ 3 < r ^ 4 := by
  have hD : 0 < phaseSpaceDensity ω N U := by
    unfold phaseSpaceDensity
    have := ℏ_pos
    positivity
  rw [phaseSpaceDensity_scale]
  calc
    _ ↔ 1 < r ^ 4 / q ^ 3 := by
      simpa only [one_mul] using (mul_lt_mul_iff_left₀ hD (b := 1) (c := r ^ 4 / q ^ 3))
    _ ↔ _ := by rw [lt_div_iff₀ (pow_pos hq 3), one_mul]

end ColdAtoms.Evaporation
