/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
/-!
# The atomic limit of the Bose–Hubbard model

The grand-canonical ground occupations at zero hopping form integer filling plateaux.

## i. Overview

In an occupation-number basis, a uniform Bose–Hubbard lattice at zero hopping has
diagonal energy equal to the sum of its on-site energies. A change of occupation
from `n` to `n+1` costs `U n - μ`. We use this difference to characterize global
on-site minima over all natural occupations, including the vacuum and degeneracy
at a plateau boundary. Each positive-filling plateau has width `U` for `U > 0`.
At `U = μ = 0` all occupations minimize the energy. The sitewise bound gives a ground
configuration on any finite lattice with uniform parameters.

## ii. Key results

- `ground_succ_iff` characterizes the closed interval for each nonzero ground occupation.
- `ground_zero_iff` gives the vacuum plateau.
- `boundary_ground` proves the coexistence of adjacent fillings at their common endpoint.
- `uniform_ground` lifts a ground occupation to the full finite lattice.

## iii. Table of contents

- A. Grand-canonical on-site energy
- B. Ground occupations and finite lattices

## iv. References

- D. Jaksch et al., *Cold Bosonic Atoms in Optical Lattices*,
  https://arxiv.org/abs/cond-mat/9805329.
- W. Zwerger, *Mott-Hubbard transition of cold atoms in optical lattices*,
  section 2, https://arxiv.org/abs/cond-mat/0211314.
-/

@[expose] public section

namespace ColdAtoms.BoseHubbard

/-!
## A. Grand-canonical on-site energy
-/

/-- On-site interaction energy minus the chemical work at occupation `n`. -/
noncomputable def energy (U μ : ℝ) (n : ℕ) : ℝ := U * n * ((n : ℝ) - 1) / 2 - μ * n

/-- An occupation minimizes the one-site grand-canonical Hamiltonian. -/
def IsGround (U μ : ℝ) (n : ℕ) : Prop := ∀ m, energy U μ n ≤ energy U μ m

/-- Particle addition energy. -/
lemma addition_energy (U μ : ℝ) (n : ℕ) : energy U μ (n + 1) - energy U μ n = U * n - μ := by
  simp only [energy, Nat.cast_add, Nat.cast_one]
  ring

private lemma energy_diff (U μ : ℝ) (n m : ℕ) :
    energy U μ m - energy U μ n =
      ((m : ℝ) - n) * (U * ((m : ℝ) + n - 1) / 2 - μ) := by
  unfold energy
  ring

/-!
## B. Ground occupations and finite lattices
-/

/-- A site with `n+1` bosons minimizes the energy precisely between its hole and particle
thresholds. Both endpoints are included. -/
lemma ground_succ_iff {U : ℝ} (hU : 0 ≤ U) (μ : ℝ) (n : ℕ) :
    IsGround U μ (n + 1) ↔ U * n ≤ μ ∧ μ ≤ U * (n + 1) := by
  constructor
  · intro hg
    have h₁ := hg n
    have h₂ := hg ((n + 1) + 1)
    have hp := addition_energy U μ (n + 1)
    push_cast at hp
    constructor <;> linarith [addition_energy U μ n]
  · rintro ⟨hlo, hhi⟩ m
    apply sub_nonneg.mp
    rw [energy_diff]
    push_cast
    rcases le_or_gt m n with h | h
    · have hh : (m : ℝ) ≤ n := by exact_mod_cast h
      apply mul_nonneg_of_nonpos_of_nonpos <;> nlinarith [mul_nonneg hU (sub_nonneg.mpr hh)]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h'
      · simp
      · have hh : (n : ℝ) + 1 + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h'
        apply mul_nonneg <;> nlinarith [mul_nonneg hU (sub_nonneg.mpr hh)]

/-- A repulsive site is empty in a grand-canonical ground state exactly for `μ ≤ 0`. -/
lemma ground_zero_iff {U : ℝ} (hU : 0 ≤ U) (μ : ℝ) : IsGround U μ 0 ↔ μ ≤ 0 := by
  constructor
  · intro hg
    have h := hg 1
    simpa [energy] using h
  · intro hμ m
    cases m with
    | zero => exact le_rfl
    | succ m =>
      simp only [energy, Nat.cast_zero, Nat.cast_succ, mul_zero, zero_mul, zero_div, sub_self]
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg (mul_nonneg hU (by linarith : 0 ≤ (m : ℝ) + 1)) hm,
        mul_nonpos_of_nonpos_of_nonneg hμ (by linarith : 0 ≤ (m : ℝ) + 1)]

/-- At a plateau endpoint adjacent fillings are both ground occupations. -/
lemma boundary_ground {U : ℝ} (hU : 0 ≤ U) (n : ℕ) :
    IsGround U (U * n) n ∧ IsGround U (U * n) (n + 1) := by
  constructor
  · cases n with
    | zero => simpa using (ground_zero_iff hU 0).2 le_rfl
    | succ n =>
      apply (ground_succ_iff hU _ n).2
      push_cast
      constructor <;> linarith
  · apply (ground_succ_iff hU _ n).2
    constructor <;> linarith

/-- Grand-canonical energy of a finite lattice in the zero-hopping number basis. -/
noncomputable def latticeEnergy {ι : Type*} [Fintype ι] (U μ : ℝ) (s : ι → ℕ) : ℝ :=
  ∑ i, energy U μ (s i)

/-- Uniform ground filling minimizes the total energy against every number configuration. -/
lemma uniform_ground {ι : Type*} [Fintype ι] {U μ : ℝ} {n : ℕ} (hg : IsGround U μ n)
    (s : ι → ℕ) : latticeEnergy U μ (fun _ : ι => n) ≤ latticeEnergy U μ s :=
  Finset.sum_le_sum fun i _ => hg (s i)

end ColdAtoms.BoseHubbard
