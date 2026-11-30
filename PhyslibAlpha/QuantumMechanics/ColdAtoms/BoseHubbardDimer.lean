/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.BoseHubbard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-!
# Two atoms in a Bose-Hubbard double well

The exact fixed-number spectrum gives the splitting of the two states with double occupation.

## i. Overview

Consider two bosonic atoms on a symmetric two-site lattice with one hopping bond and
interaction energy `U` for double occupation. In the Fock basis `|2,0⟩, |1,1⟩, |0,2⟩`
the hopping matrix elements are `-√2 t`. The chemical potential shifts all energies by
the same constant in this sector and is omitted. The antisymmetric combination of the
two doubly occupied states has energy `U`. For repulsive interactions and weak hopping,
the symmetric pair branch lies above it by an energy asymptotic to `4 t²/U`.

## ii. Key results

- `mem_spectrum_iff` lists all three eigenenergies of the finite two-particle Hamiltonian.
- `ground_isLeast` identifies the least spectral energy.
- `tendsto_pairSplitting_div_sq` derives the second-order pair splitting from the exact spectrum.
- `two_particle_plateau` excludes every competing particle-number sector in a finite interval.

## iii. Table of contents

- A. The fixed-number Hamiltonian
- B. Second-order pair tunnelling
- C. Stability against changing the number of particles

## iv. References

- S. Fölling et al., *Direct observation of second-order atom tunnelling*, Nature 448,
  1029–1032 (2007). https://arxiv.org/abs/0707.3985
-/

@[expose] public noncomputable section

namespace ColdAtoms.BoseHubbard.Dimer

open Real Filter Set Topology

/-! ## A. The fixed-number Hamiltonian -/

/-- Two-particle Bose-Hubbard Hamiltonian in the ordered basis of left occupations `2, 1, 0`. -/
def hamiltonian (U t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![U, -(sqrt 2 * t), 0; -(sqrt 2 * t), 0, -(sqrt 2 * t); 0, -(sqrt 2 * t), U]

/-- Lower even-parity level of the number-conserving double well. -/
def lowerEnergy (U t : ℝ) : ℝ := (U - sqrt (U ^ 2 + 16 * t ^ 2)) / 2

/-- Upper even-parity level, approaching the repulsive pair energy as hopping tends to zero. -/
def upperEnergy (U t : ℝ) : ℝ := (U + sqrt (U ^ 2 + 16 * t ^ 2)) / 2

/-- The characteristic determinant factors into one odd-parity and two even-parity roots. -/
lemma det_sub_hamiltonian (U t E : ℝ) :
    (E • (1 : Matrix (Fin 3) (Fin 3) ℝ) - hamiltonian U t).det =
      (E - U) * (E ^ 2 - U * E - 4 * t ^ 2) := by
  have hs := sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp [Matrix.det_fin_three, hamiltonian]
  linear_combination (-2 * t ^ 2 * (E - U)) * hs

/-- The real spectrum of the exact finite-hopping Hamiltonian is exhausted by these energies. -/
lemma mem_spectrum_iff (U t E : ℝ) :
    E ∈ spectrum ℝ (hamiltonian U t) ↔ E = U ∨ E = lowerEnergy U t ∨ E = upperEnergy U t := by
  have hs := sq_sqrt (by positivity : 0 ≤ U ^ 2 + 16 * t ^ 2)
  have hfactor : E ^ 2 - U * E - 4 * t ^ 2 = (E - lowerEnergy U t) * (E - upperEnergy U t) := by
    unfold lowerEnergy upperEnergy
    linear_combination hs / 4
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, det_sub_hamiltonian, hfactor, mul_eq_zero, sub_eq_zero]

/-- The lowest eigenenergy is the lower even-parity root for every real interaction and hopping. -/
lemma ground_isLeast (U t : ℝ) : IsLeast (spectrum ℝ (hamiltonian U t)) (lowerEnergy U t) := by
  refine ⟨(mem_spectrum_iff U t _).mpr (Or.inr (Or.inl rfl)), ?_⟩
  intro E hE
  rcases (mem_spectrum_iff U t E).mp hE with he | he | he <;> rw [he]
  · have h := sqrt_le_sqrt (show U ^ 2 ≤ U ^ 2 + 16 * t ^ 2 by nlinarith [sq_nonneg t])
    rw [sqrt_sq_eq_abs] at h
    unfold lowerEnergy
    linarith [neg_le_abs U]
  · unfold lowerEnergy upperEnergy
    linarith [sqrt_nonneg (U ^ 2 + 16 * t ^ 2)]

/-! ## B. Second-order pair tunnelling -/

/-- The exact splitting of the odd and upper even pair levels in a repulsive double well. -/
lemma pairSplitting_eq {U : ℝ} (hU : 0 < U) (t : ℝ) :
    upperEnergy U t - U = 8 * t ^ 2 / (sqrt (U ^ 2 + 16 * t ^ 2) + U) := by
  have hs := sq_sqrt (by positivity : 0 ≤ U ^ 2 + 16 * t ^ 2)
  unfold upperEnergy
  field_simp
  linear_combination hs

/-- The pair splitting divided by hopping squared tends to `4/U` at fixed repulsion. -/
lemma tendsto_pairSplitting_div_sq {U : ℝ} (hU : 0 < U) :
    Tendsto (fun t => (upperEnergy U t - U) / t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (4 / U)) := by
  let f (t : ℝ) := 8 / (sqrt (U ^ 2 + 16 * t ^ 2) + U)
  have hf : Continuous f := by
    unfold f
    exact continuous_const.div (by fun_prop) fun _ =>
      (add_pos_of_nonneg_of_pos (sqrt_nonneg _) hU).ne'
  have hzero : f 0 = 4 / U := by
    simp only [f, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, sqrt_sq hU.le]
    field_simp
    ring
  rw [← hzero]
  refine (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [pairSplitting_eq hU]
  have ht' : 0 < t := ht
  unfold f
  field_simp

/-! ## C. Stability against changing the number of particles -/

/-- Squared norm of real amplitudes in the fixed-`N` Fock basis indexed by left occupation. -/
def sectorNormSq (N : ℕ) (c : ℕ → ℝ) : ℝ := ∑ k ∈ Finset.range (N + 1), c k ^ 2

/-- Real part of the nearest-neighbor Fock overlap for real amplitudes. Each transfer carries
the Bose factor `√((k+1)(N-k))`. -/
def hoppingOverlap (N : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, sqrt ((k : ℝ) + 1) * sqrt ((N : ℝ) - k) * c (k + 1) * c k

/-- Grand-canonical quadratic form for the real-amplitude part of a fixed-number wavefunction. -/
def sectorForm (U μ t : ℝ) (N : ℕ) (c : ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.range (N + 1), c k ^ 2 * (energy U μ k + energy U μ (N - k))) -
    t * (2 * hoppingOverlap N c)

/-- In the two-atom sector the general quadratic form recovers the matrix Hamiltonian,
including the grand-canonical chemical shift. Reflection exchanges the two outer Fock states. -/
lemma sectorForm_two (U μ t : ℝ) (c : ℕ → ℝ) :
    sectorForm U μ t 2 c = dotProduct (fun i : Fin 3 => c i)
      ((hamiltonian U t).mulVec (fun i : Fin 3 => c i)) - 2 * μ * sectorNormSq 2 c := by
  norm_num [sectorForm, sectorNormSq, hoppingOverlap, energy, hamiltonian, Matrix.mulVec,
    dotProduct, Finset.sum_range_succ, Fin.sum_univ_three]
  ring

/-- The `|1,1⟩` trial vector is normalized and has grand energy `-2μ` for every hopping. -/
lemma balanced_trial (U μ t : ℝ) :
    sectorNormSq 2 (fun k => if k = 1 then 1 else 0) = 1 ∧
    sectorForm U μ t 2 (fun k => if k = 1 then 1 else 0) = -2 * μ := by
  constructor <;> norm_num [sectorNormSq, sectorForm, hoppingOverlap, energy, Finset.sum_range_succ]
  ring

/-- Hopping lowers a fixed-`N` normalized energy by at most `N t`. -/
lemma twice_hoppingOverlap_le (N : ℕ) (c : ℕ → ℝ) :
    2 * hoppingOverlap N c ≤ N * sectorNormSq N c := by
  have hshift : ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * c (k + 1) ^ 2 =
      ∑ k ∈ Finset.range (N + 1), (k : ℝ) * c k ^ 2 := by
    rw [Finset.sum_range_succ']
    simp
  have hrest : ∑ k ∈ Finset.range N, ((N : ℝ) - k) * c k ^ 2 =
      ∑ k ∈ Finset.range (N + 1), ((N : ℝ) - k) * c k ^ 2 := by
    rw [Finset.sum_range_succ]
    simp
  unfold hoppingOverlap sectorNormSq
  calc
    _ ≤ ∑ k ∈ Finset.range N, (((k : ℝ) + 1) * c (k + 1) ^ 2 + ((N : ℝ) - k) * c k ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hk).le
      have ha := sq_sqrt (by positivity : 0 ≤ (k : ℝ) + 1)
      have hb := sq_sqrt (sub_nonneg.mpr hk')
      nlinarith only [sq_nonneg (sqrt ((k : ℝ) + 1) * c (k + 1) - sqrt ((N : ℝ) - k) * c k),
        congrArg (fun a : ℝ => a * c (k + 1) ^ 2) ha, congrArg (fun a : ℝ => a * c k ^ 2) hb]
    _ = _ := by
      rw [Finset.sum_add_distrib, hshift, hrest, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

private lemma atomic_interaction_bound {U : ℝ} (hU : 0 ≤ U) (μ : ℝ) (k : ℕ) :
    U * ((k : ℝ) - 1) - μ * k ≤ energy U μ k := by
  unfold energy
  rcases k with _ | k
  · simp [hU]
  · rcases k with _ | k
    · simp
    · push_cast
      nlinarith [mul_nonneg hU (mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
        (by positivity : 0 ≤ (k : ℝ) + 1))]

private lemma sectorForm_lowerBound {U μ t B : ℝ} {N : ℕ} (ht : 0 ≤ t)
    (hB : ∀ k ≤ N, B ≤ energy U μ k + energy U μ (N - k)) (c : ℕ → ℝ) :
    (B - t * N) * sectorNormSq N c ≤ sectorForm U μ t N c := by
  have hdiag : B * sectorNormSq N c ≤
      ∑ k ∈ Finset.range (N + 1), c k ^ 2 * (energy U μ k + energy U μ (N - k)) := by
    rw [sectorNormSq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    simpa [mul_comm] using mul_le_mul_of_nonneg_right
      (hB k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (sq_nonneg (c k))
  unfold sectorForm
  linarith only [hdiag, mul_le_mul_of_nonneg_left (twice_hoppingOverlap_le N c) ht]

/-- On `t < μ < U - 3t` every normalized state with total atom number different from two
has grand energy strictly above the energy `-2μ` of the state with one atom in each well.
Complex amplitudes enter through their real and imaginary parts. This gives a sufficient
finite-volume Mott plateau inside the variable-particle-number double well. -/
lemma two_particle_plateau {U μ t : ℝ} (ht : 0 ≤ t) (hμ : t < μ) (hP : μ < U - 3 * t)
    {N : ℕ} (hN : N ≠ 2) (c : ℕ → ℂ)
    (hc : sectorNormSq N (fun k => (c k).re) + sectorNormSq N (fun k => (c k).im) = 1) :
    -2 * μ < sectorForm U μ t N (fun k => (c k).re) + sectorForm U μ t N (fun k => (c k).im) := by
  have combined {B : ℝ} (hB : ∀ k ≤ N, B ≤ energy U μ k + energy U μ (N - k)) :
      B - t * N ≤ sectorForm U μ t N (fun k => (c k).re) +
        sectorForm U μ t N (fun k => (c k).im) := by
    have h := add_le_add (sectorForm_lowerBound ht hB (fun k => (c k).re))
      (sectorForm_lowerBound ht hB (fun k => (c k).im))
    rwa [← mul_add, hc, mul_one] at h
  by_cases hsmall : N ≤ 1
  · interval_cases N
    · refine lt_of_lt_of_le ?_ (combined (B := 0) ?_)
      · push_cast
        linarith
      · intro k hk
        interval_cases k
        simp [energy]
    · refine lt_of_lt_of_le ?_ (combined (B := -μ) ?_)
      · push_cast
        linarith
      · intro k hk
        interval_cases k <;> simp [energy]
  · have hN3 : 3 ≤ N := by omega
    have hNR : 3 ≤ (N : ℝ) := by exact_mod_cast hN3
    have hU : 0 ≤ U := by linarith
    have hdiag (k : ℕ) (hk : k ≤ N) :
        U * ((N : ℝ) - 2) - μ * N ≤ energy U μ k + energy U μ (N - k) := by
      have h := add_le_add (atomic_interaction_bound hU μ k) (atomic_interaction_bound hU μ (N - k))
      rw [Nat.cast_sub hk] at h
      linarith only [h]
    apply lt_of_lt_of_le _ (combined hdiag)
    have hp : 0 < (U - μ - 3 * t) * ((N : ℝ) - 2) := mul_pos (by linarith) (by linarith)
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hNR)]

/-- The sufficient plateau interval has positive width exactly when `4t < U`. -/
lemma exists_plateau_chemicalPotential_iff (U t : ℝ) :
    (∃ μ : ℝ, t < μ ∧ μ < U - 3 * t) ↔ 4 * t < U := by
  constructor
  · rintro ⟨μ, h₁, h₂⟩
    linarith
  · intro h
    exact ⟨(U - 2 * t) / 2, by linarith, by linarith⟩

end ColdAtoms.BoseHubbard.Dimer
