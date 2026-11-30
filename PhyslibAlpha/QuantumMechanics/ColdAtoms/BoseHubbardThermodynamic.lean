/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Vacuum boundary of the repulsive Bose-Hubbard chain

The grand-canonical vacuum loses stability exactly at chemical potential `μ = -2t`.

## i. Overview

A periodic chain has `L = ℓ + 1` sites. In first quantization a state of `N` bosons is a
permutation-symmetric complex function of their lattice positions. Each particle hops to
both neighbors, and each unordered pair on one site contributes interaction energy `U`.
We use the periodic translation convention also on rings of length one or two.

Completing a square on each hopping bond bounds the energy in every particle-number sector.
A symmetric uniform wave function attains the one-particle kinetic minimum. In its
`N`-particle extension the probability of coincidence for every pair is exactly `1/L`.
Choosing `N = ⌊ρ L⌋` gives trial energies per site converging to
`Uρ²/2 - (μ + 2t)ρ` with a strictly negative limit above the vacuum boundary.
These results concern the transition out of the empty lattice.

## ii. Key results

- `grandForm_lower_bound` is uniform in both the volume and the particle number.
- `vacuum_ground_iff` identifies the exact finite-volume vacuum threshold.
- `uniform_energyDensity` computes the many-boson trial energy per lattice site.
- `negative_thermodynamic_density` constructs an extensive lowering along all ring lengths.
- `eventually_groundDensity_le_neg` gives a uniform negative bound on the ground energy per site.
- `positive_filling_near_ground` bounds the density of every near-minimizing sector away from zero.

## iii. Table of contents

- A. Particle-number sectors on a ring
- B. A variational bound and the vacuum boundary
- C. Trial energy at nonzero density
- D. Ground-state energy per site

## iv. References

- J. K. Freericks and H. Monien, *Phase diagram of the Bose-Hubbard model*,
  Europhys. Lett. 26, 545 (1994). https://arxiv.org/abs/cond-mat/9307011
- R. Fernández, J. Fröhlich and D. Ueltschi, *Mott transition in lattice boson models*,
  Commun. Math. Phys. 266, 777–795 (2006). https://arxiv.org/abs/math-ph/0509060
-/

@[expose] public noncomputable section

namespace ColdAtoms.BoseHubbard.PeriodicChain

open Filter Set
open scoped Topology ComplexConjugate

/-! ## A. Particle-number sectors on a ring -/

/-- Particle positions on the ring. Bosonic states are symmetric functions on this space. -/
abbrev Config (ℓ N : ℕ) := Fin N → Fin (ℓ + 1)

/-- Invariance of a many-body amplitude under every relabelling of its particles. -/
def IsBosonic {ℓ N : ℕ} (ψ : Config ℓ N → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (x : Config ℓ N), ψ (x ∘ σ) = ψ x

/-- Move just particle `i` one site forward, periodically. -/
def shift (ℓ N : ℕ) (i : Fin N) : Equiv.Perm (Config ℓ N) :=
  Equiv.piCongrRight fun j => if j = i then Equiv.addRight 1 else Equiv.refl _

/-- Squared counting-measure norm of a sector wave function. -/
def normSq {ℓ N : ℕ} (ψ : Config ℓ N → ℂ) : ℝ := ∑ x, Complex.normSq (ψ x)

/-- Number of coincident ordered, distinct particle pairs in the position configuration. -/
def pairCount {ℓ N : ℕ} (x : Config ℓ N) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, if x i = x j then 1 else 0

/-- Interaction form in units of `U/2`, accounting for every on-site boson pair. -/
def contact {ℓ N : ℕ} (ψ : Config ℓ N → ℂ) : ℝ := ∑ x, pairCount x * Complex.normSq (ψ x)

/-- Sum of the forward and backward hopping matrix elements for every particle. -/
def hopping {ℓ N : ℕ} (ψ : Config ℓ N → ℂ) : ℝ :=
  ∑ i, ∑ x, 2 * (ψ (shift ℓ N i x) * conj (ψ x)).re

/-- Grand-canonical Bose-Hubbard quadratic form in an arbitrary fixed-number sector. -/
def grandForm {ℓ N : ℕ} (U μ t : ℝ) (ψ : Config ℓ N → ℂ) : ℝ :=
  U / 2 * contact ψ - t * hopping ψ - μ * N * normSq ψ

/-- Expectation of the grand Hamiltonian per lattice site for a nonzero wave function. -/
def energyDensity {ℓ N : ℕ} (U μ t : ℝ) (ψ : Config ℓ N → ℂ) : ℝ :=
  grandForm U μ t ψ / (normSq ψ * ((ℓ : ℝ) + 1))

/-- The constant wave function represents all particles in the zero-momentum orbital. -/
def uniform (ℓ N : ℕ) : Config ℓ N → ℂ := fun _ => 1

lemma uniform_bosonic (ℓ N : ℕ) : IsBosonic (uniform ℓ N) := fun _ _ => rfl

lemma normSq_uniform (ℓ N : ℕ) : normSq (uniform ℓ N) = Fintype.card (Config ℓ N) := by
  simp [normSq, uniform]

lemma normSq_uniform_pos (ℓ N : ℕ) : 0 < normSq (uniform ℓ N) := by
  rw [normSq_uniform]
  exact_mod_cast Fintype.card_pos

/-! ## B. A variational bound and the vacuum boundary -/

/-- The deficit in the hopping bound equals a sum of squared lattice differences. -/
lemma hopping_deficit {ℓ N : ℕ} (ψ : Config ℓ N → ℂ) :
    2 * N * normSq ψ - hopping ψ =
      ∑ i, ∑ x, Complex.normSq (ψ (shift ℓ N i x) - ψ x) := by
  have he (i : Fin N) : ∑ x, Complex.normSq (ψ (shift ℓ N i x)) = normSq ψ :=
    Equiv.sum_comp (shift ℓ N i) (fun x => Complex.normSq (ψ x))
  simp_rw [Complex.normSq_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, he]
  simp [normSq, hopping]
  ring

lemma contact_nonneg {ℓ N : ℕ} (ψ : Config ℓ N → ℂ) : 0 ≤ contact ψ := by
  unfold contact pairCount
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    split <;> norm_num) (Complex.normSq_nonneg _)

/-- With repulsive interactions the grand energy is bounded below by the bottom of
the one-particle band times the particle number. -/
lemma grandForm_lower_bound {ℓ N : ℕ} {U t : ℝ} (hU : 0 ≤ U) (ht : 0 ≤ t) (μ : ℝ)
    (ψ : Config ℓ N → ℂ) : -(μ + 2 * t) * N * normSq ψ ≤ grandForm U μ t ψ := by
  have h : 0 ≤ 2 * N * normSq ψ - hopping ψ := by
    rw [hopping_deficit]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  unfold grandForm
  nlinarith only [mul_nonneg (div_nonneg hU (by norm_num : (0 : ℝ) ≤ 2)) (contact_nonneg ψ),
    mul_nonneg ht h]

lemma hopping_uniform (ℓ N : ℕ) : hopping (uniform ℓ N) = 2 * N * normSq (uniform ℓ N) := by
  have h := hopping_deficit (uniform ℓ N)
  apply Eq.symm
  exact sub_eq_zero.mp (by simpa [uniform] using h)

/-- The vacuum sector has zero energy in every volume. -/
@[simp] lemma grandForm_vacuum (ℓ : ℕ) (U μ t : ℝ) :
    grandForm U μ t (uniform ℓ 0) = 0 := by simp [grandForm, contact, pairCount, hopping]

/-- The vacuum is a ground state against every bosonic sector precisely at and below
the one-particle band edge. -/
lemma vacuum_ground_iff (ℓ : ℕ) {U t : ℝ} (hU : 0 ≤ U) (ht : 0 ≤ t) (μ : ℝ) :
    (∀ (N : ℕ) (ψ : Config ℓ N → ℂ), IsBosonic ψ → 0 ≤ grandForm U μ t ψ) ↔ μ ≤ -2 * t := by
  constructor
  · intro h
    have h1 := h 1 (uniform ℓ 1) (uniform_bosonic ℓ 1)
    have hcontact : contact (uniform ℓ 1) = 0 := by
      simp [contact, pairCount, Finset.univ_unique]
    rw [grandForm, hopping_uniform, hcontact] at h1
    have hp := normSq_uniform_pos ℓ 1
    push_cast at h1
    by_contra! hμ
    nlinarith only [h1, mul_pos (show 0 < μ + 2 * t by linarith) hp]
  · intro hμ N ψ _
    have hn : 0 ≤ normSq ψ := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    exact (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg N)) hn).trans
      (grandForm_lower_bound hU ht μ ψ)

/-! ## C. Trial energy at nonzero density -/

private def collisionEquiv {ℓ N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    Config ℓ N ≃ {x : Config ℓ N // x i = x j} × Fin (ℓ + 1) where
  toFun x := (⟨Function.update x j (x i), by simp [hij]⟩, x j)
  invFun p := Function.update p.1.val j p.2
  left_inv x := by ext k; by_cases h : k = j <;> simp [h]
  right_inv p := by
    rcases p with ⟨⟨x, hx⟩, a⟩
    apply Prod.ext
    · apply Subtype.ext
      ext k
      by_cases h : k = j <;> simp [h, hij, hx]
    · simp

/-- Two distinct particles in the constant many-body orbital coincide with probability `1/L`. -/
private lemma collision_count {ℓ N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    (∑ x : Config ℓ N, if x i = x j then (1 : ℝ) else 0) * ((ℓ : ℝ) + 1) =
      Fintype.card (Config ℓ N) := by
  have h := Fintype.card_congr (collisionEquiv (ℓ := ℓ) i j hij)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype] at h
  rw [Finset.sum_boole]
  exact_mod_cast h.symm

private lemma contact_uniform_mul (ℓ N : ℕ) :
    contact (uniform ℓ N) * ((ℓ : ℝ) + 1) = N * (N - 1 : ℝ) * normSq (uniform ℓ N) := by
  simp only [contact, uniform, Complex.normSq_one, mul_one, pairCount]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]
  calc
    _ = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (Fintype.card (Config ℓ N) : ℝ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Finset.sum_mul, collision_count i j (Finset.ne_of_mem_erase hj).symm]
    _ = _ := by
      cases N with
      | zero => simp [normSq, uniform]
      | succ N => simp [nsmul_eq_mul, normSq, uniform]; ring

/-- Exact energy per site of the all-zero-momentum sector trial state. -/
lemma uniform_energyDensity (ℓ N : ℕ) (U μ t : ℝ) :
    energyDensity U μ t (uniform ℓ N) =
      U / 2 * (N / ((ℓ : ℝ) + 1)) * ((N - 1 : ℝ) / ((ℓ : ℝ) + 1)) -
        (μ + 2 * t) * (N / ((ℓ : ℝ) + 1)) := by
  have hL : (ℓ : ℝ) + 1 ≠ 0 := by positivity
  have hn := (normSq_uniform_pos ℓ N).ne'
  have hc := contact_uniform_mul ℓ N
  rw [energyDensity, grandForm, hopping_uniform]
  field_simp [hL, hn]
  linear_combination U * hc

private lemma tendsto_filling {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Tendsto (fun ℓ : ℕ => (⌊ρ * ((ℓ : ℝ) + 1)⌋₊ : ℝ) / ((ℓ : ℝ) + 1)) atTop (𝓝 ρ) := by
  have hi : Tendsto (fun ℓ : ℕ => (1 : ℝ) / (ℓ + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun ℓ : ℕ => ρ - 1 / ((ℓ : ℝ) + 1)) (h := fun _ => ρ)
  · simpa using (tendsto_const_nhds (x := ρ)).sub hi
  · exact tendsto_const_nhds
  · intro ℓ
    have hL : 0 < (ℓ : ℝ) + 1 := by positivity
    have h := Nat.lt_floor_add_one (ρ * ((ℓ : ℝ) + 1))
    apply (le_div_iff₀ hL).mpr
    field_simp
    linarith
  · intro ℓ
    exact (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (mul_nonneg hρ (by positivity)))

/-- At any fixed nonnegative trial filling the variational energy density converges along
all ring lengths, including the integer rounding of the particle number. -/
lemma tendsto_uniform_energyDensity {ρ : ℝ} (hρ : 0 ≤ ρ) (U μ t : ℝ) :
    Tendsto (fun ℓ : ℕ => energyDensity U μ t (uniform ℓ ⌊ρ * ((ℓ : ℝ) + 1)⌋₊))
      atTop (𝓝 (U / 2 * ρ ^ 2 - (μ + 2 * t) * ρ)) := by
  have h := tendsto_filling hρ
  have hi : Tendsto (fun ℓ : ℕ => (1 : ℝ) / (ℓ + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [uniform_energyDensity, sub_div, sub_zero, sq, mul_assoc] using
    (((tendsto_const_nhds (x := U / 2)).mul h).mul (h.sub hi)).sub
      ((tendsto_const_nhds (x := μ + 2 * t)).mul h)

/-- Above the vacuum threshold, one positive density provides symmetric many-body trial
states with a strictly negative limiting energy per site. -/
lemma negative_thermodynamic_density {U μ t : ℝ} (hU : 0 ≤ U) (hμ : -2 * t < μ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ e : ℝ, e < 0 ∧
      Tendsto (fun ℓ : ℕ => energyDensity U μ t (uniform ℓ ⌊ρ * ((ℓ : ℝ) + 1)⌋₊)) atTop (𝓝 e) := by
  let ρ := (μ + 2 * t) / (U + 1)
  have hρ : 0 < ρ := div_pos (by linarith) (by linarith)
  refine ⟨ρ, hρ, _, ?_, tendsto_uniform_energyDensity hρ.le U μ t⟩
  have he : (U + 1) * ρ = μ + 2 * t := by unfold ρ; field_simp
  nlinarith only [sq_pos_of_pos hρ, mul_nonneg hU (sq_nonneg ρ), congrArg (fun x => x * ρ) he]

/-! ## D. Ground-state energy per site -/

/-- Number of particles occupying a site in a configuration. -/
def occupation {ℓ N : ℕ} (x : Config ℓ N) (a : Fin (ℓ + 1)) : ℝ :=
  ∑ i, if x i = a then 1 else 0

lemma sum_occupation {ℓ N : ℕ} (x : Config ℓ N) : ∑ a, occupation x a = N := by
  unfold occupation
  rw [Finset.sum_comm]
  simp

/-- The on-site pair interaction has the Fock-space form `∑ nₐ (nₐ - 1)`. -/
lemma sum_occupation_sq {ℓ N : ℕ} (x : Config ℓ N) :
    ∑ a, occupation x a ^ 2 = pairCount x + N := by
  have hi (i : Fin N) : occupation x (x i) =
      (∑ j ∈ Finset.univ.erase i, if x i = x j then (1 : ℝ) else 0) + 1 := by
    have h := Finset.sum_erase_add (s := Finset.univ) (fun j => if x j = x i then (1 : ℝ) else 0)
      (Finset.mem_univ i)
    simpa only [occupation, eq_comm, ite_true] using h.symm
  calc
    _ = ∑ a, ∑ i, if x i = a then occupation x a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [sq]
      nth_rw 1 [occupation]
      simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    _ = ∑ i, occupation x (x i) := by rw [Finset.sum_comm]; simp
    _ = _ := by simp_rw [hi, Finset.sum_add_distrib, pairCount]; simp

private lemma occupation_square_bound {ℓ N : ℕ} (x : Config ℓ N) (r : ℝ) :
    0 ≤ pairCount x + N - 2 * r * N + ((ℓ : ℝ) + 1) * r ^ 2 := by
  have h : 0 ≤ ∑ a, (occupation x a - r) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp_rw [sub_sq, show ∀ a, 2 * occupation x a * r = (2 * r) * occupation x a by
    intro a; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h
  rw [← Finset.mul_sum, sum_occupation, sum_occupation_sq] at h
  simpa [nsmul_eq_mul] using h

/-- Stability of matter for positive repulsion: the grand energy per site has a lower
bound independent of the volume, the number of atoms and the wave function. -/
lemma grandForm_stability {ℓ N : ℕ} {U t : ℝ} (hU : 0 < U) (ht : 0 ≤ t) (μ : ℝ)
    (ψ : Config ℓ N → ℂ) :
    -(U / 2) * ((μ + 2 * t) / U + 1 / 2) ^ 2 * ((ℓ : ℝ) + 1) * normSq ψ ≤
      grandForm U μ t ψ := by
  let r := (μ + 2 * t) / U + 1 / 2
  have he : U * r = μ + 2 * t + U / 2 := by unfold r; field_simp
  have hdiag (x : Config ℓ N) :
      -(U / 2) * r ^ 2 * ((ℓ : ℝ) + 1) + (μ + 2 * t) * N ≤ U / 2 * pairCount x := by
    nlinarith only [mul_nonneg hU.le (occupation_square_bound x r),
      congrArg (fun v : ℝ => v * N) he]
  have hd :
      (-(U / 2) * r ^ 2 * ((ℓ : ℝ) + 1) + (μ + 2 * t) * N) * normSq ψ ≤ U / 2 * contact ψ := by
    unfold normSq contact
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hdiag x) (Complex.normSq_nonneg _)
  have hk : 0 ≤ 2 * N * normSq ψ - hopping ψ := by
    rw [hopping_deficit]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  unfold grandForm
  change -(U / 2) * r ^ 2 * ((ℓ : ℝ) + 1) * normSq ψ ≤ _
  linarith only [hd, mul_nonneg ht hk]

/-- Possible grand-canonical energy expectations per site, over all nonzero bosonic sectors. -/
def densities (ℓ : ℕ) (U μ t : ℝ) : Set ℝ :=
  {e | ∃ (N : ℕ) (ψ : Config ℓ N → ℂ), IsBosonic ψ ∧ 0 < normSq ψ ∧ energyDensity U μ t ψ = e}

/-- Variational ground energy per site, with arbitrary particle number. -/
def groundDensity (ℓ : ℕ) (U μ t : ℝ) : ℝ := sInf (densities ℓ U μ t)

lemma zero_mem_densities (ℓ : ℕ) (U μ t : ℝ) : 0 ∈ densities ℓ U μ t :=
  ⟨0, uniform ℓ 0, uniform_bosonic ℓ 0, normSq_uniform_pos ℓ 0, by simp [energyDensity]⟩

lemma stability_lowerBound (ℓ : ℕ) {U t : ℝ} (hU : 0 < U) (ht : 0 ≤ t) (μ : ℝ) :
    -(U / 2) * ((μ + 2 * t) / U + 1 / 2) ^ 2 ∈ lowerBounds (densities ℓ U μ t) := by
  rintro _ ⟨N, ψ, _, hn, rfl⟩
  apply (le_div_iff₀ (mul_pos hn (by positivity))).mpr
  calc
    _ = -(U / 2) * ((μ + 2 * t) / U + 1 / 2) ^ 2 * ((ℓ : ℝ) + 1) * normSq ψ := by ring
    _ ≤ _ := grandForm_stability hU ht μ ψ

/-- Below and at threshold the variational ground energy per site is zero in every volume. -/
lemma groundDensity_eq_zero (ℓ : ℕ) {U μ t : ℝ} (hU : 0 ≤ U) (ht : 0 ≤ t) (hμ : μ ≤ -2 * t) :
    groundDensity ℓ U μ t = 0 := by
  have h : 0 ∈ lowerBounds (densities ℓ U μ t) := by
    rintro _ ⟨N, ψ, hψ, hn, rfl⟩
    exact div_nonneg ((vacuum_ground_iff ℓ hU ht μ).mpr hμ N ψ hψ) (by positivity)
  have hv := zero_mem_densities ℓ U μ t
  exact le_antisymm (csInf_le ⟨0, h⟩ hv) (le_csInf ⟨0, hv⟩ h)

/-- For positive repulsion, above threshold the actual variational ground energies are
uniformly separated from zero on all sufficiently large rings. -/
lemma eventually_groundDensity_le_neg {U μ t : ℝ} (hU : 0 < U) (ht : 0 ≤ t) (hμ : -2 * t < μ) :
    ∃ c : ℝ, c < 0 ∧ ∀ᶠ ℓ : ℕ in atTop, groundDensity ℓ U μ t ≤ c := by
  obtain ⟨ρ, _, e, he, hlim⟩ := negative_thermodynamic_density hU.le hμ
  refine ⟨e / 2, by linarith, ?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds (show e < e / 2 by linarith))] with ℓ h
  exact (csInf_le ⟨_, stability_lowerBound ℓ hU ht μ⟩
    ⟨_, _, uniform_bosonic _ _, normSq_uniform_pos _ _, rfl⟩).trans h.le

/-- The band edge is also the exact sign threshold for the thermodynamic upper limit
of the ground energy per lattice site. -/
lemma limsup_groundDensity_neg_iff {U t : ℝ} (hU : 0 < U) (ht : 0 ≤ t) (μ : ℝ) :
    limsup (fun ℓ : ℕ => groundDensity ℓ U μ t) atTop < 0 ↔ -2 * t < μ := by
  constructor
  · intro h
    by_contra! hμ
    simp [groundDensity_eq_zero _ hU.le ht hμ] at h
  · intro hμ
    obtain ⟨c, hc, hv⟩ := eventually_groundDensity_le_neg hU ht hμ
    apply lt_of_le_of_lt (limsup_le_of_le ?_ hv) hc
    exact isCoboundedUnder_le_of_le atTop fun ℓ =>
      le_csInf ⟨0, zero_mem_densities ℓ U μ t⟩ (stability_lowerBound ℓ hU ht μ)

/-- Above threshold even approximate ground states must contain a positive number of
particles per site. Both the density bound and the allowed energy error per site are
independent of volume. -/
lemma positive_filling_near_ground {U μ t : ℝ} (hU : 0 < U) (ht : 0 ≤ t) (hμ : -2 * t < μ) :
    ∃ ε ρ : ℝ, 0 < ε ∧ 0 < ρ ∧ ∀ᶠ ℓ : ℕ in atTop,
      ∀ (N : ℕ) (ψ : Config ℓ N → ℂ), 0 < normSq ψ →
      energyDensity U μ t ψ ≤ groundDensity ℓ U μ t + ε → ρ ≤ N / ((ℓ : ℝ) + 1) := by
  obtain ⟨c, hc, hlim⟩ := eventually_groundDensity_le_neg hU ht hμ
  have hd : 0 < μ + 2 * t := by linarith
  refine ⟨-c / 2, (-c / 2) / (μ + 2 * t), by linarith, div_pos (by linarith) hd, ?_⟩
  filter_upwards [hlim] with ℓ hground
  intro N ψ hn he
  have hL : 0 < (ℓ : ℝ) + 1 := by positivity
  have hlower : -(μ + 2 * t) * (N / ((ℓ : ℝ) + 1)) ≤ energyDensity U μ t ψ := by
    apply (le_div_iff₀ (mul_pos hn hL)).mpr
    convert grandForm_lower_bound hU.le ht μ ψ using 1
    field_simp
  apply (div_le_iff₀ hd).mpr
  linarith only [hlower, he, hground]

end ColdAtoms.BoseHubbard.PeriodicChain
