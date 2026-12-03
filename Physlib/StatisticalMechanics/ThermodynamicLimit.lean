/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Thermodynamic limit of a subadditive lattice energy

A stable, translation-invariant, subadditive energy on `ℤᵈ` has an energy density.

## i. Overview

Let `E` assign a real energy to every finite region `Λ ⊆ ℤᵈ`, for instance the ground-state
energy of a lattice gas in `Λ`. We assume three properties.

- Translation invariance: `E (Λ + a) = E Λ`.
- Subadditivity: `E (Λ₁ ∪ Λ₂) ≤ E Λ₁ + E Λ₂` for disjoint regions, with `E ∅ = 0`. For a
  ground-state energy this is the variational bound with a product trial state, when the
  coupling between the two regions has vanishing expectation in such states.
- Stability: `E Λ ≥ -C |Λ|`.

Then the energy per site of the cubes `Λ_L = {0, …, L-1}ᵈ` converges as `L → ∞`, and the
limit is the infimum of the energies per site over all cubes. This is the multidimensional
form of Fekete's lemma. A cube of side `L = q m + r` contains `qᵈ` disjoint translates of
the cube of side `m`, and the remaining `Lᵈ - qᵈ mᵈ` sites are bounded one by one.

## ii. Key results

- `ThermodynamicLimit.energy_biUnion_le` extends subadditivity to finite disjoint families.
- `ThermodynamicLimit.energy_cube_le` is the block decomposition bound for `E (Λ_L)`.
- `ThermodynamicLimit.tendsto_energyDensity` gives the existence of the energy density.

## iii. Table of contents

- A. Subadditive energies on the lattice
- B. Block decomposition of a cube
- C. The energy density

## iv. References

- D. Ruelle, *Statistical Mechanics: Rigorous Results*, Benjamin (1969), Section 2.4.
- E. H. Lieb and J. L. Lebowitz, *The constitution of matter: existence of thermodynamics
  for systems composed of electrons and nuclei*, Adv. Math. 9, 316–398 (1972),
  https://doi.org/10.1016/0001-8708(72)90023-0.
-/

@[expose] public noncomputable section

namespace ThermodynamicLimit

open Filter Topology

variable {d : ℕ}

/-!
## A. Subadditive energies on the lattice
-/

/-- A stable, translation-invariant and subadditive energy of finite regions of `ℤᵈ`. -/
structure IsSubadditiveEnergy (E : Finset (Fin d → ℤ) → ℝ) (C : ℝ) : Prop where
  /-- The empty region has no energy. -/
  empty : E ∅ = 0
  /-- Translating a region does not change its energy. -/
  translate (Λ : Finset (Fin d → ℤ)) (a : Fin d → ℤ) : E (Λ.image (· + a)) = E Λ
  /-- Joining two disjoint regions does not raise the energy above the sum. -/
  union_le (Λ₁ Λ₂ : Finset (Fin d → ℤ)) : Disjoint Λ₁ Λ₂ → E (Λ₁ ∪ Λ₂) ≤ E Λ₁ + E Λ₂
  /-- The energy is bounded below by a constant per site. -/
  stable (Λ : Finset (Fin d → ℤ)) : -C * Λ.card ≤ E Λ

variable {E : Finset (Fin d → ℤ) → ℝ} {C : ℝ}

namespace IsSubadditiveEnergy

variable (hE : IsSubadditiveEnergy E C)
include hE

/-- Subadditivity for a finite family of pairwise disjoint regions. -/
lemma energy_biUnion_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Finset (Fin d → ℤ)) (hf : (s : Set ι).PairwiseDisjoint f) :
    E (s.biUnion f) ≤ ∑ i ∈ s, E (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hE.empty]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hs : (s : Set ι).PairwiseDisjoint f :=
      hf.subset (by simp [Set.subset_insert])
    have hdisj : Disjoint (f a) (s.biUnion f) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hf (by simp) (by simp [hi]) (by rintro rfl; exact ha hi)
    linarith [hE.union_le _ _ hdisj, ih hs]

/-- A single site has the energy of the origin. -/
lemma energy_singleton (x : Fin d → ℤ) : E {x} = E {0} := by
  simpa using hE.translate {0} x

/-- Every region has at most the energy of its sites taken separately. -/
lemma energy_le_card_mul (Λ : Finset (Fin d → ℤ)) : E Λ ≤ Λ.card * E {0} := by
  have h := hE.energy_biUnion_le Λ (fun x => {x})
    (fun x _ y _ hxy => Finset.disjoint_singleton.2 hxy)
  simp only [Finset.biUnion_singleton_eq_self, hE.energy_singleton,
    Finset.sum_const, nsmul_eq_mul] at h
  exact h

end IsSubadditiveEnergy

/-!
## B. Block decomposition of a cube
-/

/-- The cube `{0, …, L-1}ᵈ` of side `L`. -/
def cube (d L : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) L

lemma mem_cube {L : ℕ} {x : Fin d → ℤ} : x ∈ cube d L ↔ ∀ i, 0 ≤ x i ∧ x i < L := by
  simp [cube]

lemma card_cube (d L : ℕ) : (cube d L).card = L ^ d := by
  simp [cube, Fintype.card_piFinset]

/-- The translate of the cube of side `m` by `m • j`. -/
def block (m : ℕ) (j : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (cube d m).image (· + (m : ℤ) • j)

lemma card_block (m : ℕ) (j : Fin d → ℤ) : (block m j).card = m ^ d := by
  rw [block, Finset.card_image_of_injective _ (add_left_injective _), card_cube]

/-- The block index of a site of a block. -/
lemma block_index {m : ℕ} {j : Fin d → ℤ} {x : Fin d → ℤ} (hx : x ∈ block m j) (i : Fin d) :
    x i / m = j i := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨h0, h1⟩ := mem_cube.1 hy i
  have hm : (0 : ℤ) < m := lt_of_le_of_lt h0 h1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show y i + (m : ℤ) * j i = y i + j i * m by ring, Int.add_mul_ediv_right _ _ hm.ne',
    Int.ediv_eq_zero_of_lt h0 h1, zero_add]

lemma pairwiseDisjoint_block (m : ℕ) (s : Set (Fin d → ℤ)) :
    s.PairwiseDisjoint (block m) := by
  intro j _ k _ hjk
  rw [Function.onFun, Finset.disjoint_left]
  intro x hj hk
  exact hjk (funext fun i => (block_index hj i).symm.trans (block_index hk i))

/-- The blocks of side `m` whose indices lie in `{0, …, q-1}ᵈ`. -/
def blocks (m q : ℕ) : Finset (Fin d → ℤ) := (cube d q).biUnion (block m)

lemma card_blocks (m q : ℕ) : (blocks (d := d) m q).card = q ^ d * m ^ d := by
  rw [blocks, Finset.card_biUnion (fun j hj k hk => pairwiseDisjoint_block m _ hj hk)]
  simp [card_block, card_cube]

lemma blocks_subset_cube {m q L : ℕ} (h : q * m ≤ L) : blocks (d := d) m q ⊆ cube d L := by
  intro x hx
  obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  refine mem_cube.2 fun i => ?_
  obtain ⟨hj0, hj1⟩ := mem_cube.1 hj i
  obtain ⟨hy0, hy1⟩ := mem_cube.1 hy i
  have hjq : j i + 1 ≤ q := hj1
  have h' : (q : ℤ) * m ≤ L := by exact_mod_cast h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · positivity
  · nlinarith

namespace IsSubadditiveEnergy

variable (hE : IsSubadditiveEnergy E C)
include hE

/-- The block decomposition bound: a cube of side `L ≥ q m` has at most the energy of
`qᵈ` cubes of side `m` and of its remaining sites taken separately. -/
lemma energy_cube_le {m q L : ℕ} (h : q * m ≤ L) :
    E (cube d L) ≤ q ^ d * E (cube d m) + ((L ^ d : ℕ) - (q ^ d * m ^ d : ℕ) : ℝ) * E {0} := by
  have hsub := blocks_subset_cube (d := d) h
  have hdisj : Disjoint (blocks (d := d) m q) (cube d L \ blocks m q) := Finset.disjoint_sdiff
  have hunion : blocks (d := d) m q ∪ (cube d L \ blocks m q) = cube d L :=
    Finset.union_sdiff_of_subset hsub
  have hB : E (blocks (d := d) m q) ≤ q ^ d * E (cube d m) := by
    refine (hE.energy_biUnion_le _ _ (pairwiseDisjoint_block m _)).trans_eq ?_
    rw [Finset.sum_congr rfl (fun j _ => by rw [block, hE.translate]), Finset.sum_const,
      card_cube, nsmul_eq_mul]
    push_cast; ring
  have hR := hE.energy_le_card_mul (cube d L \ blocks m q)
  rw [Finset.card_sdiff_of_subset hsub, card_cube, card_blocks] at hR
  have hle : q ^ d * m ^ d ≤ L ^ d := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left h d
  rw [Nat.cast_sub hle] at hR
  have := hE.union_le _ _ hdisj
  rw [hunion] at this
  push_cast at hR ⊢
  linarith

end IsSubadditiveEnergy

/-!
## C. The energy density
-/

/-- The energy per site of the cube of side `L`. -/
def energyDensity (E : Finset (Fin d → ℤ) → ℝ) (L : ℕ) : ℝ := E (cube d L) / (L : ℝ) ^ d

/-- The fraction of the cube of side `L` covered by blocks of side `m`. -/
lemma tendsto_blockFraction {m : ℕ} (hm : 0 < m) :
    Tendsto (fun L : ℕ => (((L / m * m : ℕ) : ℝ) / L) ^ d) atTop (𝓝 1) := by
  have key : Tendsto (fun L : ℕ => (((L / m * m : ℕ) : ℝ) / L)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun L : ℕ => ((L % m : ℕ) : ℝ) / L) atTop (𝓝 0) := by
      refine squeeze_zero (fun L => by positivity) (fun L => ?_)
        (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ))
      gcongr
      exact_mod_cast (Nat.mod_lt L hm).le
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    rw [sub_zero] at h1
    refine h1.congr' ?_
    · filter_upwards [eventually_gt_atTop 0] with L hL
      have hL' : (L : ℝ) ≠ 0 := by positivity
      have hmod : (L % m : ℕ) ≤ L := Nat.mod_le L m
      rw [show L / m * m = L - L % m from by have := Nat.div_add_mod' L m; omega,
        Nat.cast_sub hmod]
      field_simp
  simpa using key.pow d

namespace IsSubadditiveEnergy

variable (hE : IsSubadditiveEnergy E C)
include hE

lemma neg_le_energyDensity {L : ℕ} (hL : 0 < L) : -C ≤ energyDensity E L := by
  have h := hE.stable (cube d L)
  rw [card_cube, Nat.cast_pow] at h
  rw [energyDensity, le_div_iff₀ (by positivity)]
  linarith

/-- The block bound written for energies per site. -/
lemma energyDensity_le {m L : ℕ} (hm : 0 < m) (hL : 0 < L) :
    energyDensity E L ≤ (((L / m * m : ℕ) : ℝ) / L) ^ d * energyDensity E m
      + (1 - (((L / m * m : ℕ) : ℝ) / L) ^ d) * E {0} := by
  have h := hE.energy_cube_le (d := d) (Nat.div_mul_le_self L m)
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [energyDensity, energyDensity, div_le_iff₀ (by positivity)]
  have hle : (L / m) ^ d * m ^ d ≤ L ^ d := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (Nat.div_mul_le_self L m) d
  have hle' : ((L / m : ℕ) : ℝ) ^ d * (m : ℝ) ^ d ≤ (L : ℝ) ^ d := by exact_mod_cast hle
  push_cast at h ⊢
  rw [div_pow, mul_pow]
  field_simp
  nlinarith [h]

/-- **Existence of the thermodynamic limit.** The energy per site of the cube of side `L`
converges, as `L → ∞`, to the infimum of the energies per site of all cubes. -/
theorem tendsto_energyDensity :
    Tendsto (energyDensity E) atTop (𝓝 (⨅ m : {m : ℕ // 0 < m}, energyDensity E m)) := by
  have hbdd : BddBelow (Set.range fun m : {m : ℕ // 0 < m} => energyDensity E m) :=
    ⟨-C, by rintro _ ⟨m, rfl⟩; exact hE.neg_le_energyDensity m.2⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with L hL
    exact ha.trans_le (ciInf_le hbdd ⟨L, hL⟩)
  · obtain ⟨⟨m, hm⟩, hma⟩ := exists_lt_of_ciInf_lt ha
    have hlim : Tendsto (fun L : ℕ => (((L / m * m : ℕ) : ℝ) / L) ^ d * energyDensity E m
        + (1 - (((L / m * m : ℕ) : ℝ) / L) ^ d) * E {0}) atTop (𝓝 (energyDensity E m)) := by
      have h := tendsto_blockFraction (d := d) hm
      simpa using (h.mul_const (energyDensity E m)).add
        (((tendsto_const_nhds (x := (1 : ℝ))).sub h).mul_const (E {0}))
    filter_upwards [hlim.eventually (gt_mem_nhds hma), eventually_gt_atTop 0] with L hL hL0
    exact (hE.energyDensity_le hm hL0).trans_lt hL

/-- The energy density is bounded below by the stability constant. -/
lemma neg_le_iInf_energyDensity :
    -C ≤ ⨅ m : {m : ℕ // 0 < m}, energyDensity E m :=
  haveI : Nonempty {m : ℕ // 0 < m} := ⟨⟨1, one_pos⟩⟩
  le_ciInf fun m => hE.neg_le_energyDensity m.2

end IsSubadditiveEnergy

end ThermodynamicLimit
