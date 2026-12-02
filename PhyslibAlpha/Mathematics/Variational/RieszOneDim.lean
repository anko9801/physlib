/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.Mathematics.Variational.RieszSetFunctional

/-!
# The Riesz rearrangement inequality for sets on the line

On the real line, `I(A, B, C) ≤ I(A*, B*, C*)` for compact sets.

## i. Overview

For three intervals `I(A, B, C)` only depends on the half-lengths and on the offset
`d = a - b - c` of the centers, and it is a symmetric decreasing function of `d`: it is the
average over an interval of a symmetric decreasing function, which is again symmetric
decreasing. For finite unions of intervals Riesz's argument applies: shrinking all centers
towards the origin by the same factor `λ ≤ 1` multiplies every offset by `λ` and so can only
increase `I`. The largest factor at which two intervals of the same set meet is a valid
choice; at that factor the two intervals merge, the total number of intervals drops, and
an induction on that number reaches the case of single intervals, which are then moved to
the origin. A compact set is approximated from outside by finite unions of intervals, and
the perturbation bound for `I` passes the inequality to the limit.

## ii. Key results

- `IsSymmDec` : symmetric decreasing functions on the line.
- `IsSymmDec.setLIntegral_Icc` : averaging over intervals preserves symmetric decrease.
- `isSymmDec_rieszInterval` : `I` of three intervals is symmetric decreasing in the offset.
- `rieszSet_unionIvl_le` : the inequality for finite unions of intervals.
- `rieszSet_le_symmSet_of_isCompact_real` : the inequality for compact sets.

## iii. Table of contents

- A. Symmetric decreasing functions
- B. Three intervals
- C. Finite unions of intervals
  - C.1. Representations
  - C.2. Shrinking towards the origin
  - C.3. The induction
- D. Compact sets

## iv. References

- F. Riesz, *Sur une inégalité intégrale*, J. London Math. Soc. 5 (1930), 162–168.
- G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press
  (1934), Sec. 10.14.
- E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS (2001), Lemma 3.6.
-/

@[expose] public noncomputable section

namespace Rearrangement

open MeasureTheory Set Metric
open scoped ENNReal

/-! ## A. Symmetric decreasing functions -/

/-- A function on the line that decreases with the distance to the origin. -/
def IsSymmDec (φ : ℝ → ℝ≥0∞) : Prop := ∀ x y : ℝ, |x| ≤ |y| → φ y ≤ φ x

lemma IsSymmDec.eq_of_abs_eq {φ : ℝ → ℝ≥0∞} (h : IsSymmDec φ) {x y : ℝ} (hxy : |x| = |y|) :
    φ x = φ y :=
  le_antisymm (h _ _ hxy.ge) (h _ _ hxy.le)

/-- Symmetric decreasing functions are measurable. -/
lemma IsSymmDec.measurable {φ : ℝ → ℝ≥0∞} (h : IsSymmDec φ) : Measurable φ := by
  have hg : Antitone fun t : ℝ => φ (max t 0) := fun s t hst => h _ _ (by
    rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (le_max_right _ _)]
    exact max_le_max hst le_rfl)
  have : φ = (fun t => φ (max t 0)) ∘ fun x => |x| := funext fun x =>
    h.eq_of_abs_eq (by simp)
  rw [this]
  exact hg.measurable.comp continuous_abs.measurable

/-- The indicator of a centered interval is symmetric decreasing. -/
lemma isSymmDec_indicator_Icc (γ : ℝ) : IsSymmDec ((Icc (-γ) γ).indicator 1) := by
  intro x y hxy
  by_cases hy : y ∈ Icc (-γ) γ
  · have hx : x ∈ Icc (-γ) γ := abs_le.1 (hxy.trans (abs_le.2 hy))
    simp [hx, hy]
  · simp [hy]

/-- Reflection `x ↦ c - x` in a set integral. -/
lemma setLIntegral_const_sub_preimage {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) {S : Set ℝ}
    (hS : MeasurableSet S) (c : ℝ) :
    ∫⁻ x in (fun x => c - x) ⁻¹' S, φ (c - x) = ∫⁻ x in S, φ x :=
  (Measure.measurePreserving_sub_left volume c).setLIntegral_comp_preimage hS hφ

/-- Averages over intervals of a symmetric decreasing function are even in the center. -/
lemma IsSymmDec.setLIntegral_Icc_neg {φ : ℝ → ℝ≥0∞} (h : IsSymmDec φ) (α d : ℝ) :
    ∫⁻ x in Icc (-d - α) (-d + α), φ x = ∫⁻ x in Icc (d - α) (d + α), φ x := by
  rw [← setLIntegral_const_sub_preimage h.measurable measurableSet_Icc 0, preimage_const_sub_Icc]
  have hI : Icc (0 - (-d + α)) (0 - (-d - α)) = Icc (d - α) (d + α) := by congr 1 <;> ring
  rw [hI]
  exact (setLIntegral_congr_fun measurableSet_Icc fun x _ => h.eq_of_abs_eq (by simp)).symm
/-- Comparison of interval averages for nonnegative centers `d' ≤ d`. -/
lemma IsSymmDec.setLIntegral_Icc_anti {φ : ℝ → ℝ≥0∞} (h : IsSymmDec φ) (α : ℝ) {d d' : ℝ}
    (hd' : 0 ≤ d') (hdd : d' ≤ d) :
    ∫⁻ x in Icc (d - α) (d + α), φ x ≤ ∫⁻ x in Icc (d' - α) (d' + α), φ x := by
  set I := Icc (d - α) (d + α)
  set I' := Icc (d' - α) (d' + α)
  have hrI : (fun x => (d + d') - x) ⁻¹' I = I' := by
    rw [preimage_const_sub_Icc]; congr 1 <;> ring
  have hrI' : (fun x => (d + d') - x) ⁻¹' I' = I := by
    rw [preimage_const_sub_Icc]; congr 1 <;> ring
  rw [← lintegral_inter_add_sdiff (B := I') φ I measurableSet_Icc,
    ← lintegral_inter_add_sdiff (B := I) φ I' measurableSet_Icc, inter_comm]
  refine add_le_add le_rfl ?_
  rw [← setLIntegral_const_sub_preimage h.measurable (measurableSet_Icc.diff measurableSet_Icc)
    (d + d'), preimage_sdiff, hrI, hrI']
  refine setLIntegral_mono h.measurable fun x ⟨hxI, hxI'⟩ => h _ _ ?_
  have hx : x < d - α := by
    by_contra hcon
    exact hxI' ⟨not_lt.1 hcon, by linarith [hxI.2]⟩
  exact (abs_le.2 ⟨by linarith [hxI.1, hxI.2], by linarith [hxI.1, hxI.2]⟩).trans (le_abs_self _)
/-- Averaging over intervals of a fixed length preserves symmetric decrease. -/
lemma IsSymmDec.setLIntegral_Icc {φ : ℝ → ℝ≥0∞} (h : IsSymmDec φ) (α : ℝ) :
    IsSymmDec fun d => ∫⁻ x in Icc (d - α) (d + α), φ x := by
  have habs : ∀ d : ℝ, ∫⁻ x in Icc (d - α) (d + α), φ x =
      ∫⁻ x in Icc (|d| - α) (|d| + α), φ x := by
    intro d
    rcases abs_cases d with ⟨hd, -⟩ | ⟨hd, -⟩
    · rw [hd]
    · rw [hd]; exact (h.setLIntegral_Icc_neg α d).symm
  intro a b hab
  show ∫⁻ x in Icc (b - α) (b + α), φ x ≤ ∫⁻ x in Icc (a - α) (a + α), φ x
  rw [habs a, habs b]
  exact h.setLIntegral_Icc_anti α (abs_nonneg a) hab

/-! ## B. Three intervals -/

/-- `I` of three centered closed intervals with the first one moved to `d`. -/
def rieszInterval (α β γ d : ℝ) : ℝ≥0∞ :=
  rieszSet volume (Icc (d - α) (d + α)) (Icc (-β) β) (Icc (-γ) γ)

/-- `I` of three intervals is a symmetric decreasing function of the offset. -/
lemma isSymmDec_rieszInterval (α β γ : ℝ) : IsSymmDec (rieszInterval α β γ) := by
  have hin : ∀ x, volume ({y | x - y ∈ Icc (-β) β} ∩ Icc (-γ) γ) =
      ∫⁻ y in Icc (x - β) (x + β), (Icc (-γ) γ).indicator 1 y := by
    intro x
    rw [lintegral_indicator_one measurableSet_Icc, Measure.restrict_apply measurableSet_Icc,
      inter_comm]
    congr 2
    ext y; simp only [mem_ofPred_eq, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
  have : rieszInterval α β γ = fun d => ∫⁻ x in Icc (d - α) (d + α),
      ∫⁻ y in Icc (x - β) (x + β), (Icc (-γ) γ).indicator 1 y := by
    funext d; simp_rw [rieszInterval, rieszSet, hin]
  rw [this]
  exact ((isSymmDec_indicator_Icc γ).setLIntegral_Icc β).setLIntegral_Icc α

/-- The half-open interval with center `p.1` and half-length `p.2`. -/
def ivl (p : ℝ × ℝ) : Set ℝ := Ico (p.1 - p.2) (p.1 + p.2)

lemma measurableSet_ivl (p : ℝ × ℝ) : MeasurableSet (ivl p) := measurableSet_Ico

/-- `I` of three intervals only depends on the offset of their centers. -/
lemma rieszSet_ivl (p q r : ℝ × ℝ) :
    rieszSet volume (ivl p) (ivl q) (ivl r) = rieszInterval p.2 q.2 r.2 (p.1 - q.1 - r.1) := by
  unfold ivl
  have := rieszSet_translate (μ := volume) measurableSet_Icc measurableSet_Icc measurableSet_Icc
    (A := Icc (p.1 - q.1 - r.1 - p.2) (p.1 - q.1 - r.1 + p.2)) (B := Icc (-q.2) q.2)
    (C := Icc (-r.2) r.2) q.1 r.1
  simp only [preimage_sub_const_Icc] at this
  rw [rieszSet_congr_ae Ico_ae_eq_Icc Ico_ae_eq_Icc Ico_ae_eq_Icc, rieszInterval, ← this]
  congr 1 <;> congr 1 <;> ring
/-! ## C. Finite unions of intervals -/

/-! ### C.1. Representations -/

/-- The union of a finite family of intervals. -/
def unionIvl (s : Finset (ℝ × ℝ)) : Set ℝ := ⋃ p ∈ s, ivl p

lemma measurableSet_unionIvl (s : Finset (ℝ × ℝ)) : MeasurableSet (unionIvl s) :=
  Finset.measurableSet_biUnion s fun p _ => measurableSet_ivl p

lemma ivl_eq_empty {p : ℝ × ℝ} (hp : p.2 ≤ 0) : ivl p = ∅ :=
  Ico_eq_empty (not_lt.2 (by linarith))

/-- Intervals whose half-lengths add up to at most the distance of their centers are
disjoint. -/
lemma disjoint_ivl {p q : ℝ × ℝ} (h : p.2 + q.2 ≤ |p.1 - q.1|) : Disjoint (ivl p) (ivl q) := by
  refine Set.disjoint_left.2 fun x hp hq => ?_
  simp only [ivl, mem_Ico] at hp hq
  have : |p.1 - q.1| < p.2 + q.2 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  linarith

/-- The measure of a disjoint finite union of intervals. -/
lemma volume_unionIvl {s : Finset (ℝ × ℝ)} (hd : (s : Set (ℝ × ℝ)).PairwiseDisjoint ivl) :
    volume (unionIvl s) = ∑ p ∈ s, ENNReal.ofReal (2 * p.2) := by
  rw [unionIvl, measure_biUnion_finset hd fun p _ => measurableSet_ivl p]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ivl, Real.volume_Ico]
  congr 1
  ring

/-- A family of intervals with positive lengths and pairwise separated closures. -/
def Separated (s : Finset (ℝ × ℝ)) : Prop :=
  (∀ p ∈ s, 0 < p.2) ∧ ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.2 + q.2 < |p.1 - q.1|

lemma Separated.pairwiseDisjoint {s : Finset (ℝ × ℝ)} (h : Separated s) :
    (s : Set (ℝ × ℝ)).PairwiseDisjoint ivl :=
  fun p hp q hq hpq => disjoint_ivl (h.2 p hp q hq hpq).le

/-- Removing an empty interval does not change the union. -/
lemma unionIvl_erase {s : Finset (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p.2 ≤ 0) :
    unionIvl (s.erase p) = unionIvl s := by
  ext x
  simp only [unionIvl, mem_iUnion, Finset.mem_erase, exists_prop]
  constructor
  · rintro ⟨q, ⟨-, hq⟩, hx⟩
    exact ⟨q, hq, hx⟩
  · rintro ⟨q, hq, hx⟩
    refine ⟨q, ⟨fun hqp => ?_, hq⟩, hx⟩
    rw [hqp, ivl_eq_empty hp] at hx
    exact hx

/-- Two intervals of a family whose closures meet can be merged into one. -/
lemma exists_merge {s : Finset (ℝ × ℝ)} {p q : ℝ × ℝ} (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q)
    (h : |p.1 - q.1| ≤ p.2 + q.2) :
    ∃ s' : Finset (ℝ × ℝ), s'.card < s.card ∧ unionIvl s' = unionIvl s := by
  set lo := min (p.1 - p.2) (q.1 - q.2)
  set hi := max (p.1 + p.2) (q.1 + q.2)
  set m : ℝ × ℝ := ((lo + hi) / 2, (hi - lo) / 2)
  have hm : ivl m = ivl p ∪ ivl q := by
    obtain ⟨h1, h2⟩ := abs_le.1 h
    have hpq' : ivl p ∪ ivl q = Ico lo hi :=
      Ico_union_Ico' (by linarith) (by linarith)
    rw [hpq']
    show Ico ((lo + hi) / 2 - (hi - lo) / 2) ((lo + hi) / 2 + (hi - lo) / 2) = Ico lo hi
    congr 1 <;> ring
  refine ⟨insert m ((s.erase p).erase q), ?_, ?_⟩
  · have h1 := Finset.card_insert_le m ((s.erase p).erase q)
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpq.symm, hq⟩),
      Finset.card_erase_of_mem hp] at h1
    have : 1 < s.card := Finset.one_lt_card.2 ⟨p, hp, q, hq, hpq⟩
    omega
  · ext x
    simp only [unionIvl, Finset.mem_insert, Finset.mem_erase, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨r, hr | ⟨-, -, hr⟩, hx⟩
      · rw [hr, hm] at hx
        rcases hx with hx | hx
        exacts [⟨p, hp, hx⟩, ⟨q, hq, hx⟩]
      · exact ⟨r, hr, hx⟩
    · rintro ⟨r, hr, hx⟩
      by_cases hrp : r = p
      · exact ⟨m, Or.inl rfl, hm ▸ Or.inl (hrp ▸ hx)⟩
      by_cases hrq : r = q
      · exact ⟨m, Or.inl rfl, hm ▸ Or.inr (hrq ▸ hx)⟩
      exact ⟨r, Or.inr ⟨hrq, hrp, hr⟩, hx⟩

/-- A family either has a representation with fewer intervals or is separated. -/
lemma exists_smaller_or_separated (s : Finset (ℝ × ℝ)) :
    (∃ s' : Finset (ℝ × ℝ), s'.card < s.card ∧ unionIvl s' = unionIvl s) ∨ Separated s := by
  by_cases h1 : ∃ p ∈ s, p.2 ≤ 0
  · obtain ⟨p, hp, hp0⟩ := h1
    exact Or.inl ⟨s.erase p, Finset.card_erase_lt_of_mem hp, unionIvl_erase hp0⟩
  by_cases h2 : ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ |p.1 - q.1| ≤ p.2 + q.2
  · obtain ⟨p, hp, q, hq, hpq, h⟩ := h2
    exact Or.inl (exists_merge hp hq hpq h)
  push Not at h1 h2
  exact Or.inr ⟨h1, h2⟩

/-! ### C.2. Shrinking towards the origin -/

/-- Multiplying all centers by `l`. -/
def shrink (l : ℝ) (s : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ) := s.image fun p => (l * p.1, p.2)

lemma shrink_injOn {l : ℝ} (hl : l ≠ 0) (s : Set (ℝ × ℝ)) :
    Set.InjOn (fun p : ℝ × ℝ => (l * p.1, p.2)) s := by
  intro p _ q _ h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (mul_left_cancel₀ hl h.1) h.2

/-- `I` of three disjoint unions of intervals as a triple sum. -/
lemma rieszSet_unionIvl_eq {sa sb sc : Finset (ℝ × ℝ)}
    (ha : (sa : Set (ℝ × ℝ)).PairwiseDisjoint ivl) (hb : (sb : Set (ℝ × ℝ)).PairwiseDisjoint ivl)
    (hc : (sc : Set (ℝ × ℝ)).PairwiseDisjoint ivl) :
    rieszSet volume (unionIvl sa) (unionIvl sb) (unionIvl sc) =
      ∑ p ∈ sa, ∑ q ∈ sb, ∑ r ∈ sc, rieszInterval p.2 q.2 r.2 (p.1 - q.1 - r.1) := by
  rw [unionIvl, rieszSet_biUnion_left ha fun p _ => measurableSet_ivl p]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [unionIvl, rieszSet_biUnion_mid hb (fun q _ => measurableSet_ivl q) _
    (measurableSet_unionIvl sc)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [unionIvl, rieszSet_biUnion_right hc (fun r _ => measurableSet_ivl r) _ (measurableSet_ivl q)]
  exact Finset.sum_congr rfl fun r _ => rieszSet_ivl p q r

/-- Shrinking all centers by a factor `0 < l ≤ 1` does not decrease `I`, as long as the
intervals of each family stay disjoint. -/
lemma rieszSet_unionIvl_le_shrink {sa sb sc : Finset (ℝ × ℝ)} {l : ℝ} (hl0 : 0 < l)
    (hl1 : l ≤ 1) (ha : (sa : Set (ℝ × ℝ)).PairwiseDisjoint ivl)
    (hb : (sb : Set (ℝ × ℝ)).PairwiseDisjoint ivl) (hc : (sc : Set (ℝ × ℝ)).PairwiseDisjoint ivl)
    (ha' : (shrink l sa : Set (ℝ × ℝ)).PairwiseDisjoint ivl)
    (hb' : (shrink l sb : Set (ℝ × ℝ)).PairwiseDisjoint ivl)
    (hc' : (shrink l sc : Set (ℝ × ℝ)).PairwiseDisjoint ivl) :
    rieszSet volume (unionIvl sa) (unionIvl sb) (unionIvl sc) ≤
      rieszSet volume (unionIvl (shrink l sa)) (unionIvl (shrink l sb))
        (unionIvl (shrink l sc)) := by
  rw [rieszSet_unionIvl_eq ha hb hc, rieszSet_unionIvl_eq ha' hb' hc', shrink, shrink, shrink,
    Finset.sum_image (shrink_injOn hl0.ne' _)]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.sum_image (shrink_injOn hl0.ne' _)]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [Finset.sum_image (shrink_injOn hl0.ne' _)]
  refine Finset.sum_le_sum fun r _ => isSymmDec_rieszInterval _ _ _ _ _ ?_
  rw [show l * p.1 - l * q.1 - l * r.1 = l * (p.1 - q.1 - r.1) by ring, abs_mul, abs_of_pos hl0]
  exact mul_le_of_le_one_left (abs_nonneg _) hl1

/-- Shrinking a disjoint family into a disjoint family preserves the total length. -/
lemma volume_unionIvl_shrink {s : Finset (ℝ × ℝ)} {l : ℝ} (hl : l ≠ 0)
    (h : (s : Set (ℝ × ℝ)).PairwiseDisjoint ivl)
    (h' : (shrink l s : Set (ℝ × ℝ)).PairwiseDisjoint ivl) :
    volume (unionIvl (shrink l s)) = volume (unionIvl s) := by
  rw [volume_unionIvl h', volume_unionIvl h, shrink, Finset.sum_image (shrink_injOn hl _)]

/-- Shrinking by a factor that keeps every pair apart gives a disjoint family. -/
lemma pairwiseDisjoint_shrink {s : Finset (ℝ × ℝ)} {l : ℝ} (hl : 0 < l)
    (h : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.2 + q.2 ≤ l * |p.1 - q.1|) :
    (shrink l s : Set (ℝ × ℝ)).PairwiseDisjoint ivl := by
  intro p' hp' q' hq' hpq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp')
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq')
  refine disjoint_ivl ?_
  have hne : p ≠ q := fun e => hpq (e ▸ rfl)
  rw [← mul_sub, abs_mul, abs_of_pos hl]
  exact h p hp q hq hne

/-- Shrinking by the factor at which two intervals of the family meet allows a merge. -/
lemma exists_merge_shrink {s : Finset (ℝ × ℝ)} {p q : ℝ × ℝ} (h : (p, q) ∈ s.offDiag)
    (hpos : 0 < p.2 + q.2) (hd : 0 < |p.1 - q.1|) :
    ∃ s' : Finset (ℝ × ℝ), s'.card < s.card ∧
      unionIvl s' = unionIvl (shrink ((p.2 + q.2) / |p.1 - q.1|) s) := by
  obtain ⟨hp, hq, hpq⟩ := Finset.mem_offDiag.1 h
  set l := (p.2 + q.2) / |p.1 - q.1|
  have hl : 0 < l := div_pos hpos hd
  have hmem : ∀ r ∈ s, (l * r.1, r.2) ∈ shrink l s := fun r hr =>
    Finset.mem_image_of_mem (fun p : ℝ × ℝ => (l * p.1, p.2)) hr
  have hne : (l * p.1, p.2) ≠ (l * q.1, q.2) := fun e =>
    hpq (shrink_injOn hl.ne' univ trivial trivial e)
  obtain ⟨s', h1, h2⟩ := exists_merge (hmem p hp) (hmem q hq) hne (by
    rw [← mul_sub, abs_mul, abs_of_pos hl, div_mul_cancel₀ _ hd.ne'])
  exact ⟨s', h1.trans_le Finset.card_image_le, h2⟩

/-! ### C.3. The induction -/

/-- The Riesz rearrangement inequality for three given sets on the line. -/
def RieszClaim (A B C : Set ℝ) : Prop :=
  rieszSet volume A B C ≤ rieszSet volume (symmSet volume A) (symmSet volume B) (symmSet volume C)

/-- The rearrangement of an interval is the centered open interval of the same length. -/
lemma symmSet_ivl {p : ℝ × ℝ} (hp : 0 < p.2) : symmSet volume (ivl p) = Ioo (-p.2) p.2 := by
  ext x
  simp only [symmSet, mem_ofPred_eq, Real.volume_ball, ivl, Real.volume_Ico, Real.norm_eq_abs,
    mem_Ioo]
  rw [show p.1 + p.2 - (p.1 - p.2) = 2 * p.2 by ring,
    ENNReal.ofReal_lt_ofReal_iff (by positivity), ← abs_lt]
  constructor <;> intro h <;> linarith

/-- The inequality for three single intervals. -/
lemma rieszClaim_ivl {p q r : ℝ × ℝ} (hp : 0 < p.2) (hq : 0 < q.2) (hr : 0 < r.2) :
    RieszClaim (ivl p) (ivl q) (ivl r) := by
  rw [RieszClaim, rieszSet_ivl, symmSet_ivl hp, symmSet_ivl hq, symmSet_ivl hr,
    rieszSet_congr_ae Ioo_ae_eq_Icc Ioo_ae_eq_Icc Ioo_ae_eq_Icc]
  refine (isSymmDec_rieszInterval _ _ _ 0 _ (by simp)).trans (le_of_eq ?_)
  simp [rieszInterval]

/-- The inequality holds trivially when one of the sets is empty. -/
lemma rieszClaim_of_eq_empty {A B C : Set ℝ} (h : A = ∅ ∨ B = ∅ ∨ C = ∅) :
    RieszClaim A B C := by
  refine le_trans ?_ zero_le
  rcases h with rfl | rfl | rfl
  · exact (rieszSet_le_mul_right _ _ _).trans (by simp)
  · exact (rieszSet_le_mul_left _ MeasurableSet.empty _).trans (by simp)
  · exact (rieszSet_le_mul_right _ _ _).trans (by simp)

/-- The inequality for families of at most one interval. -/
lemma rieszClaim_of_card_le_one {sa sb sc : Finset (ℝ × ℝ)} (ha : Separated sa)
    (hb : Separated sb) (hc : Separated sc) (ha1 : sa.card ≤ 1) (hb1 : sb.card ≤ 1)
    (hc1 : sc.card ≤ 1) : RieszClaim (unionIvl sa) (unionIvl sb) (unionIvl sc) := by
  obtain ⟨p, hp⟩ := Finset.card_le_one_iff_subset_singleton.1 ha1
  obtain ⟨q, hq⟩ := Finset.card_le_one_iff_subset_singleton.1 hb1
  obtain ⟨r, hr⟩ := Finset.card_le_one_iff_subset_singleton.1 hc1
  rcases Finset.subset_singleton_iff.1 hp with rfl | rfl
  · exact rieszClaim_of_eq_empty (Or.inl (by simp [unionIvl]))
  rcases Finset.subset_singleton_iff.1 hq with rfl | rfl
  · exact rieszClaim_of_eq_empty (Or.inr (Or.inl (by simp [unionIvl])))
  rcases Finset.subset_singleton_iff.1 hr with rfl | rfl
  · exact rieszClaim_of_eq_empty (Or.inr (Or.inr (by simp [unionIvl])))
  simp only [unionIvl, Finset.mem_singleton, iUnion_iUnion_eq_left]
  exact rieszClaim_ivl (ha.1 p (by simp)) (hb.1 q (by simp)) (hc.1 r (by simp))

/-- If the families stay disjoint after shrinking, the inequality for the shrunken families
implies it for the original ones. -/
lemma rieszClaim_of_shrink {sa sb sc : Finset (ℝ × ℝ)} {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    (ha : (sa : Set (ℝ × ℝ)).PairwiseDisjoint ivl) (hb : (sb : Set (ℝ × ℝ)).PairwiseDisjoint ivl)
    (hc : (sc : Set (ℝ × ℝ)).PairwiseDisjoint ivl)
    (ha' : (shrink l sa : Set (ℝ × ℝ)).PairwiseDisjoint ivl)
    (hb' : (shrink l sb : Set (ℝ × ℝ)).PairwiseDisjoint ivl)
    (hc' : (shrink l sc : Set (ℝ × ℝ)).PairwiseDisjoint ivl)
    (h : RieszClaim (unionIvl (shrink l sa)) (unionIvl (shrink l sb)) (unionIvl (shrink l sc))) :
    RieszClaim (unionIvl sa) (unionIvl sb) (unionIvl sc) := by
  refine (rieszSet_unionIvl_le_shrink hl0 hl1 ha hb hc ha' hb' hc').trans (h.trans_eq ?_)
  rw [symmSet_congr (volume_unionIvl_shrink hl0.ne' ha ha'),
    symmSet_congr (volume_unionIvl_shrink hl0.ne' hb hb'),
    symmSet_congr (volume_unionIvl_shrink hl0.ne' hc hc')]

/-- In a separated configuration, shrinking to the first contact allows a merge, so the
inequality follows from the inequality for fewer intervals. -/
lemma rieszClaim_of_separated {sa sb sc : Finset (ℝ × ℝ)}
    (ih : ∀ ta tb tc : Finset (ℝ × ℝ), ta.card + tb.card + tc.card < sa.card + sb.card + sc.card →
      RieszClaim (unionIvl ta) (unionIvl tb) (unionIvl tc))
    (ha : Separated sa) (hb : Separated sb) (hc : Separated sc) :
    RieszClaim (unionIvl sa) (unionIvl sb) (unionIvl sc) := by
  by_cases h1 : sa.card ≤ 1 ∧ sb.card ≤ 1 ∧ sc.card ≤ 1
  · exact rieszClaim_of_card_le_one ha hb hc h1.1 h1.2.1 h1.2.2
  set D := sa.offDiag ∪ sb.offDiag ∪ sc.offDiag
  have hsa : sa.offDiag ⊆ D := Finset.subset_union_left.trans Finset.subset_union_left
  have hsb : sb.offDiag ⊆ D := Finset.subset_union_right.trans Finset.subset_union_left
  have hsc : sc.offDiag ⊆ D := Finset.subset_union_right
  have hD : D.Nonempty := by
    have : 1 < sa.card ∨ 1 < sb.card ∨ 1 < sc.card := by omega
    rcases this with h | h | h <;> obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 h
    exacts [⟨(p, q), hsa (Finset.mem_offDiag.2 ⟨hp, hq, hpq⟩)⟩,
      ⟨(p, q), hsb (Finset.mem_offDiag.2 ⟨hp, hq, hpq⟩)⟩,
      ⟨(p, q), hsc (Finset.mem_offDiag.2 ⟨hp, hq, hpq⟩)⟩]
  have hsep : ∀ pq ∈ D, 0 < pq.1.2 + pq.2.2 ∧ pq.1.2 + pq.2.2 < |pq.1.1 - pq.2.1| := by
    intro pq h
    simp only [D, Finset.mem_union, Finset.mem_offDiag] at h
    rcases h with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩
    · exact ⟨add_pos (ha.1 _ h1) (ha.1 _ h2), ha.2 _ h1 _ h2 h3⟩
    · exact ⟨add_pos (hb.1 _ h1) (hb.1 _ h2), hb.2 _ h1 _ h2 h3⟩
    · exact ⟨add_pos (hc.1 _ h1) (hc.1 _ h2), hc.2 _ h1 _ h2 h3⟩
  obtain ⟨⟨p, q⟩, hpq, hmax⟩ := D.exists_max_image
    (fun pq => (pq.1.2 + pq.2.2) / |pq.1.1 - pq.2.1|) hD
  obtain ⟨hpos, hlt⟩ := hsep _ hpq
  have hd : 0 < |p.1 - q.1| := hpos.trans hlt
  set l := (p.2 + q.2) / |p.1 - q.1|
  have hl0 : 0 < l := div_pos hpos hd
  have hle : ∀ s : Finset (ℝ × ℝ), s.offDiag ⊆ D →
      ∀ p' ∈ s, ∀ q' ∈ s, p' ≠ q' → p'.2 + q'.2 ≤ l * |p'.1 - q'.1| := by
    intro s hs p' hp' q' hq' hne
    have hm := (Finset.mem_offDiag (x := (p', q'))).2 ⟨hp', hq', hne⟩
    exact (div_le_iff₀ ((hsep _ (hs hm)).1.trans (hsep _ (hs hm)).2)).1 (hmax _ (hs hm))
  refine rieszClaim_of_shrink hl0 ((div_le_one hd).2 hlt.le) ha.pairwiseDisjoint
    hb.pairwiseDisjoint hc.pairwiseDisjoint (pairwiseDisjoint_shrink hl0 (hle sa hsa))
    (pairwiseDisjoint_shrink hl0 (hle sb hsb)) (pairwiseDisjoint_shrink hl0 (hle sc hsc)) ?_
  have hca := Finset.card_image_le (s := sa) (f := fun p : ℝ × ℝ => (l * p.1, p.2))
  have hcb := Finset.card_image_le (s := sb) (f := fun p : ℝ × ℝ => (l * p.1, p.2))
  have hcc := Finset.card_image_le (s := sc) (f := fun p : ℝ × ℝ => (l * p.1, p.2))
  simp only [D, Finset.mem_union] at hpq
  rcases hpq with (h | h) | h
  · obtain ⟨s', h1, h2⟩ := exists_merge_shrink h hpos hd
    rw [← h2]
    exact ih _ _ _ (by unfold shrink; omega)
  · obtain ⟨s', h1, h2⟩ := exists_merge_shrink h hpos hd
    rw [← h2]
    exact ih _ _ _ (by unfold shrink; omega)
  · obtain ⟨s', h1, h2⟩ := exists_merge_shrink h hpos hd
    rw [← h2]
    exact ih _ _ _ (by unfold shrink; omega)

/-- The Riesz rearrangement inequality for finite unions of intervals. -/
lemma rieszSet_unionIvl_le (sa sb sc : Finset (ℝ × ℝ)) :
    RieszClaim (unionIvl sa) (unionIvl sb) (unionIvl sc) := by
  suffices h : ∀ N : ℕ, ∀ sa sb sc : Finset (ℝ × ℝ), sa.card + sb.card + sc.card = N →
      RieszClaim (unionIvl sa) (unionIvl sb) (unionIvl sc) from h _ sa sb sc rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro sa sb sc hN
  have ih' : ∀ ta tb tc : Finset (ℝ × ℝ),
      ta.card + tb.card + tc.card < sa.card + sb.card + sc.card →
      RieszClaim (unionIvl ta) (unionIvl tb) (unionIvl tc) :=
    fun ta tb tc h => ih _ (hN ▸ h) ta tb tc rfl
  rcases exists_smaller_or_separated sa with ⟨s', hs', hU⟩ | ha
  · rw [← hU]; exact ih' s' sb sc (by omega)
  rcases exists_smaller_or_separated sb with ⟨s', hs', hU⟩ | hb
  · rw [← hU]; exact ih' sa s' sc (by omega)
  rcases exists_smaller_or_separated sc with ⟨s', hs', hU⟩ | hc
  · rw [← hU]; exact ih' sa sb s' (by omega)
  exact rieszClaim_of_separated ih' ha hb hc

/-! ## D. Compact sets -/

/-- A compact set on the line is covered by a finite union of intervals of almost the same
length. -/
lemma exists_unionIvl_approx {K : Set ℝ} (hK : IsCompact K) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ s : Finset (ℝ × ℝ), K ⊆ unionIvl s ∧ volume (unionIvl s) < volume K + ε := by
  obtain ⟨V, hKV, hV, hVlt⟩ :=
    hK.exists_isOpen_lt_of_lt _ (ENNReal.lt_add_right (hK.measure_lt_top (μ := volume)).ne hε)
  have hr : ∀ x ∈ K, ∃ r > 0, ball x r ⊆ V := fun x hx => Metric.isOpen_iff.1 hV x (hKV hx)
  choose r hr0 hrV using hr
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => ivl (x, r x hx / 2)) fun x hx =>
    (Ico_mem_nhds (by linarith [hr0 x hx]) (by linarith [hr0 x hx]) :
      Ico (x - r x hx / 2) (x + r x hx / 2) ∈ nhds x)
  refine ⟨t.image fun x => (x.1, r x.1 x.2 / 2), fun y hy => ?_, ?_⟩
  · obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht hy)
    exact mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ hxt, hyx⟩
  · refine lt_of_le_of_lt (measure_mono fun y hy => ?_) hVlt
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hp
    refine hrV x.1 x.2 ?_
    rw [Real.ball_eq_Ioo]
    simp only [ivl, mem_Ico] at hyp
    exact ⟨by linarith [hr0 x.1 x.2], by linarith [hr0 x.1 x.2]⟩

/-- Rearranging a set and a slightly larger one differs by little. -/
lemma volume_symmSet_sdiff_le {X Y : Set ℝ} (hXY : X ⊆ Y) (hX : volume X ≠ ⊤) {δ : ℝ≥0∞}
    (hY : volume Y < volume X + δ) :
    volume (symmSet volume Y \ symmSet volume X) ≤ δ := by
  rw [measure_sdiff (symmSet_mono (measure_mono hXY)) (measurableSet_symmSet X).nullMeasurableSet
    (by rwa [measure_symmSet]), measure_symmSet, measure_symmSet]
  exact tsub_le_iff_left.2 hY.le

/-- The Riesz rearrangement inequality for compact sets on the line. -/
lemma rieszSet_le_symmSet_of_isCompact_real {A B C : Set ℝ} (hA : IsCompact A)
    (hB : IsCompact B) (hC : IsCompact C) : RieszClaim A B C := by
  have hAt := (hA.measure_lt_top (μ := volume)).ne
  have hBt := (hB.measure_lt_top (μ := volume)).ne
  have hCt := (hC.measure_lt_top (μ := volume)).ne
  refine le_of_forall_le_add_mul (M := volume C + 2 * (volume A + 1)) (by finiteness)
    fun δ hδ hδ1 => ?_
  obtain ⟨sa, hAa, ha⟩ := exists_unionIvl_approx hA hδ.ne'
  obtain ⟨sb, hBb, hb⟩ := exists_unionIvl_approx hB hδ.ne'
  obtain ⟨sc, hCc, hc⟩ := exists_unionIvl_approx hC hδ.ne'
  have hA' : volume (symmSet volume (unionIvl sa)) ≤ volume A + 1 := by
    rw [measure_symmSet]; exact ha.le.trans (add_le_add le_rfl hδ1)
  refine ((rieszSet_mono hAa hBb hCc).trans (rieszSet_unionIvl_le sa sb sc)).trans
    ((rieszSet_le_add_of_subset (C := symmSet volume C) (symmSet_mono (measure_mono hAa))
      (measurableSet_symmSet (ν := volume) B)
      (measurableSet_symmSet (ν := volume) (unionIvl sb))).trans ?_)
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  calc volume (symmSet volume (unionIvl sa) \ symmSet volume A) * volume (symmSet volume C) +
        volume (symmSet volume (unionIvl sa)) *
          (volume (symmSet volume (unionIvl sb) \ symmSet volume B) +
            volume (symmSet volume (unionIvl sc) \ symmSet volume C))
      ≤ δ * volume C + (volume A + 1) * (δ + δ) := by
        rw [measure_symmSet C]
        gcongr
        exacts [volume_symmSet_sdiff_le hAa hAt ha, volume_symmSet_sdiff_le hBb hBt hb,
          volume_symmSet_sdiff_le hCc hCt hc]
    _ = δ * (volume C + 2 * (volume A + 1)) := by ring

end Rearrangement