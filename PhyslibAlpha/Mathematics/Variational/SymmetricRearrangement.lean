/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.Mathematics.Variational.Rearrangement
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The symmetric decreasing rearrangement

Every measurable function with a finite distribution function has a radially nonincreasing
rearrangement with the same distribution.

## i. Overview

On a finite-dimensional real normed space with an additive Haar measure `μ`, the symmetric
decreasing rearrangement of `f` is the function `f*` whose superlevel sets are the centered
balls with the same measure as the superlevel sets of `f`. It is built from the distribution
function `t ↦ μ {f > t}` as its generalized inverse composed with the ball volume:
`f* x = sup {t | μ (ball 0 ‖x‖) < μ {f > t}}`. Right-continuity of the distribution function
turns the supremum into the exact identity `s < f* x ↔ μ (ball 0 ‖x‖) < μ {f > s}` away from
the origin, and the scaling `μ (ball 0 r) = r ^ d μ (ball 0 1)` shows that
`{x | μ (ball 0 ‖x‖) < L}` is a ball of measure `L`. Hence `f*` is radially nonincreasing,
measurable and equimeasurable with `f`, and the Hardy–Littlewood inequality
`∫ f g ≤ ∫ f* g*` holds unconditionally.

## ii. Key results

- `distribution` : the distribution function `t ↦ μ {f > t}`.
- `symmRearrange` : the symmetric decreasing rearrangement.
- `lt_symmRearrange_iff` : the superlevel sets of `f*` away from the origin.
- `measure_lt_symmRearrange` : `f*` is equimeasurable with `f`.
- `isRadialNonincreasing_symmRearrange`, `measurable_symmRearrange`.
- `lintegral_mul_le_symmRearrange` : the Hardy–Littlewood inequality.

## iii. Table of contents

- A. The distribution function
- B. Balls of prescribed measure
- C. The rearrangement
- D. Equimeasurability and the Hardy–Littlewood inequality

## iv. References

- E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS (2001), Sec. 3.3.
-/

@[expose] public noncomputable section

namespace Rearrangement

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

/-! ## A. The distribution function -/

section Distribution

variable {α : Type*} [MeasurableSpace α]

/-- The distribution function `t ↦ μ {f > t}`. -/
def distribution (μ : Measure α) (f : α → ℝ) (t : ℝ) : ℝ≥0∞ := μ {x | t < f x}

/-- The distribution function is nonincreasing. -/
lemma distribution_antitone (μ : Measure α) (f : α → ℝ) : Antitone (distribution μ f) :=
  fun _ _ h => measure_mono fun _ hx => lt_of_le_of_lt h hx

/-- The distribution function is right-continuous: `μ {f > s} = ⨆ n, μ {f > s + 1/(n+1)}`. -/
lemma distribution_eq_iSup (μ : Measure α) (f : α → ℝ) (s : ℝ) :
    distribution μ f s = ⨆ n : ℕ, distribution μ f (s + 1 / (n + 1)) := by
  have hU : {x | s < f x} = ⋃ n : ℕ, {x | s + 1 / ((n : ℝ) + 1) < f x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun h => ?_, fun ⟨n, hn⟩ => lt_trans (by simp; positivity) hn⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
    exact ⟨n, by linarith⟩
  refine (congrArg μ hU).trans (Monotone.measure_iUnion fun n n' h => ?_)
  refine fun x (hx : _ < _) => lt_of_le_of_lt ?_ hx
  gcongr

/-- The distribution function tends to the total mass at `-∞`. -/
lemma distribution_iSup_neg (μ : Measure α) (f : α → ℝ) :
    ⨆ n : ℕ, distribution μ f (-n) = μ univ := by
  have hU : (univ : Set α) = ⋃ n : ℕ, {x | -(n : ℝ) < f x} := by
    refine (eq_univ_of_forall fun x => ?_).symm
    obtain ⟨n, hn⟩ := exists_nat_gt (-f x)
    exact mem_iUnion.2 ⟨n, by simp only [mem_ofPred_eq]; linarith⟩
  rw [hU]
  refine (Monotone.measure_iUnion (s := fun n : ℕ => {x | -(n : ℝ) < f x})
    fun n n' h x (hx : -(n : ℝ) < f x) => ?_).symm
  exact show -(n' : ℝ) < f x from lt_of_le_of_lt (neg_le_neg (Nat.cast_le.2 h)) hx

/-- A distribution function that is finite somewhere drops below every positive level. -/
lemma exists_distribution_lt {μ : Measure α} {f : α → ℝ} (hf : Measurable f) {t₀ : ℝ}
    (ht₀ : distribution μ f t₀ ≠ ⊤) {V : ℝ≥0∞} (hV : 0 < V) :
    ∃ T, distribution μ f T < V := by
  have hI : (⋂ n : ℕ, {x | (n : ℝ) < f x}) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (f x)
    exact (not_lt.2 hn) (mem_iInter.1 hx n)
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ => {x | (n : ℝ) < f x})
    (fun n => (measurableSet_lt measurable_const hf).nullMeasurableSet)
    (fun n n' h x (hx : _ < _) => lt_of_le_of_lt (by exact_mod_cast h) hx)
    ⟨⌈t₀⌉₊, ne_top_of_le_ne_top ht₀ (distribution_antitone μ f (Nat.le_ceil t₀))⟩
  rw [hI, measure_empty] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (Iio_mem_nhds hV)).exists
  exact ⟨n, hn⟩

end Distribution

/-! ## B. Balls of prescribed measure -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The set of points whose centered ball has measure below `L` has measure `L`. -/
lemma measure_setOf_measure_ball_lt (L : ℝ≥0∞) :
    μ {x | μ (ball (0 : E) ‖x‖) < L} = L := by
  set d := Module.finrank ℝ E
  set c := μ (ball (0 : E) 1)
  have hc0 : c ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hct : c ≠ ⊤ := measure_ball_lt_top.ne
  have hd : d ≠ 0 := Module.finrank_pos.ne'
  rcases eq_or_ne L ⊤ with rfl | hLt
  · simp [measure_ball_lt_top, measure_univ_of_isAddLeftInvariant]
  rcases eq_or_ne L 0 with rfl | hL0
  · simp
  set ρ : ℝ := (L / c).toReal ^ ((d : ℝ)⁻¹)
  have hLc : L / c ≠ ⊤ := ENNReal.div_ne_top hLt hc0
  have hρd : ρ ^ d = (L / c).toReal := Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg hd
  have hρpos : 0 < ρ ^ d := by
    rw [hρd]; exact ENNReal.toReal_pos (ENNReal.div_pos hL0 hct).ne' hLc
  have hρ : 0 ≤ ρ := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hball : ENNReal.ofReal (ρ ^ d) * c = L := by
    rw [hρd, ENNReal.ofReal_toReal hLc, ENNReal.div_mul_cancel hc0 hct]
  have hset : {x : E | μ (ball (0 : E) ‖x‖) < L} = ball (0 : E) ρ := by
    ext x
    rw [mem_ofPred_eq, Measure.addHaar_ball μ 0 (norm_nonneg x), ← hball,
      ENNReal.mul_lt_mul_iff_left hc0 hct, ENNReal.ofReal_lt_ofReal_iff hρpos,
      pow_lt_pow_iff_left₀ (norm_nonneg x) hρ hd, mem_ball_zero_iff]
  rw [hset, Measure.addHaar_ball μ 0 hρ, hball]

/-- An additive Haar measure has no atom at the origin. -/
lemma measure_singleton_zero : μ {(0 : E)} = 0 := by
  have := Measure.addHaar_sphere μ (0 : E) 0
  rwa [sphere_zero] at this

/-! ## C. The rearrangement -/

/-- The symmetric decreasing rearrangement: `f* x = sup {t | μ (ball 0 ‖x‖) < μ {f > t}}`. -/
def symmRearrange (f : E → ℝ) (x : E) : ℝ :=
  sSup {t | μ (ball (0 : E) ‖x‖) < distribution μ f t}

variable {μ}

/-- For a level `V` strictly between `0` and `∞`, the levels `t` with `V < μ {f > t}` form a
nonempty set bounded above. -/
lemma nonempty_bddAbove_levels {f : E → ℝ} (hf : Measurable f) {t₀ : ℝ}
    (ht₀ : distribution μ f t₀ ≠ ⊤) {V : ℝ≥0∞} (hV : 0 < V) (hVt : V ≠ ⊤) :
    {t | V < distribution μ f t}.Nonempty ∧ BddAbove {t | V < distribution μ f t} := by
  constructor
  · have : V < ⨆ n : ℕ, distribution μ f (-n) := by
      rw [distribution_iSup_neg, measure_univ_of_isAddLeftInvariant]; exact hVt.lt_top
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 this
    exact ⟨-n, hn⟩
  · obtain ⟨T, hT⟩ := exists_distribution_lt hf ht₀ hV
    refine ⟨T, fun t (ht : V < _) => le_of_not_gt fun hTt => ?_⟩
    exact (not_lt.2 (distribution_antitone μ f hTt.le)) (hT.trans ht)

/-- The superlevel sets of `f*` away from the origin. -/
lemma lt_symmRearrange_iff {f : E → ℝ} (hf : Measurable f) {t₀ : ℝ}
    (ht₀ : distribution μ f t₀ ≠ ⊤) {x : E} (hx : x ≠ 0) (s : ℝ) :
    s < symmRearrange μ f x ↔ μ (ball (0 : E) ‖x‖) < distribution μ f s := by
  have hV : 0 < μ (ball (0 : E) ‖x‖) := measure_ball_pos μ 0 (norm_pos_iff.2 hx)
  obtain ⟨hne, hbdd⟩ := nonempty_bddAbove_levels hf ht₀ hV measure_ball_lt_top.ne
  constructor
  · intro h
    obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup hne h
    exact ht.trans_le (distribution_antitone μ f hst.le)
  · intro h
    rw [distribution_eq_iSup] at h
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 h
    exact (lt_add_of_pos_right s (by positivity)).trans_le (le_csSup hbdd hn)

/-- The rearrangement is radially nonincreasing. -/
lemma isRadialNonincreasing_symmRearrange {f : E → ℝ} (hf : Measurable f) {t₀ : ℝ}
    (ht₀ : distribution μ f t₀ ≠ ⊤) : IsRadialNonincreasing (symmRearrange μ f) := by
  refine ⟨fun r => sSup {t | μ (ball (0 : E) r) < distribution μ f t}, fun r hr r' hr' h => ?_,
    fun x _ => rfl⟩
  have hV : ∀ ρ : ℝ, 0 < ρ → 0 < μ (ball (0 : E) ρ) := fun ρ hρ => measure_ball_pos μ 0 hρ
  obtain ⟨hne, -⟩ := nonempty_bddAbove_levels hf ht₀ (hV r' hr') measure_ball_lt_top.ne
  obtain ⟨-, hbdd⟩ := nonempty_bddAbove_levels hf ht₀ (hV r hr) measure_ball_lt_top.ne
  exact csSup_le_csSup hbdd hne fun t (ht : _ < _) =>
    (measure_mono (ball_subset_ball h)).trans_lt ht

/-- The rearrangement of a nonnegative function is nonnegative. -/
lemma symmRearrange_nonneg {f : E → ℝ} (hf0 : 0 ≤ f) (x : E) : 0 ≤ symmRearrange μ f x := by
  by_cases hb : BddAbove {t | μ (ball (0 : E) ‖x‖) < distribution μ f t}
  · refine le_of_forall_lt fun c hc => (show c < c / 2 by linarith).trans_le (le_csSup hb ?_)
    have : {y | c / 2 < f y} = univ := eq_univ_of_forall fun y => by
      simp only [mem_ofPred_eq]; linarith [show 0 ≤ f y from hf0 y]
    show _ < μ _
    rw [this, measure_univ_of_isAddLeftInvariant]
    exact measure_ball_lt_top
  · exact (Real.sSup_of_not_bddAbove hb).ge

/-! ## D. Equimeasurability and the Hardy–Littlewood inequality -/

/-- Away from the origin, a superlevel set of `f*` is the set of points whose centered ball is
smaller than the corresponding superlevel set of `f`. -/
lemma setOf_lt_symmRearrange_sdiff {f : E → ℝ} (hf : Measurable f) {t₀ : ℝ}
    (ht₀ : distribution μ f t₀ ≠ ⊤) (s : ℝ) :
    {x | s < symmRearrange μ f x} \ {0} =
      {x : E | μ (ball (0 : E) ‖x‖) < distribution μ f s} \ {0} := by
  ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff]
  exact ⟨fun ⟨h, hx⟩ => ⟨(lt_symmRearrange_iff hf ht₀ hx s).1 h, hx⟩,
    fun ⟨h, hx⟩ => ⟨(lt_symmRearrange_iff hf ht₀ hx s).2 h, hx⟩⟩

/-- The rearrangement is equimeasurable with `f`. -/
theorem measure_lt_symmRearrange {f : E → ℝ} (hf : Measurable f) {t₀ : ℝ}
    (ht₀ : distribution μ f t₀ ≠ ⊤) (s : ℝ) :
    μ {x | s < symmRearrange μ f x} = distribution μ f s := by
  rw [← measure_sdiff_null (measure_singleton_zero μ), setOf_lt_symmRearrange_sdiff hf ht₀,
    measure_sdiff_null (measure_singleton_zero μ), measure_setOf_measure_ball_lt]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
/-- The points whose centered ball is smaller than `L` form a measurable set. -/
lemma measurableSet_setOf_measure_ball_lt (L : ℝ≥0∞) :
    MeasurableSet {x : E | μ (ball (0 : E) ‖x‖) < L} := by
  have hmono : Monotone fun r : ℝ => μ (ball (0 : E) r) := fun _ _ h =>
    measure_mono (ball_subset_ball h)
  exact measurableSet_lt (hmono.measurable.comp measurable_norm) measurable_const

/-- The rearrangement is measurable. -/
lemma measurable_symmRearrange {f : E → ℝ} (hf : Measurable f) {t₀ : ℝ}
    (ht₀ : distribution μ f t₀ ≠ ⊤) : Measurable (symmRearrange μ f) := by
  refine measurable_of_Ioi fun s => ?_
  have h : symmRearrange μ f ⁻¹' Ioi s =
      ({x | s < symmRearrange μ f x} \ {0}) ∪ ({x | s < symmRearrange μ f x} ∩ {0}) :=
    (sdiff_union_inter _ _).symm
  rw [h, setOf_lt_symmRearrange_sdiff hf ht₀]
  exact ((measurableSet_setOf_measure_ball_lt _).diff (measurableSet_singleton 0)).union
    (subsingleton_singleton.anti inter_subset_right).measurableSet

/-- The Hardy–Littlewood inequality `∫ f g ≤ ∫ f* g*` for nonnegative measurable functions
whose distribution functions are finite at some level. -/
theorem lintegral_mul_le_symmRearrange {f g : E → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hfm : Measurable f) (hgm : Measurable g) {s₀ t₀ : ℝ} (hs₀ : distribution μ f s₀ ≠ ⊤)
    (ht₀ : distribution μ g t₀ ≠ ⊤) :
    ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (symmRearrange μ f x) * ENNReal.ofReal (symmRearrange μ g x) ∂μ :=
  IsRadialNonincreasing.lintegral_mul_le (measure_singleton_zero μ) hf hg
    (symmRearrange_nonneg hf) (symmRearrange_nonneg hg) hfm hgm
    (measurable_symmRearrange hfm hs₀) (measurable_symmRearrange hgm ht₀)
    (fun s => (measure_lt_symmRearrange hfm hs₀ s).symm)
    (fun t => (measure_lt_symmRearrange hgm ht₀ t).symm)
    (isRadialNonincreasing_symmRearrange hfm hs₀) (isRadialNonincreasing_symmRearrange hgm ht₀)

end Rearrangement
