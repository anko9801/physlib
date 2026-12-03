/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.Mathematics.Variational.RieszRearrangement
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Elementary properties of the Riesz set functional

Monotonicity, bounds, additivity, translation invariance and continuity of
`I(A, B, C) = ∫_A μ {y ∈ C | x - y ∈ B} dx`.

## i. Overview

On a group with a left- and negation-invariant measure, the set functional `I(A, B, C)` is the
measure of `{(x, y) | x ∈ A, x - y ∈ B, y ∈ C}`. It is monotone in each argument, only sees
its arguments up to null sets, is bounded by the product of any two of the three measures,
is additive over disjoint unions in each argument and is invariant under the translations
`(A, B, C) ↦ (A + b + c, B + b, C + c)`. A perturbation bound controls the change of `I`
when the three sets are enlarged, which is the continuity used in every approximation step
of the proof of the Riesz rearrangement inequality for sets.

## ii. Key results

- `rieszSet_mono`, `rieszSet_congr_ae`, `rieszSet_mono_ae` : monotonicity and invariance
  under null modifications.
- `rieszSet_le_mul_left`, `rieszSet_le_mul_right`, `rieszSet_univ` : product bounds.
- `rieszSet_biUnion_left`, `rieszSet_biUnion_mid`, `rieszSet_biUnion_right` : finite
  additivity.
- `rieszSet_translate` : translation invariance.
- `rieszSet_le_add_of_subset` : the perturbation bound.
- `rieszSet_smul_measure` : homogeneity in the measure.
- `rieszSet_le_symmSet_of_measure_eq_top` : the rearrangement inequality when one of the sets
  has infinite measure.

## iii. Table of contents

- A. Monotonicity and null sets
- B. Product bounds
- C. Additivity
- D. Translations
- E. The perturbation bound
- F. Scaling and sets of infinite measure

## iv. References

- E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS (2001), Sec. 3.6–3.9.
-/

@[expose] public noncomputable section

namespace Rearrangement

open MeasureTheory Set Metric
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure E}

/-! ## A. Monotonicity and null sets -/

omit [BorelSpace E] [SecondCountableTopology E] in
/-- The Riesz set functional is monotone in each argument. -/
lemma rieszSet_mono {A B C A' B' C' : Set E} (hA : A ⊆ A') (hB : B ⊆ B') (hC : C ⊆ C') :
    rieszSet μ A B C ≤ rieszSet μ A' B' C' :=
  (lintegral_mono_set hA).trans' <| lintegral_mono fun _ =>
    measure_mono <| inter_subset_inter (fun _ hy => hB hy) hC

variable [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

omit [SecondCountableTopology E] in
/-- The map `y ↦ x - y` preserves the measure. -/
lemma measurePreserving_const_sub (x : E) : MeasurePreserving (fun y => x - y) μ μ :=
  Measure.measurePreserving_sub_left μ x

lemma measurableSet_sub_mem {B : Set E} (hB : MeasurableSet B) (x : E) :
    MeasurableSet {y | x - y ∈ B} :=
  (measurable_const.sub measurable_id) hB

omit [SecondCountableTopology E] in
/-- The set `{y | x - y ∈ B}` has the measure of `B`. -/
lemma measure_sub_mem {B : Set E} (hB : MeasurableSet B) (x : E) : μ {y | x - y ∈ B} = μ B :=
  (measurePreserving_const_sub x).measure_preimage hB.nullMeasurableSet

omit [SecondCountableTopology E] in
/-- The set `{y | x - y ∈ B}` only depends on `B` up to null sets. -/
lemma sub_mem_ae_eq {B B' : Set E} (hB : B =ᵐ[μ] B') (x : E) :
    {y | x - y ∈ B} =ᵐ[μ] {y | x - y ∈ B'} :=
  (measurePreserving_const_sub (μ := μ) x).quasiMeasurePreserving.preimage_ae_eq hB

omit [SecondCountableTopology E] in
/-- The Riesz set functional only sees its arguments up to null sets. -/
lemma rieszSet_congr_ae {A B C A' B' C' : Set E} (hA : A =ᵐ[μ] A') (hB : B =ᵐ[μ] B')
    (hC : C =ᵐ[μ] C') : rieszSet μ A B C = rieszSet μ A' B' C' := by
  unfold rieszSet
  rw [setLIntegral_congr hA]
  exact lintegral_congr fun x => measure_congr ((sub_mem_ae_eq hB x).inter hC)

omit [SecondCountableTopology E] in
/-- The Riesz set functional is monotone up to null sets. -/
lemma rieszSet_mono_ae {A B C A' B' C' : Set E} (hA : A ≤ᵐ[μ] A') (hB : B ≤ᵐ[μ] B')
    (hC : C ≤ᵐ[μ] C') : rieszSet μ A B C ≤ rieszSet μ A' B' C' := by
  rw [rieszSet_congr_ae (inter_eq_left_ae_of_ae_le hA).symm (inter_eq_left_ae_of_ae_le hB).symm
    (inter_eq_left_ae_of_ae_le hC).symm]
  exact rieszSet_mono inter_subset_right inter_subset_right inter_subset_right
where
  inter_eq_left_ae_of_ae_le {s t : Set E} (h : s ≤ᵐ[μ] t) : s ∩ t =ᵐ[μ] s :=
    ae_eq_set.2 ⟨measure_mono_null (fun _ hx => (hx.2 hx.1.1).elim) measure_empty,
      by rw [sdiff_self_inter]; exact ae_subset.1 h⟩

/-! ## B. Product bounds -/

omit [BorelSpace E] [SecondCountableTopology E] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
/-- `I(A, B, C) ≤ μ(A) μ(C)`. -/
lemma rieszSet_le_mul_right (A B C : Set E) : rieszSet μ A B C ≤ μ A * μ C := by
  unfold rieszSet
  calc ∫⁻ x in A, μ ({y | x - y ∈ B} ∩ C) ∂μ ≤ ∫⁻ _ in A, μ C ∂μ :=
        lintegral_mono fun _ => measure_mono inter_subset_right
    _ = μ A * μ C := by rw [setLIntegral_const, mul_comm]

omit [SecondCountableTopology E] in
/-- `I(A, B, C) ≤ μ(A) μ(B)`. -/
lemma rieszSet_le_mul_left (A : Set E) {B : Set E} (hB : MeasurableSet B) (C : Set E) :
    rieszSet μ A B C ≤ μ A * μ B := by
  unfold rieszSet
  calc ∫⁻ x in A, μ ({y | x - y ∈ B} ∩ C) ∂μ ≤ ∫⁻ _ in A, μ B ∂μ :=
        lintegral_mono fun x => (measure_mono inter_subset_left).trans_eq (measure_sub_mem hB x)
    _ = μ A * μ B := by rw [setLIntegral_const, mul_comm]

omit [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
/-- The set of pairs `(x, y)` with `x - y ∈ B` and `y ∈ C` is measurable. -/
lemma measurableSet_rieszPairs {B C : Set E} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    MeasurableSet {p : E × E | p.1 - p.2 ∈ B ∧ p.2 ∈ C} :=
  ((measurable_fst.sub measurable_snd) hB).inter (measurable_snd hC)

omit [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
/-- The integrand of the Riesz set functional is measurable. -/
lemma measurable_rieszInner [SFinite μ] {B C : Set E} (hB : MeasurableSet B)
    (hC : MeasurableSet C) : Measurable fun x => μ ({y | x - y ∈ B} ∩ C) :=
  measurable_measure_prodMk_left (measurableSet_rieszPairs hB hC)

omit [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
/-- `I(A, B, C)` as a double integral of indicator functions. -/
lemma rieszSet_eq_lintegral {A B C : Set E} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    rieszSet μ A B C = ∫⁻ x, ∫⁻ y, A.indicator 1 x * (B.indicator 1 (x - y) * C.indicator 1 y)
      ∂μ ∂μ := by
  rw [rieszSet, ← lintegral_indicator hA]
  refine lintegral_congr fun x => ?_
  have hin : μ ({y | x - y ∈ B} ∩ C) = ∫⁻ y, B.indicator 1 (x - y) * C.indicator 1 y ∂μ := by
    rw [← lintegral_indicator_one ((measurableSet_sub_mem hB x).inter hC)]
    refine lintegral_congr fun y => ?_
    by_cases h1 : x - y ∈ B <;> by_cases h2 : y ∈ C <;> simp [h1, h2]
  by_cases hx : x ∈ A
  · simp only [indicator_of_mem hx, Pi.one_apply, one_mul]
    exact hin
  · simp [hx]

omit [μ.IsNegInvariant] in
/-- `I(E, B, C) = μ(B) μ(C)`. -/
lemma rieszSet_univ [SFinite μ] {B C : Set E} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    rieszSet μ univ B C = μ B * μ C := by
  have hS := measurableSet_rieszPairs hB hC
  have h1 : rieszSet μ univ B C = (μ.prod μ) {p : E × E | p.1 - p.2 ∈ B ∧ p.2 ∈ C} := by
    rw [Measure.prod_apply hS, rieszSet, Measure.restrict_univ]; rfl
  rw [h1, Measure.prod_apply_symm hS]
  have h2 : ∀ y, μ ((fun x => (x, y)) ⁻¹' {p : E × E | p.1 - p.2 ∈ B ∧ p.2 ∈ C}) =
      C.indicator (fun _ => μ B) y := by
    intro y
    by_cases hy : y ∈ C
    · rw [indicator_of_mem hy]
      have : (fun x => (x, y)) ⁻¹' {p : E × E | p.1 - p.2 ∈ B ∧ p.2 ∈ C} =
          (fun x => x - y) ⁻¹' B := by ext x; simp [hy]
      rw [this]
      exact (measurePreserving_sub_right μ y).measure_preimage hB.nullMeasurableSet
    · rw [indicator_of_notMem hy]
      exact measure_mono_null (fun x hx => hy hx.2) measure_empty
  simp_rw [h2]
  rw [lintegral_indicator_const hC, mul_comm]

omit [μ.IsNegInvariant] in
/-- `I(A, B, C) ≤ μ(B) μ(C)`. -/
lemma rieszSet_le_mul_mid [SFinite μ] (A : Set E) {B C : Set E} (hB : MeasurableSet B)
    (hC : MeasurableSet C) : rieszSet μ A B C ≤ μ B * μ C :=
  (rieszSet_mono (subset_univ A) subset_rfl subset_rfl).trans_eq (rieszSet_univ hB hC)

/-! ## C. Additivity -/

omit [BorelSpace E] [SecondCountableTopology E] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
/-- Additivity in the first argument. -/
lemma rieszSet_biUnion_left {ι : Type*} {s : Finset ι} {A : ι → Set E}
    (hd : (s : Set ι).PairwiseDisjoint A) (hm : ∀ i ∈ s, MeasurableSet (A i)) (B C : Set E) :
    rieszSet μ (⋃ i ∈ s, A i) B C = ∑ i ∈ s, rieszSet μ (A i) B C :=
  lintegral_biUnion_finset hd hm _

omit [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
/-- Additivity in the third argument. -/
lemma rieszSet_biUnion_right [SFinite μ] {ι : Type*} {s : Finset ι} {C : ι → Set E}
    (hd : (s : Set ι).PairwiseDisjoint C) (hm : ∀ i ∈ s, MeasurableSet (C i)) (A : Set E)
    {B : Set E} (hB : MeasurableSet B) :
    rieszSet μ A B (⋃ i ∈ s, C i) = ∑ i ∈ s, rieszSet μ A B (C i) := by
  unfold rieszSet
  rw [← lintegral_finsetSum _ fun i hi => measurable_rieszInner hB (hm i hi)]
  refine lintegral_congr fun x => ?_
  rw [inter_iUnion₂, measure_biUnion_finset]
  · exact fun i hi j hj hij => (hd hi hj hij).mono inter_subset_right inter_subset_right
  · exact fun i hi => (measurableSet_sub_mem hB x).inter (hm i hi)

omit [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
/-- Additivity in the second argument. -/
lemma rieszSet_biUnion_mid [SFinite μ] {ι : Type*} {s : Finset ι} {B : ι → Set E}
    (hd : (s : Set ι).PairwiseDisjoint B) (hm : ∀ i ∈ s, MeasurableSet (B i)) (A : Set E)
    {C : Set E} (hC : MeasurableSet C) :
    rieszSet μ A (⋃ i ∈ s, B i) C = ∑ i ∈ s, rieszSet μ A (B i) C := by
  unfold rieszSet
  rw [← lintegral_finsetSum _ fun i hi => measurable_rieszInner (hm i hi) hC]
  refine lintegral_congr fun x => ?_
  have : {y | x - y ∈ ⋃ i ∈ s, B i} ∩ C = ⋃ i ∈ s, ({y | x - y ∈ B i} ∩ C) := by
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
    exact ⟨fun ⟨⟨i, hi, h⟩, hy⟩ => ⟨i, hi, h, hy⟩, fun ⟨i, hi, h, hy⟩ => ⟨⟨i, hi, h⟩, hy⟩⟩
  rw [this, measure_biUnion_finset]
  · exact fun i hi j hj hij => Disjoint.mono inter_subset_left inter_subset_left
      ((hd hi hj hij).preimage (fun y => x - y))
  · exact fun i hi => (measurableSet_sub_mem (hm i hi) x).inter hC

/-! ## D. Translations -/

omit [μ.IsNegInvariant] in
/-- Translation invariance: `I(A + b + c, B + b, C + c) = I(A, B, C)`. -/
lemma rieszSet_translate [SFinite μ] {A B C : Set E} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hC : MeasurableSet C) (b c : E) :
    rieszSet μ ((fun x => x - (b + c)) ⁻¹' A) ((fun x => x - b) ⁻¹' B)
      ((fun x => x - c) ⁻¹' C) = rieszSet μ A B C := by
  unfold rieszSet
  have hin : ∀ x, μ ({y | x - y ∈ (fun x => x - b) ⁻¹' B} ∩ (fun x => x - c) ⁻¹' C) =
      μ ({y | x - (b + c) - y ∈ B} ∩ C) := by
    intro x
    have : {y | x - y ∈ (fun x => x - b) ⁻¹' B} ∩ (fun x => x - c) ⁻¹' C =
        (fun y => y - c) ⁻¹' ({y | x - (b + c) - y ∈ B} ∩ C) := by
      ext y
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩ <;>
        convert h1 using 1 <;> abel
    rw [this]
    exact (measurePreserving_sub_right μ c).measure_preimage
      ((measurableSet_sub_mem hB _).inter hC).nullMeasurableSet
  simp_rw [hin]
  exact (measurePreserving_sub_right μ (b + c)).setLIntegral_comp_preimage hA
    (measurable_rieszInner hB hC)

/-! ## E. The perturbation bound -/

omit [SecondCountableTopology E] in
/-- Enlarging the three sets changes `I` by at most the measures of the added parts. -/
lemma rieszSet_le_add_of_subset {A B C A' B' C' : Set E} (hA : A ⊆ A')
    (hBm : MeasurableSet B) (hB'm : MeasurableSet B') :
    rieszSet μ A' B' C' ≤
      rieszSet μ A B C + μ (A' \ A) * μ C + μ A' * (μ (B' \ B) + μ (C' \ C)) := by
  set g : E → ℝ≥0∞ := fun x => μ ({y | x - y ∈ B} ∩ C)
  have hin : ∀ x, μ ({y | x - y ∈ B'} ∩ C') ≤ g x + (μ (B' \ B) + μ (C' \ C)) := by
    intro x
    have hsub : {y | x - y ∈ B'} ∩ C' ⊆
        ({y | x - y ∈ B} ∩ C) ∪ ({y | x - y ∈ B' \ B} ∪ (C' \ C)) := by
      rintro y ⟨h1, h2⟩
      by_cases hyB : x - y ∈ B
      · by_cases hyC : y ∈ C
        · exact Or.inl ⟨hyB, hyC⟩
        · exact Or.inr (Or.inr ⟨h2, hyC⟩)
      · exact Or.inr (Or.inl ⟨h1, hyB⟩)
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    exact (measure_sub_mem (hB'm.diff hBm) x).le
  calc rieszSet μ A' B' C' ≤ ∫⁻ x in A', g x + (μ (B' \ B) + μ (C' \ C)) ∂μ :=
        lintegral_mono hin
    _ = ∫⁻ x in A', g x ∂μ + μ A' * (μ (B' \ B) + μ (C' \ C)) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm]
    _ ≤ rieszSet μ A B C + μ (A' \ A) * μ C + μ A' * (μ (B' \ B) + μ (C' \ C)) := by
        refine add_le_add ?_ le_rfl
        calc ∫⁻ x in A', g x ∂μ = ∫⁻ x in A ∪ (A' \ A), g x ∂μ := by
              rw [union_sdiff_cancel hA]
          _ ≤ ∫⁻ x in A, g x ∂μ + ∫⁻ x in A' \ A, g x ∂μ := lintegral_union_le _ _ _
          _ ≤ _ := add_le_add le_rfl (rieszSet_le_mul_right (A' \ A) B C)

/-- An inequality that holds up to `δ M` for all small `δ > 0` holds exactly. -/
lemma le_of_forall_le_add_mul {a b M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∀ δ : ℝ≥0∞, 0 < δ → δ ≤ 1 → a ≤ b + δ * M) : a ≤ b := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rcases eq_or_ne M 0 with rfl | hM0
  · simpa using (h 1 one_pos le_rfl).trans le_self_add
  have hε' : (ε : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hε.ne'
  refine (h (min 1 (ε / M)) (lt_min one_pos (ENNReal.div_pos hε' hM)) (min_le_left _ _)).trans
    (add_le_add le_rfl ?_)
  calc min 1 ((ε : ℝ≥0∞) / M) * M ≤ ε / M * M := by gcongr; exact min_le_right _ _
    _ = ε := ENNReal.div_mul_cancel hM0 hM

/-! ## F. Scaling and sets of infinite measure -/

omit [BorelSpace E] [SecondCountableTopology E] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
/-- `I` is homogeneous of degree two in the measure. -/
lemma rieszSet_smul_measure (c : NNReal) (A B C : Set E) :
    rieszSet ((c : ℝ≥0∞) • μ) A B C = (c : ℝ≥0∞) ^ 2 * rieszSet μ A B C := by
  unfold rieszSet
  simp only [Measure.restrict_smul, lintegral_smul_measure, smul_apply, smul_eq_mul]
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← mul_assoc, sq]

section Infinite

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [Nontrivial F] {ν : Measure F} [ν.IsAddHaarMeasure]

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] [ν.IsAddHaarMeasure] in
/-- The rearranged set is measurable. -/
lemma measurableSet_symmSet (A : Set F) : MeasurableSet (symmSet ν A) :=
  measurableSet_setOf_measure_ball_lt _

/-- The rearranged set has the measure of the original set. -/
lemma measure_symmSet (A : Set F) : ν (symmSet ν A) = ν A :=
  measure_setOf_measure_ball_lt ν _

omit [BorelSpace F] [Nontrivial F] in
/-- A set of infinite measure is rearranged into the whole space. -/
lemma symmSet_of_measure_eq_top {A : Set F} (hA : ν A = ⊤) : symmSet ν A = univ :=
  eq_univ_of_forall fun x => show ν (ball 0 ‖x‖) < ν A from hA ▸ measure_ball_lt_top

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [BorelSpace F] [Nontrivial F]
  [ν.IsAddHaarMeasure] in
/-- The rearranged set only depends on the measure. -/
lemma symmSet_congr {A B : Set F} (h : ν A = ν B) : symmSet ν A = symmSet ν B := by
  unfold symmSet
  rw [h]

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [BorelSpace F] [Nontrivial F]
  [ν.IsAddHaarMeasure] in
/-- Rearranging is monotone in the measure. -/
lemma symmSet_mono {A B : Set F} (h : ν A ≤ ν B) : symmSet ν A ⊆ symmSet ν B :=
  fun _ hx => lt_of_lt_of_le hx h

/-- The Riesz rearrangement inequality for sets when one of them has infinite measure. -/
lemma rieszSet_le_symmSet_of_measure_eq_top {A B C : Set F} (hB : MeasurableSet B)
    (hC : MeasurableSet C) (h : ν A = ⊤ ∨ ν B = ⊤ ∨ ν C = ⊤) :
    rieszSet ν A B C ≤ rieszSet ν (symmSet ν A) (symmSet ν B) (symmSet ν C) := by
  have hB' := measurableSet_symmSet (ν := ν) B
  have hC' := measurableSet_symmSet (ν := ν) C
  rcases h with h | h | h
  · rw [symmSet_of_measure_eq_top h, rieszSet_univ hB' hC', measure_symmSet, measure_symmSet]
    exact rieszSet_le_mul_mid A hB hC
  · refine (rieszSet_le_mul_right A B C).trans (le_of_eq ?_)
    rw [symmSet_of_measure_eq_top h, rieszSet, setLIntegral_congr_fun (measurableSet_symmSet A)
      (fun x _ => by rw [show {y : F | x - y ∈ univ} = univ from eq_univ_of_forall fun _ => trivial,
        univ_inter])]
    rw [setLIntegral_const, measure_symmSet, measure_symmSet, mul_comm]
  · refine (rieszSet_le_mul_left A hB C).trans (le_of_eq ?_)
    rw [symmSet_of_measure_eq_top h, rieszSet, setLIntegral_congr_fun (measurableSet_symmSet A)
      (fun x _ => by rw [inter_univ, measure_sub_mem hB' x])]
    rw [setLIntegral_const, measure_symmSet, measure_symmSet, mul_comm]

end Infinite

end Rearrangement