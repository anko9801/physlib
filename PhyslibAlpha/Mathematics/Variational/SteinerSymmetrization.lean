/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.Mathematics.Variational.RieszOneDim

/-!
# Steiner symmetrization

Replacing every line section of a compact set by a centered interval of the same length
keeps the set compact and its measure fixed, and does not decrease the Riesz set functional.

## i. Overview

On a product `α × ℝ`, the Steiner symmetrization of `N` replaces the section
`N_k = {t | (k, t) ∈ N}` by the closed interval centered at `0` with the length of `N_k`
(and by the empty set if `N_k` is empty). For a compact `N` the length of `N_k` is upper
semicontinuous in `k`, so the symmetrized set is closed; by Fubini it has the measure of `N`.
When `α` is a group, Fubini also writes `I(N₁, N₂, N₃)` as the integral over `k, k'` of the
one-dimensional functional `I((N₁)_k, (N₂)_{k - k'}, (N₃)_{k'})` of sections, and the
inequality for compact sets on the line, applied section by section, shows that Steiner
symmetrization does not decrease `I`.

## ii. Key results

- `symmIcc` : the closed centered interval with the length of a set on the line.
- `steinerProd` : Steiner symmetrization on a product `α × ℝ`.
- `isClosed_steinerProd`, `measure_steinerProd` : closedness and preservation of measure.
- `rieszSet_le_steinerProd` : Steiner symmetrization does not decrease `I`.

## iii. Table of contents

- A. Centered intervals on the line
- B. Steiner symmetrization on a product
- C. Steiner symmetrization and the Riesz functional

## iv. References

- E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS (2001), Sec. 3.7–3.9.
- H. J. Brascamp, E. H. Lieb and J. M. Luttinger, *A general rearrangement inequality for
  multiple integrals*, J. Funct. Anal. 17 (1974), 227–237.
-/

@[expose] public noncomputable section

namespace Rearrangement

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

/-! ## A. Centered intervals on the line -/

open Classical in
/-- The closed centered interval with the length of `X`, or the empty set if `X` is empty. -/
def symmIcc (X : Set ℝ) : Set ℝ :=
  if X.Nonempty then Icc (-((volume X).toReal / 2)) ((volume X).toReal / 2) else ∅

lemma measurableSet_symmIcc (X : Set ℝ) : MeasurableSet (symmIcc X) := by
  unfold symmIcc
  split_ifs
  exacts [measurableSet_Icc, MeasurableSet.empty]

lemma mem_symmIcc {X : Set ℝ} {t : ℝ} :
    t ∈ symmIcc X ↔ X.Nonempty ∧ 2 * |t| ≤ (volume X).toReal := by
  unfold symmIcc
  split_ifs with h
  · rw [mem_Icc, ← abs_le]
    exact ⟨fun ht => ⟨h, by linarith⟩, fun ht => by linarith [ht.2]⟩
  · simp [h]

/-- The centered interval has the length of the set. -/
lemma volume_symmIcc {X : Set ℝ} (hX : volume X ≠ ⊤) : volume (symmIcc X) = volume X := by
  unfold symmIcc
  split_ifs with h
  · rw [Real.volume_Icc, show (volume X).toReal / 2 - -((volume X).toReal / 2) =
      (volume X).toReal by ring, ENNReal.ofReal_toReal hX]
  · rw [not_nonempty_iff_eq_empty.1 h]

/-- The centered interval agrees with the symmetric rearrangement up to its endpoints. -/
lemma symmSet_ae_eq_symmIcc {X : Set ℝ} (hX : volume X ≠ ⊤) :
    symmSet volume X =ᵐ[volume] symmIcc X := by
  unfold symmIcc
  split_ifs with h
  · have : symmSet volume X = Ioo (-((volume X).toReal / 2)) ((volume X).toReal / 2) := by
      ext x
      simp only [symmSet, mem_ofPred_eq, Real.volume_ball, Real.norm_eq_abs, mem_Ioo]
      rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hX, ← abs_lt]
      constructor <;> intro h <;> linarith
    rw [this]
    exact Ioo_ae_eq_Icc
  · rw [not_nonempty_iff_eq_empty.1 h]
    have : symmSet volume (∅ : Set ℝ) = ∅ := by
      ext x
      simp [symmSet]
    rw [this]

/-- The Riesz inequality for compact sets on the line, with closed centered intervals. -/
lemma rieszSet_le_symmIcc {X Y Z : Set ℝ} (hX : IsCompact X) (hY : IsCompact Y)
    (hZ : IsCompact Z) :
    rieszSet volume X Y Z ≤ rieszSet volume (symmIcc X) (symmIcc Y) (symmIcc Z) :=
  (rieszSet_le_symmSet_of_isCompact_real hX hY hZ).trans_eq <| rieszSet_congr_ae
    (symmSet_ae_eq_symmIcc hX.measure_lt_top.ne) (symmSet_ae_eq_symmIcc hY.measure_lt_top.ne)
    (symmSet_ae_eq_symmIcc hZ.measure_lt_top.ne)

/-- A closed subset of `[-a, a]` missing a point of `[-a, a]` is shorter than `2a`, so the
endpoints `±a` are not in its centered interval. -/
lemma not_mem_symmIcc_of_not_mem {X : Set ℝ} {a s t : ℝ} (hX : IsClosed X)
    (hXa : X ⊆ Icc (-a) a) (hs : s ∈ Icc (-a) a) (hsX : s ∉ X) (ht : |t| = a) :
    t ∉ symmIcc X := by
  rw [mem_symmIcc]
  rintro ⟨⟨x, hx⟩, hle⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hX.isOpen_compl s hsX
  have hs' := mem_Icc.1 hs
  have hx' := mem_Icc.1 (hXa hx)
  rcases eq_or_lt_of_le (abs_nonneg t) with h0 | hpos
  · have ha : a = 0 := by rw [← ht, ← h0]
    exact hsX (show x = s by linarith [hs'.1, hs'.2, hx'.1, hx'.2] ▸ hx)
  have hlohi : max (-a) (s - δ) < min a (s + δ) := by
    simp only [max_lt_iff, lt_min_iff]
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hdisj : Disjoint X (Ioo (max (-a) (s - δ)) (min a (s + δ))) := by
    refine Set.disjoint_left.2 fun y hy hy' => hball ?_ hy
    rw [Real.ball_eq_Ioo]
    exact ⟨lt_of_le_of_lt (le_max_right _ _) hy'.1, lt_of_lt_of_le hy'.2 (min_le_right _ _)⟩
  have hsub : X ∪ Ioo (max (-a) (s - δ)) (min a (s + δ)) ⊆ Icc (-a) a :=
    union_subset hXa fun y hy => ⟨(le_max_left _ _).trans hy.1.le, hy.2.le.trans (min_le_left _ _)⟩
  have hm := measure_mono (μ := volume) hsub
  rw [measure_union hdisj measurableSet_Ioo, Real.volume_Icc, Real.volume_Ioo] at hm
  have hfin : volume X ≠ ⊤ := ((measure_mono hXa).trans_lt measure_Icc_lt_top).ne
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith)] at this
  linarith

/-- Fattening a nonempty compact set on the line by `ρ` adds at least `2ρ` to its length. -/
lemma volume_add_le_volume_thicken {X : Set ℝ} (hX : IsCompact X) (hne : X.Nonempty) {ρ : ℝ}
    (hρ : 0 ≤ ρ) : volume X + ENNReal.ofReal (2 * ρ) ≤ volume {u | ∃ x ∈ X, |u - x| ≤ ρ} := by
  have hm := hX.sSup_mem hne
  have hdisj : Disjoint ((· + ρ) ⁻¹' X) (Ioc (sSup X - ρ) (sSup X + ρ)) := by
    refine Set.disjoint_left.2 fun u hu hu' => ?_
    have := le_csSup hX.bddAbove hu
    linarith [hu'.1]
  have hsub : (· + ρ) ⁻¹' X ∪ Ioc (sSup X - ρ) (sSup X + ρ) ⊆ {u | ∃ x ∈ X, |u - x| ≤ ρ} := by
    refine union_subset (fun u hu => ⟨u + ρ, hu, by simp [abs_of_nonneg hρ]⟩) fun u hu => ?_
    exact ⟨sSup X, hm, abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
  calc volume X + ENNReal.ofReal (2 * ρ)
      = volume ((· + ρ) ⁻¹' X ∪ Ioc (sSup X - ρ) (sSup X + ρ)) := by
        rw [measure_union hdisj measurableSet_Ioc, measure_preimage_add_right, Real.volume_Ioc]
        ring_nf
    _ ≤ _ := measure_mono hsub

/-! ## B. Steiner symmetrization on a product -/

section Product

variable {α : Type*} [TopologicalSpace α]

/-- Steiner symmetrization in the second factor: each section is replaced by the closed
centered interval of the same length. -/
def steinerProd (N : Set (α × ℝ)) : Set (α × ℝ) := {z | z.2 ∈ symmIcc (Prod.mk z.1 ⁻¹' N)}

omit [TopologicalSpace α] in
lemma mem_steinerProd {N : Set (α × ℝ)} {k : α} {t : ℝ} :
    (k, t) ∈ steinerProd N ↔ (Prod.mk k ⁻¹' N).Nonempty ∧
      2 * |t| ≤ (volume (Prod.mk k ⁻¹' N)).toReal :=
  mem_symmIcc

/-- The sections of a compact set are compact. -/
lemma isCompact_slice [T1Space α] {N : Set (α × ℝ)} (hN : IsCompact N) (k : α) :
    IsCompact (Prod.mk k ⁻¹' N) := by
  have : Prod.mk k ⁻¹' N = Prod.snd '' (N ∩ ({k} ×ˢ univ)) := by
    ext t
    constructor
    · intro ht
      exact ⟨(k, t), ⟨ht, rfl, trivial⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzk, -⟩, rfl⟩
      rw [show z = (k, z.2) from Prod.ext (mem_singleton_iff.1 hzk) rfl] at hz
      exact hz
  rw [this]
  exact (hN.inter_right (isClosed_singleton.prod isClosed_univ)).image continuous_snd

/-- The length of the sections of a compact set is upper semicontinuous. -/
lemma eventually_volume_slice_lt [T2Space α] {N : Set (α × ℝ)} (hN : IsCompact N) {k : α}
    {y : ℝ≥0∞} (hy : volume (Prod.mk k ⁻¹' N) < y) :
    ∀ᶠ k' in 𝓝 k, volume (Prod.mk k' ⁻¹' N) < y := by
  have hK := isCompact_slice hN k
  obtain ⟨δ, hδy, hδ⟩ := ((tendsto_measure_thickening_of_isClosed
    ⟨1, one_pos, hK.isBounded.thickening.measure_lt_top.ne⟩ hK.isClosed).eventually
      (gt_mem_nhds hy) |>.and self_mem_nhdsWithin).exists
  set T := thickening δ (Prod.mk k ⁻¹' N)
  have hC : IsCompact (N ∩ (univ ×ˢ Tᶜ)) :=
    hN.inter_right (isClosed_univ.prod isOpen_thickening.isClosed_compl)
  have hk : k ∉ Prod.fst '' (N ∩ univ ×ˢ Tᶜ) := by
    rintro ⟨z, ⟨hz, -, hzT⟩, rfl⟩
    exact hzT (self_subset_thickening hδ _ (show z.2 ∈ Prod.mk z.1 ⁻¹' N from hz))
  filter_upwards [(hC.image continuous_fst).isClosed.isOpen_compl.mem_nhds hk] with k' hk'
  refine lt_of_le_of_lt (measure_mono fun t ht => ?_) hδy
  by_contra htT
  exact (mem_compl_iff _ _).1 hk' ⟨(k', t), ⟨ht, trivial, htT⟩, rfl⟩

/-- The Steiner symmetrization of a compact set is closed. -/
lemma isClosed_steinerProd [T2Space α] {N : Set (α × ℝ)} (hN : IsCompact N) :
    IsClosed (steinerProd N) := by
  have hP : IsClosed (Prod.fst '' N) := (hN.image continuous_fst).isClosed
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun ⟨k, t⟩ hz => ?_)
  rw [mem_compl_iff, mem_steinerProd, not_and_or, not_le] at hz
  rcases hz with hk | ht
  · have hk' : k ∉ Prod.fst '' N := by
      rintro ⟨z, hz, rfl⟩
      exact hk ⟨z.2, hz⟩
    filter_upwards [(continuous_fst.tendsto (k, t)).eventually
      (hP.isOpen_compl.mem_nhds hk')] with z hz hzS
    exact hz ⟨(z.1, (mem_steinerProd.1 hzS).1.some), (mem_steinerProd.1 hzS).1.some_mem, rfl⟩
  · have hfin : volume (Prod.mk k ⁻¹' N) ≠ ⊤ := (isCompact_slice hN k).measure_lt_top.ne
    obtain ⟨y, hy1, hy2⟩ := exists_between ht
    have hlt : volume (Prod.mk k ⁻¹' N) < ENNReal.ofReal y := by
      rwa [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff (by
        linarith [ENNReal.toReal_nonneg (a := volume (Prod.mk k ⁻¹' N))])]
    have h1 := (continuous_fst.tendsto (k, t)).eventually (eventually_volume_slice_lt hN hlt)
    have h2 := (continuous_snd.tendsto (k, t)).eventually
      ((continuous_const.mul continuous_abs).isOpen_preimage _ isOpen_Ioi |>.mem_nhds
        (show 2 * |t| ∈ Ioi y from hy2))
    filter_upwards [h1, h2] with z hz1 hz2 hzS
    have h3 := (mem_steinerProd.1 hzS).2
    have : (volume (Prod.mk z.1 ⁻¹' N)).toReal < y := ENNReal.toReal_lt_of_lt_ofReal hz1
    exact absurd (h3.trans_lt this) (not_lt.2 (le_of_lt hz2))

/-- The Steiner symmetrization of a compact set is compact. -/
lemma isCompact_steinerProd [T2Space α] {N : Set (α × ℝ)} (hN : IsCompact N) :
    IsCompact (steinerProd N) := by
  set m := (volume (Prod.snd '' N)).toReal / 2
  refine ((hN.image continuous_fst).prod (isCompact_Icc (a := -m) (b := m))).of_isClosed_subset
    (isClosed_steinerProd hN) fun ⟨k, t⟩ hz => ?_
  obtain ⟨⟨s, hs⟩, ht⟩ := mem_steinerProd.1 hz
  refine ⟨⟨(k, s), hs, rfl⟩, ?_⟩
  have hsub : Prod.mk k ⁻¹' N ⊆ Prod.snd '' N := fun u hu => ⟨(k, u), hu, rfl⟩
  have hle := ENNReal.toReal_mono ((hN.image continuous_snd).measure_lt_top (μ := volume)).ne
    (measure_mono hsub)
  rw [mem_Icc, ← abs_le]
  change |t| ≤ (volume (Prod.snd '' N)).toReal / 2
  linarith

omit [TopologicalSpace α] in
/-- Steiner symmetrization keeps a set nonempty. -/
lemma steinerProd_nonempty {N : Set (α × ℝ)} (hN : N.Nonempty) : (steinerProd N).Nonempty := by
  obtain ⟨⟨k, s⟩, hz⟩ := hN
  exact ⟨(k, 0), mem_steinerProd.2 ⟨⟨s, hz⟩, by simp⟩⟩

omit [TopologicalSpace α] in
lemma preimage_steinerProd (N : Set (α × ℝ)) (k : α) :
    Prod.mk k ⁻¹' steinerProd N = symmIcc (Prod.mk k ⁻¹' N) := rfl

end Product

/-! ## C. Steiner symmetrization and the Riesz functional -/

section Functional

variable {α : Type*} [NormedAddCommGroup α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α] {ν : Measure α} [SFinite ν]

/-- Fubini for the Riesz set functional on `α × ℝ`: it is the integral of the
one-dimensional functional of sections. -/
lemma rieszSet_prod_eq {A B C : Set (α × ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) :
    rieszSet (ν.prod volume) A B C = ∫⁻ k, ∫⁻ k', rieszSet volume (Prod.mk k ⁻¹' A)
      (Prod.mk (k - k') ⁻¹' B) (Prod.mk k' ⁻¹' C) ∂ν ∂ν := by
  set f : α × ℝ → α × ℝ → ℝ≥0∞ := fun x y =>
    A.indicator 1 x * (B.indicator 1 (x - y) * C.indicator 1 y)
  have hf : Measurable (Function.uncurry f) :=
    ((measurable_const.indicator hA).comp measurable_fst).mul
      (((measurable_const.indicator hB).comp (measurable_fst.sub measurable_snd)).mul
        ((measurable_const.indicator hC).comp measurable_snd))
  rw [rieszSet_eq_lintegral hA hB hC]
  change ∫⁻ x, ∫⁻ y, f x y ∂(ν.prod volume) ∂(ν.prod volume) = _
  rw [lintegral_prod (fun x => ∫⁻ y, f x y ∂(ν.prod volume))
    hf.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun k => ?_
  have hG : Measurable (Function.uncurry fun (s : ℝ) (k' : α) => ∫⁻ t, f (k, s) (k', t)) :=
    (hf.comp ((measurable_const.prodMk measurable_fst.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd))).lintegral_prod_right'
  calc ∫⁻ s, ∫⁻ y, f (k, s) y ∂(ν.prod volume)
      = ∫⁻ s, ∫⁻ k', ∫⁻ t, f (k, s) (k', t) ∂volume ∂ν ∂volume := lintegral_congr fun s =>
        lintegral_prod _ (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable
    _ = ∫⁻ k', ∫⁻ s, ∫⁻ t, f (k, s) (k', t) ∂volume ∂volume ∂ν :=
        lintegral_lintegral_swap hG.aemeasurable
    _ = _ := by
        refine lintegral_congr fun k' => ?_
        rw [rieszSet_eq_lintegral (measurable_prodMk_left hA) (measurable_prodMk_left hB)
          (measurable_prodMk_left hC)]
        rfl

variable [T2Space α]

omit [SecondCountableTopology α] [SFinite ν] in
/-- Steiner symmetrization preserves the measure of a compact set. -/
lemma measure_steinerProd {N : Set (α × ℝ)} (hN : IsCompact N) :
    (ν.prod volume) (steinerProd N) = (ν.prod volume) N := by
  rw [Measure.prod_apply (isClosed_steinerProd hN).measurableSet,
    Measure.prod_apply hN.measurableSet]
  exact lintegral_congr fun k => volume_symmIcc (isCompact_slice hN k).measure_lt_top.ne

/-- Steiner symmetrization does not decrease the Riesz set functional of compact sets. -/
lemma rieszSet_le_steinerProd {A B C : Set (α × ℝ)} (hA : IsCompact A) (hB : IsCompact B)
    (hC : IsCompact C) :
    rieszSet (ν.prod volume) A B C ≤
      rieszSet (ν.prod volume) (steinerProd A) (steinerProd B) (steinerProd C) := by
  rw [rieszSet_prod_eq hA.measurableSet hB.measurableSet hC.measurableSet,
    rieszSet_prod_eq (isClosed_steinerProd hA).measurableSet
      (isClosed_steinerProd hB).measurableSet (isClosed_steinerProd hC).measurableSet]
  exact lintegral_mono fun k => lintegral_mono fun k' =>
    rieszSet_le_symmIcc (isCompact_slice hA k) (isCompact_slice hB _) (isCompact_slice hC k')

end Functional

end Rearrangement
