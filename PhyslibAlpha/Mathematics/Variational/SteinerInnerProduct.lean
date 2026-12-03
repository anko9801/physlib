/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.Mathematics.Variational.SteinerSymmetrization

/-!
# Steiner symmetrization in a Euclidean space

Steiner symmetrization of a compact subset of a finite-dimensional real inner product space in
the direction of a unit vector `e`.

## i. Overview

Writing `F = e^⊥ × ℝ` through `(k, t) ↦ k + t e`, the Steiner symmetrization in the direction
`e` is the Steiner symmetrization on the product `e^⊥ × ℝ`. It keeps compact sets compact and
nonempty, keeps a set inside a closed ball centered at the origin, and commutes with closed
thickenings up to an inclusion. Any Haar measure on `F` is a multiple of the image of the
product Haar measure, so Steiner symmetrization preserves the measure of compact sets and does
not decrease the Riesz set functional.

The key geometric fact for the convergence to balls is `not_mem_steiner`: a point of the sphere
of radius `r` is not in the symmetrization of a closed subset `N` of the closed ball of radius
`r` as soon as the line through it in the direction `e` meets the ball outside `N`.

## ii. Key results

- `lineEquiv` : the decomposition `e^⊥ × ℝ ≃ F`.
- `steiner` : Steiner symmetrization in the direction `e`.
- `isCompact_steiner`, `steiner_subset_closedBall`, `cthickening_steiner_subset` : geometry.
- `not_mem_steiner` : points of the sphere that Steiner symmetrization removes.
- `measure_steiner`, `rieszSet_le_steiner` : measure and Riesz functional.

## iii. Table of contents

- A. Coordinates along a direction
- B. Steiner symmetrization in a direction
- C. Measure and the Riesz functional

## iv. References

- E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS (2001), Sec. 3.7–3.9.
-/

@[expose] public noncomputable section

namespace Rearrangement

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {e : F}

/-! ## A. Coordinates along a direction -/

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
lemma ne_zero_of_norm_eq_one (he : ‖e‖ = 1) : e ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero)

/-- The decomposition `e^⊥ × ℝ ≃ F`, `(k, t) ↦ k + t e`. -/
def lineEquiv (e : F) (he : ‖e‖ = 1) : ((ℝ ∙ e)ᗮ × ℝ) ≃L[ℝ] F :=
  (((LinearEquiv.refl ℝ (ℝ ∙ e)ᗮ).prodCongr
    (LinearEquiv.toSpanNonzeroSingleton ℝ F e (ne_zero_of_norm_eq_one he))).trans
    (Submodule.prodEquivOfIsCompl _ _ (ℝ ∙ e).isCompl_orthogonal.symm)).toContinuousLinearEquiv

lemma lineEquiv_apply (he : ‖e‖ = 1) (k : (ℝ ∙ e)ᗮ) (t : ℝ) :
    lineEquiv e he (k, t) = k + t • e := rfl

lemma norm_sq_lineEquiv (he : ‖e‖ = 1) (k : (ℝ ∙ e)ᗮ) (t : ℝ) :
    ‖lineEquiv e he (k, t)‖ ^ 2 = ‖k‖ ^ 2 + t ^ 2 := by
  have hk : ⟪(k : F), e⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 k.2
  rw [lineEquiv_apply, norm_add_sq_real, inner_smul_right, hk, norm_smul, he,
    Real.norm_eq_abs, mul_one, sq_abs, Submodule.norm_coe]
  ring

lemma lineEquiv_add_smul (he : ‖e‖ = 1) (k : (ℝ ∙ e)ᗮ) (t s : ℝ) :
    lineEquiv e he (k, t) + s • e = lineEquiv e he (k, t + s) := by
  rw [lineEquiv_apply, lineEquiv_apply, add_smul, add_assoc]

/-- Comparing norms on a line in the direction `e` compares the last coordinates. -/
lemma abs_le_abs_of_norm_le (he : ‖e‖ = 1) {k : (ℝ ∙ e)ᗮ} {u t : ℝ}
    (h : ‖lineEquiv e he (k, u)‖ ≤ ‖lineEquiv e he (k, t)‖) : |u| ≤ |t| := by
  have := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sq_lineEquiv, norm_sq_lineEquiv] at this
  exact sq_le_sq.1 (by linarith)

/-! ## B. Steiner symmetrization in a direction -/

/-- Steiner symmetrization in the direction of a unit vector `e`. -/
def steiner (e : F) (he : ‖e‖ = 1) (N : Set F) : Set F :=
  lineEquiv e he '' steinerProd (lineEquiv e he ⁻¹' N)

lemma mem_steiner (he : ‖e‖ = 1) {N : Set F} {k : (ℝ ∙ e)ᗮ} {t : ℝ} :
    lineEquiv e he (k, t) ∈ steiner e he N ↔
      t ∈ symmIcc (Prod.mk k ⁻¹' (lineEquiv e he ⁻¹' N)) :=
  (lineEquiv e he).injective.mem_set_image

lemma isCompact_steiner (he : ‖e‖ = 1) {N : Set F} (hN : IsCompact N) :
    IsCompact (steiner e he N) :=
  (isCompact_steinerProd ((lineEquiv e he).toHomeomorph.isCompact_preimage.2 hN)).image
    (lineEquiv e he).continuous

lemma steiner_nonempty (he : ‖e‖ = 1) {N : Set F} (hN : N.Nonempty) :
    (steiner e he N).Nonempty :=
  (steinerProd_nonempty (hN.preimage (lineEquiv e he).surjective)).image _

/-- Steiner symmetrization keeps a set inside a closed ball centered at the origin. -/
lemma steiner_subset_closedBall (he : ‖e‖ = 1) {N : Set F} {r : ℝ}
    (hN : N ⊆ closedBall 0 r) : steiner e he N ⊆ closedBall 0 r := by
  rintro _ ⟨⟨k, t⟩, hz, rfl⟩
  obtain ⟨⟨s, hs⟩, ht⟩ := mem_steinerProd.1 hz
  have hbd : ∀ u ∈ Prod.mk k ⁻¹' (lineEquiv e he ⁻¹' N), ‖k‖ ^ 2 + u ^ 2 ≤ r ^ 2 := by
    intro u hu
    have h1 := mem_closedBall_zero_iff.1 (hN hu)
    rw [← norm_sq_lineEquiv he]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hr : 0 ≤ r ^ 2 - ‖k‖ ^ 2 := by linarith [hbd s hs, sq_nonneg s]
  have hsub : Prod.mk k ⁻¹' (lineEquiv e he ⁻¹' N) ⊆
      Icc (-√(r ^ 2 - ‖k‖ ^ 2)) √(r ^ 2 - ‖k‖ ^ 2) := fun u hu =>
    abs_le.1 (Real.abs_le_sqrt (by linarith [hbd u hu]))
  have hle := ENNReal.toReal_mono (by simp) (measure_mono (μ := volume) hsub)
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [Real.sqrt_nonneg (r ^ 2 - ‖k‖ ^ 2)])]
    at hle
  have hts : t ^ 2 ≤ r ^ 2 - ‖k‖ ^ 2 := by
    rw [← Real.sq_sqrt hr, sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith
  have hr0 : 0 ≤ r := by
    have := hN hs
    exact nonneg_of_mem_closedBall this
  rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) hr0, norm_sq_lineEquiv]
  linarith

/-- A point `x` of the sphere of radius `r` is not in the Steiner symmetrization of a closed
subset `N` of the closed ball of radius `r` if the line through `x` in the direction `e` meets
the closed ball outside `N`. -/
lemma not_mem_steiner (he : ‖e‖ = 1) {N : Set F} {r : ℝ} (hN : IsClosed N)
    (hNr : N ⊆ closedBall 0 r) {x y : F} (hx : ‖x‖ = r) (hy : ‖y‖ ≤ r) (hyN : y ∉ N) (s : ℝ)
    (hxy : y = x + s • e) : x ∉ steiner e he N := by
  obtain ⟨⟨k, t⟩, rfl⟩ := (lineEquiv e he).surjective x
  rw [lineEquiv_add_smul] at hxy
  subst hxy
  rw [mem_steiner]
  have hX : IsClosed (Prod.mk k ⁻¹' (lineEquiv e he ⁻¹' N)) :=
    (hN.preimage (lineEquiv e he).continuous).preimage (continuous_const.prodMk continuous_id)
  refine not_mem_symmIcc_of_not_mem hX (fun u hu => ?_) (abs_le.1 ?_) hyN rfl
  · exact abs_le.1 (abs_le_abs_of_norm_le he
      ((mem_closedBall_zero_iff.1 (hNr hu)).trans hx.ge))
  · exact abs_le_abs_of_norm_le he (hy.trans hx.ge)

/-- Fattening the slice of a set at `k` by `ρ` lands in the slice of its closed
`ε`-thickening at `k'` when `‖k' - k‖² + ρ² ≤ ε²`. -/
lemma thicken_slice_subset (he : ‖e‖ = 1) {N : Set F} {ε ρ : ℝ} {k k' : (ℝ ∙ e)ᗮ}
    (hρ : ‖k' - k‖ ^ 2 + ρ ^ 2 ≤ ε ^ 2) (hε : 0 ≤ ε) :
    {u | ∃ v ∈ Prod.mk k ⁻¹' (lineEquiv e he ⁻¹' N), |u - v| ≤ ρ} ⊆
      Prod.mk k' ⁻¹' (lineEquiv e he ⁻¹' cthickening ε N) := by
  rintro u ⟨v, hv, huv⟩
  refine mem_cthickening_of_dist_le _ _ ε N hv ?_
  rw [dist_eq_norm, ← map_sub, Prod.mk_sub_mk, ← sq_le_sq₀ (norm_nonneg _) hε,
    norm_sq_lineEquiv]
  have : (u - v) ^ 2 ≤ ρ ^ 2 := by
    rw [sq_le_sq]
    exact huv.trans (le_abs_self ρ)
  linarith

/-- The closed thickening of a Steiner symmetrization lies in the Steiner symmetrization of the
closed thickening. -/
lemma cthickening_steiner_subset (he : ‖e‖ = 1) {N : Set F} (hN : IsCompact N) {ε : ℝ}
    (hε : 0 ≤ ε) : cthickening ε (steiner e he N) ⊆ steiner e he (cthickening ε N) := by
  intro x' hx'
  rw [(isCompact_steiner he hN).cthickening_eq_biUnion_closedBall hε] at hx'
  obtain ⟨_, ⟨⟨k, t⟩, hz, rfl⟩, hd⟩ := mem_iUnion₂.1 hx'
  obtain ⟨⟨k', t'⟩, rfl⟩ := (lineEquiv e he).surjective x'
  obtain ⟨hne, ht⟩ := mem_steinerProd.1 hz
  have hd' := pow_le_pow_left₀ dist_nonneg (mem_closedBall.1 hd) 2
  rw [dist_eq_norm, ← map_sub, Prod.mk_sub_mk, norm_sq_lineEquiv] at hd'
  set ρ := √(ε ^ 2 - ‖k' - k‖ ^ 2)
  have hρ2 : ρ ^ 2 = ε ^ 2 - ‖k' - k‖ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hρ : |t' - t| ≤ ρ := Real.abs_le_sqrt (by linarith)
  have hX : IsCompact (Prod.mk k ⁻¹' (lineEquiv e he ⁻¹' N)) :=
    isCompact_slice ((lineEquiv e he).toHomeomorph.isCompact_preimage.2 hN) k
  have hY : IsCompact (Prod.mk k' ⁻¹' (lineEquiv e he ⁻¹' cthickening ε N)) := isCompact_slice
    ((lineEquiv e he).toHomeomorph.isCompact_preimage.2 (hN.cthickening (r := ε))) k'
  have hsub := thicken_slice_subset he (N := N) (k := k) (k' := k') (ρ := ρ) (by linarith) hε
  have hle := (volume_add_le_volume_thicken hX hne (Real.sqrt_nonneg _)).trans
    (measure_mono hsub)
  have hle' := ENNReal.toReal_mono hY.measure_lt_top.ne hle
  rw [ENNReal.toReal_add hX.measure_lt_top.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at hle'
  refine (mem_steiner he).2 (mem_symmIcc.2 ⟨?_, ?_⟩)
  · obtain ⟨v, hv⟩ := hne
    exact ⟨v, hsub ⟨v, hv, by rw [sub_self, abs_zero]; exact Real.sqrt_nonneg _⟩⟩
  · have := abs_sub_abs_le_abs_sub t' t
    linarith

/-! ## C. Measure and the Riesz functional -/

section Measure

variable [MeasurableSpace F] [BorelSpace F]

/-- The product Haar measure on `e^⊥ × ℝ`. -/
abbrev lineMeasure (e : F) : Measure ((ℝ ∙ e)ᗮ × ℝ) := Measure.addHaar.prod volume

lemma map_lineEquiv_image (he : ‖e‖ = 1) (X : Set ((ℝ ∙ e)ᗮ × ℝ)) :
    Measure.map (lineEquiv e he) (lineMeasure e) (lineEquiv e he '' X) = lineMeasure e X := by
  set E := (lineEquiv e he).toHomeomorph.toMeasurableEquiv
  have h : (lineEquiv e he : _ → F) = E := rfl
  rw [h, MeasurableEquiv.map_apply, E.injective.preimage_image]

/-- The Riesz functional of the image of the product Haar measure. -/
lemma rieszSet_map_lineEquiv (he : ‖e‖ = 1) (A B C : Set F) :
    rieszSet (Measure.map (lineEquiv e he) (lineMeasure e)) A B C =
      rieszSet (lineMeasure e) (lineEquiv e he ⁻¹' A) (lineEquiv e he ⁻¹' B)
        (lineEquiv e he ⁻¹' C) := by
  set E := (lineEquiv e he).toHomeomorph.toMeasurableEquiv
  have h : (lineEquiv e he : _ → F) = E := rfl
  unfold rieszSet
  conv_lhs => rw [h, E.restrict_map, lintegral_map_equiv]
  refine lintegral_congr fun x => ?_
  rw [E.map_apply]
  congr 1
  ext y
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, ← h, map_sub]

/-- Every Haar measure on `F` is a multiple of the image of the product Haar measure. -/
lemma exists_eq_smul_map (μ : Measure F) [μ.IsAddHaarMeasure] (he : ‖e‖ = 1) :
    ∃ c : NNReal, μ = c • Measure.map (lineEquiv e he) (lineMeasure e) := by
  have := (lineEquiv e he).isAddHaarMeasure_map (lineMeasure e)
  exact ⟨_, Measure.isAddLeftInvariant_eq_smul μ _⟩

variable (μ : Measure F) [μ.IsAddHaarMeasure]

/-- Steiner symmetrization preserves the measure of compact sets. -/
lemma measure_steiner (he : ‖e‖ = 1) {N : Set F} (hN : IsCompact N) :
    μ (steiner e he N) = μ N := by
  obtain ⟨c, hc⟩ := exists_eq_smul_map μ he
  have hN' : IsCompact (lineEquiv e he ⁻¹' N) :=
    (lineEquiv e he).toHomeomorph.isCompact_preimage.2 hN
  rw [hc, smul_apply, smul_apply, steiner, map_lineEquiv_image]
  conv_rhs => rw [← (lineEquiv e he).surjective.image_preimage N, map_lineEquiv_image]
  rw [measure_steinerProd hN']

/-- Steiner symmetrization does not decrease the Riesz functional of compact sets. -/
lemma rieszSet_le_steiner (he : ‖e‖ = 1) {A B C : Set F} (hA : IsCompact A) (hB : IsCompact B)
    (hC : IsCompact C) :
    rieszSet μ A B C ≤ rieszSet μ (steiner e he A) (steiner e he B) (steiner e he C) := by
  obtain ⟨c, hc⟩ := exists_eq_smul_map μ he
  rw [hc, ENNReal.smul_def, rieszSet_smul_measure, rieszSet_smul_measure, rieszSet_map_lineEquiv,
    rieszSet_map_lineEquiv]
  simp only [steiner, (lineEquiv e he).injective.preimage_image]
  exact mul_le_mul_right (rieszSet_le_steinerProd
    ((lineEquiv e he).toHomeomorph.isCompact_preimage.2 hA)
    ((lineEquiv e he).toHomeomorph.isCompact_preimage.2 hB)
    ((lineEquiv e he).toHomeomorph.isCompact_preimage.2 hC)) _

end Measure

end Rearrangement
