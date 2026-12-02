/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.Mathematics.Variational.SymmetricRearrangement

/-!
# The Riesz rearrangement inequality: reduction to sets

The three-function Riesz functional is a superposition of its values on superlevel sets.

## i. Overview

For nonnegative `f, g, h` the Riesz functional
`R(f, g, h) = ∫∫ f(x) g(x - y) h(y) dx dy` is the triple layer-cake integral over levels
`s, t, u > 0` of the set functional
`I(A, B, C) = ∫_A μ {y ∈ C | x - y ∈ B} dx` evaluated on the superlevel sets
`{f > s}, {g > t}, {h > u}`. Hence any inequality between set functionals that holds level by
level passes to the Riesz functionals. In particular the Riesz rearrangement inequality
`R(f, g, h) ≤ R(f*, g*, h*)` follows from its version for sets, `I(A, B, C) ≤ I(A*, B*, C*)`
with `A*` the centered ball of the same measure as `A`. The set version is taken here as the
hypothesis `RieszSetInequality`.

## ii. Key results

- `lintegral_ofReal_mul_eq` : the layer-cake formula against a weight.
- `riesz_eq_layercake` : the Riesz functional as a triple layer-cake integral of set
  functionals.
- `riesz_le_of_rieszSet_le` : level-by-level comparison of set functionals passes to the
  Riesz functionals.
- `riesz_le_symmRearrange` : the Riesz rearrangement inequality from its version for sets.

## iii. Table of contents

- A. Layer cake against a weight
- B. The Riesz functional
- C. Reduction to sets
- D. Rearranged superlevel sets

## iv. References

- F. Riesz, *Sur une inégalité intégrale*, J. London Math. Soc. 5 (1930), 162–168.
- E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS (2001), Thm. 3.7.
-/

@[expose] public noncomputable section

namespace Rearrangement

open MeasureTheory Set Metric
open scoped ENNReal

/-! ## A. Layer cake against a weight -/

/-- The layer-cake formula against a measurable weight `Φ`:
`∫ f Φ = ∫_{s > 0} ∫_{f > s} Φ`. -/
lemma lintegral_ofReal_mul_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ}
    (hf : 0 ≤ f) (hfm : Measurable f) {Φ : α → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ x, ENNReal.ofReal (f x) * Φ x ∂μ = ∫⁻ s in Ioi 0, ∫⁻ x in {x | s < f x}, Φ x ∂μ := by
  calc ∫⁻ x, ENNReal.ofReal (f x) * Φ x ∂μ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ.withDensity Φ := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hΦ
          (g := fun x => ENNReal.ofReal (f x)) (ENNReal.measurable_ofReal.comp hfm)]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ s in Ioi 0, (μ.withDensity Φ) {x | s < f x} :=
        lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall hf) hfm.aemeasurable
    _ = ∫⁻ s in Ioi 0, ∫⁻ x in {x | s < f x}, Φ x ∂μ :=
        lintegral_congr fun s => withDensity_apply _ (measurableSet_lt measurable_const hfm)

/-! ## B. The Riesz functional -/

variable {E : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableSub₂ E]

/-- The Riesz functional of three sets: `I(A, B, C) = ∫_A μ {y ∈ C | x - y ∈ B} dx`. -/
def rieszSet (μ : Measure E) (A B C : Set E) : ℝ≥0∞ :=
  ∫⁻ x in A, μ ({y | x - y ∈ B} ∩ C) ∂μ

/-- The Riesz functional `R(f, g, h) = ∫∫ f(x) g(x - y) h(y) dx dy`. -/
def riesz (μ : Measure E) (f g h : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (f x) * ∫⁻ y, ENNReal.ofReal (g (x - y)) * ENNReal.ofReal (h y) ∂μ ∂μ

/-- The measure of the slice `{y | t < g (x - y), u < h y}` as a function of `(x, t, u)`. -/
def sliceMeasure (μ : Measure E) (g h : E → ℝ) (p : E × ℝ × ℝ) : ℝ≥0∞ :=
  μ ({y | p.2.1 < g (p.1 - y)} ∩ {y | p.2.2 < h y})

/-- The slice measure is jointly measurable in the center and the two levels. -/
lemma measurable_sliceMeasure (μ : Measure E) [SFinite μ] {g h : E → ℝ} (hg : Measurable g)
    (hh : Measurable h) : Measurable (sliceMeasure μ g h) := by
  have hS : MeasurableSet {q : (E × ℝ × ℝ) × E | q.1.2.1 < g (q.1.1 - q.2) ∧ q.1.2.2 < h q.2} :=
    (measurableSet_lt (measurable_fst.snd.fst)
      (hg.comp (measurable_fst.fst.sub measurable_snd))).inter
      (measurableSet_lt measurable_fst.snd.snd (hh.comp measurable_snd))
  exact measurable_measure_prodMk_left hS

/-! ## C. Reduction to sets -/

/-- For fixed `x`, the inner integral is a double layer cake of slice measures. -/
lemma inner_eq_layercake (μ : Measure E) {g h : E → ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hgm : Measurable g) (hhm : Measurable h) (x : E) :
    ∫⁻ y, ENNReal.ofReal (g (x - y)) * ENNReal.ofReal (h y) ∂μ =
      ∫⁻ t in Ioi 0, ∫⁻ u in Ioi 0, sliceMeasure μ g h (x, t, u) :=
  lintegral_mul_eq_lintegral_meas_inter μ (fun y => hg (x - y)) hh
    (hgm.comp (measurable_const.sub measurable_id)) hhm

/-- The Riesz functional as a triple layer-cake integral of set functionals. -/
theorem riesz_eq_layercake (μ : Measure E) [SFinite μ] {f g h : E → ℝ} (hf : 0 ≤ f)
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hfm : Measurable f) (hgm : Measurable g) (hhm : Measurable h) :
    riesz μ f g h = ∫⁻ s in Ioi 0, ∫⁻ t in Ioi 0, ∫⁻ u in Ioi 0,
      rieszSet μ {x | s < f x} {x | t < g x} {x | u < h x} := by
  have hM := measurable_sliceMeasure μ hgm hhm
  -- the inner `u`-integral, as a function of `(x, t)`
  have hK : Measurable fun q : E × ℝ => ∫⁻ u in Ioi 0, sliceMeasure μ g h (q.1, q.2, u) :=
    Measurable.lintegral_prod_right' (f := fun r : (E × ℝ) × ℝ => sliceMeasure μ g h
      (r.1.1, r.1.2, r.2)) (hM.comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.prodMk measurable_snd)))
  have hΦ : Measurable fun x : E => ∫⁻ t in Ioi 0, ∫⁻ u in Ioi 0, sliceMeasure μ g h (x, t, u) :=
    Measurable.lintegral_prod_right' (f := fun q : E × ℝ =>
      ∫⁻ u in Ioi 0, sliceMeasure μ g h (q.1, q.2, u)) hK
  unfold riesz
  simp_rw [inner_eq_layercake μ hg hh hgm hhm]
  rw [lintegral_ofReal_mul_eq μ hf hfm hΦ]
  refine lintegral_congr fun s => ?_
  rw [lintegral_lintegral_swap hK.aemeasurable]
  refine lintegral_congr fun t => ?_
  rw [lintegral_lintegral_swap (f := fun x u => sliceMeasure μ g h (x, t, u))
    ((hM.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable)]
  rfl

/-- Level-by-level comparison of set functionals passes to the Riesz functionals. -/
lemma riesz_le_of_rieszSet_le (μ : Measure E) [SFinite μ] {f g h f' g' h' : E → ℝ}
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) (hfm : Measurable f) (hgm : Measurable g)
    (hhm : Measurable h) (hf' : 0 ≤ f') (hg' : 0 ≤ g') (hh' : 0 ≤ h') (hfm' : Measurable f')
    (hgm' : Measurable g') (hhm' : Measurable h')
    (hle : ∀ s t u, 0 < s → 0 < t → 0 < u →
      rieszSet μ {x | s < f x} {x | t < g x} {x | u < h x} ≤
        rieszSet μ {x | s < f' x} {x | t < g' x} {x | u < h' x}) :
    riesz μ f g h ≤ riesz μ f' g' h' := by
  rw [riesz_eq_layercake μ hf hg hh hfm hgm hhm, riesz_eq_layercake μ hf' hg' hh' hfm' hgm' hhm']
  refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  exact setLIntegral_mono' measurableSet_Ioi fun u hu => hle s t u hs ht hu

/-! ## D. Rearranged superlevel sets -/

section Rearranged

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [Nontrivial F] {μ : Measure F} [μ.IsAddHaarMeasure]

/-- The centered ball (up to its boundary) with the same measure as `A`. -/
def symmSet (μ : Measure F) (A : Set F) : Set F := {x | μ (ball (0 : F) ‖x‖) < μ A}

/-- The Riesz rearrangement inequality for sets:
`I(A, B, C) ≤ I(A*, B*, C*)` for all measurable `A, B, C`. -/
def RieszSetInequality (μ : Measure F) : Prop :=
  ∀ A B C : Set F, MeasurableSet A → MeasurableSet B → MeasurableSet C →
    rieszSet μ A B C ≤ rieszSet μ (symmSet μ A) (symmSet μ B) (symmSet μ C)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [BorelSpace F]
  [Nontrivial F] [μ.IsAddHaarMeasure] in
/-- Sets that agree off a point agree almost everywhere for a measure without atoms there. -/
lemma ae_eq_of_sdiff_eq {A A' : Set F} {z : F} (hz : μ {z} = 0) (h : A \ {z} = A' \ {z}) :
    A =ᵐ[μ] A' := by
  refine ae_eq_set.2 ⟨measure_mono_null (fun x hx => ?_) hz, measure_mono_null (fun x hx => ?_) hz⟩
  · by_contra hxz
    have : x ∈ A' \ {z} := h ▸ (⟨hx.1, hxz⟩ : x ∈ A \ {z})
    exact hx.2 this.1
  · by_contra hxz
    have : x ∈ A \ {z} := h.symm ▸ (⟨hx.1, hxz⟩ : x ∈ A' \ {z})
    exact hx.2 this.1

/-- The Riesz set functional only sees its arguments up to the origin. -/
lemma rieszSet_congr {A B C A' B' C' : Set F} (hA : A \ {0} = A' \ {0})
    (hB : B \ {0} = B' \ {0}) (hC : C \ {0} = C' \ {0}) :
    rieszSet μ A B C = rieszSet μ A' B' C' := by
  have hpt : ∀ z : F, μ {z} = 0 := fun z => by
    have := Measure.addHaar_sphere μ z 0
    rwa [sphere_zero] at this
  unfold rieszSet
  rw [setLIntegral_congr (ae_eq_of_sdiff_eq (hpt 0) hA)]
  refine lintegral_congr fun x => measure_congr (Filter.EventuallyEqSet.inter ?_
    (ae_eq_of_sdiff_eq (hpt 0) hC))
  refine ae_eq_of_sdiff_eq (hpt x) ?_
  ext y
  have hyx : y ≠ x ↔ x - y ≠ 0 := ne_comm.trans sub_ne_zero.symm
  have := congrArg (x - y ∈ ·) hB
  simp only [mem_sdiff, mem_singleton_iff, eq_iff_iff] at this
  simp only [mem_sdiff, mem_ofPred_eq, mem_singleton_iff, hyx]
  exact this

/-- The Riesz rearrangement inequality `R(f, g, h) ≤ R(f*, g*, h*)` for nonnegative
measurable functions whose distribution functions are finite somewhere, given its version for
sets. -/
theorem riesz_le_symmRearrange (hR : RieszSetInequality μ) {f g h : F → ℝ} (hf : 0 ≤ f)
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hfm : Measurable f) (hgm : Measurable g) (hhm : Measurable h)
    {a b c : ℝ} (ha : distribution μ f a ≠ ⊤) (hb : distribution μ g b ≠ ⊤)
    (hc : distribution μ h c ≠ ⊤) :
    riesz μ f g h ≤ riesz μ (symmRearrange μ f) (symmRearrange μ g) (symmRearrange μ h) := by
  refine riesz_le_of_rieszSet_le μ hf hg hh hfm hgm hhm (symmRearrange_nonneg hf)
    (symmRearrange_nonneg hg) (symmRearrange_nonneg hh) (measurable_symmRearrange hfm ha)
    (measurable_symmRearrange hgm hb) (measurable_symmRearrange hhm hc) fun s t u _ _ _ => ?_
  rw [rieszSet_congr (setOf_lt_symmRearrange_sdiff hfm ha s)
    (setOf_lt_symmRearrange_sdiff hgm hb t) (setOf_lt_symmRearrange_sdiff hhm hc u)]
  exact hR _ _ _ (measurableSet_lt measurable_const hfm) (measurableSet_lt measurable_const hgm)
    (measurableSet_lt measurable_const hhm)

end Rearranged

end Rearrangement
