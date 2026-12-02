/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# The Hardy–Littlewood rearrangement inequality

Pairing two functions is maximized when their superlevel sets are nested, as for
symmetric decreasing rearrangements.

## i. Overview

The layer-cake representation writes `∫ f g` as the double integral over levels `s, t` of
the measure of `{f > s} ∩ {g > t}`. That measure is at most the smaller of the two measures,
with equality when the two superlevel sets are nested. Hence replacing `f` and `g` by
equimeasurable functions whose superlevel sets are mutually nested can only increase the
pairing. Radially nonincreasing functions on a normed space have this property, since all
their superlevel sets are centered balls. This is the two-function case of the Riesz
rearrangement inequality and the basic step in proving that ground states of
translation-invariant problems with attractive interactions can be taken symmetric
decreasing.

## ii. Key results

- `lintegral_mul_eq_lintegral_meas_inter` : the layer-cake formula for a product.
- `HasNestedLevels` : superlevel sets that are nested as seen by the measure.
- `lintegral_mul_le_of_nested` : the Hardy–Littlewood inequality for nested superlevel sets.
- `IsRadialNonincreasing` : functions of the norm that decrease outward.
- `IsRadialNonincreasing.lintegral_mul_le` : the Hardy–Littlewood inequality for
  equimeasurable radially nonincreasing replacements.

## iii. Table of contents

- A. Layer cake for products
- B. Nested superlevel sets
- C. Radially nonincreasing functions

## iv. References

- E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS (2001), Thm. 3.4.
- G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press
  (1934), Ch. X.
-/

@[expose] public noncomputable section

namespace Rearrangement

open MeasureTheory Set ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-! ## A. Layer cake for products -/

/-- The layer-cake formula for a product of two nonnegative measurable functions. -/
lemma lintegral_mul_eq_lintegral_meas_inter (μ : Measure α) {f g : α → ℝ} (hf : 0 ≤ f)
    (hg : 0 ≤ g) (hfm : Measurable f) (hgm : Measurable g) :
    ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x) ∂μ =
      ∫⁻ s in Ioi 0, ∫⁻ t in Ioi 0, μ ({x | s < f x} ∩ {x | t < g x}) := by
  have hg' : Measurable fun x => ENNReal.ofReal (g x) := ENNReal.measurable_ofReal.comp hgm
  calc ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x) ∂μ
      = ∫⁻ x, ENNReal.ofReal (f x) ∂μ.withDensity fun x => ENNReal.ofReal (g x) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hg'
          (g := fun x => ENNReal.ofReal (f x)) (ENNReal.measurable_ofReal.comp hfm)]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ s in Ioi 0, (μ.withDensity fun x => ENNReal.ofReal (g x)) {x | s < f x} :=
        lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall hf) hfm.aemeasurable
    _ = ∫⁻ s in Ioi 0, ∫⁻ x in {x | s < f x}, ENNReal.ofReal (g x) ∂μ := by
        refine lintegral_congr fun s => ?_
        exact withDensity_apply _ (measurableSet_lt measurable_const hfm)
    _ = ∫⁻ s in Ioi 0, ∫⁻ t in Ioi 0, μ ({x | s < f x} ∩ {x | t < g x}) := by
        refine lintegral_congr fun s => ?_
        rw [lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall hg) hgm.aemeasurable]
        refine lintegral_congr fun t => ?_
        rw [Measure.restrict_apply (measurableSet_lt measurable_const hgm), inter_comm]

/-! ## B. Nested superlevel sets -/

/-- Two functions have nested superlevel sets as seen by `μ`: every superlevel set of one
meets every superlevel set of the other in the smaller of the two measures. -/
def HasNestedLevels (μ : Measure α) (f g : α → ℝ) : Prop :=
  ∀ s t, μ ({x | s < f x} ∩ {x | t < g x}) = min (μ {x | s < f x}) (μ {x | t < g x})

/-- For nested sets the measure of the intersection is the smaller of the two measures. -/
lemma measure_inter_eq_min_of_nested {A B : Set α} (h : A ⊆ B ∨ B ⊆ A) :
    μ (A ∩ B) = min (μ A) (μ B) := by
  rcases h with h | h
  · rw [inter_eq_left.2 h, min_eq_left (measure_mono h)]
  · rw [inter_eq_right.2 h, min_eq_right (measure_mono h)]

/-- Nesting outside a null set is enough. -/
lemma measure_inter_eq_min_of_nested_diff {A B N : Set α} (hN : μ N = 0)
    (h : A \ N ⊆ B \ N ∨ B \ N ⊆ A \ N) : μ (A ∩ B) = min (μ A) (μ B) := by
  have hAB : (A ∩ B) \ N = (A \ N) ∩ (B \ N) := by ext; simp; tauto
  rw [← measure_sdiff_null (s := A ∩ B) hN, hAB, measure_inter_eq_min_of_nested h,
    measure_sdiff_null hN, measure_sdiff_null hN]

/-- The Hardy–Littlewood inequality: replacing `f` and `g` by equimeasurable functions `f'`
and `g'` with nested superlevel sets does not decrease `∫ f g`. -/
theorem lintegral_mul_le_of_nested {f g f' g' : α → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (hf' : 0 ≤ f')
    (hg' : 0 ≤ g') (hfm : Measurable f) (hgm : Measurable g) (hfm' : Measurable f')
    (hgm' : Measurable g') (hff' : ∀ s, μ {x | s < f x} = μ {x | s < f' x})
    (hgg' : ∀ t, μ {x | t < g x} = μ {x | t < g' x}) (hnest : HasNestedLevels μ f' g') :
    ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (f' x) * ENNReal.ofReal (g' x) ∂μ := by
  rw [lintegral_mul_eq_lintegral_meas_inter μ hf hg hfm hgm,
    lintegral_mul_eq_lintegral_meas_inter μ hf' hg' hfm' hgm']
  refine lintegral_mono fun s => lintegral_mono fun t => ?_
  rw [hnest s t, ← hff', ← hgg']
  exact le_min (measure_mono inter_subset_left) (measure_mono inter_subset_right)

/-! ## C. Radially nonincreasing functions -/

/-- A function of the norm that is nonincreasing in the norm away from the origin. -/
def IsRadialNonincreasing {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) : Prop :=
  ∃ φ : ℝ → ℝ, AntitoneOn φ (Ioi 0) ∧ ∀ x, x ≠ 0 → f x = φ ‖x‖

/-- Away from the origin, the superlevel sets of two radially nonincreasing functions are
nested, being centered balls with the origin removed. -/
lemma IsRadialNonincreasing.diff_nested {E : Type*} [NormedAddCommGroup E] {f g : E → ℝ}
    (hf : IsRadialNonincreasing f) (hg : IsRadialNonincreasing g) (s t : ℝ) :
    {x | s < f x} \ {0} ⊆ {x | t < g x} \ {0} ∨ {x | t < g x} \ {0} ⊆ {x | s < f x} \ {0} := by
  obtain ⟨φ, hφ, hfφ⟩ := hf
  obtain ⟨ψ, hψ, hgψ⟩ := hg
  by_contra h
  simp only [not_or, not_subset, mem_sdiff, mem_ofPred_eq, mem_singleton_iff, not_and,
    not_not] at h
  obtain ⟨⟨x, ⟨hx₁, hx0⟩, hx₂⟩, ⟨y, ⟨hy₁, hy0⟩, hy₂⟩⟩ := h
  have hx₂ := not_lt.1 fun h => hx0 (hx₂ h)
  have hy₂ := not_lt.1 fun h => hy0 (hy₂ h)
  rw [hfφ x hx0] at hx₁
  rw [hgψ y hy0] at hy₁
  rw [hfφ y hy0] at hy₂
  rw [hgψ x hx0] at hx₂
  have hx : ‖x‖ ∈ Ioi (0 : ℝ) := norm_pos_iff.2 hx0
  have hy : ‖y‖ ∈ Ioi (0 : ℝ) := norm_pos_iff.2 hy0
  rcases le_total ‖x‖ ‖y‖ with hxy | hxy
  · exact absurd (hy₁.trans_le (hψ hx hy hxy)) (not_lt.2 hx₂)
  · exact absurd (hx₁.trans_le (hφ hy hx hxy)) (not_lt.2 hy₂)

/-- Radially nonincreasing functions have nested levels for any measure without an atom at the
origin. -/
lemma IsRadialNonincreasing.hasNestedLevels {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} (h0 : μ {0} = 0) {f g : E → ℝ}
    (hf : IsRadialNonincreasing f) (hg : IsRadialNonincreasing g) : HasNestedLevels μ f g :=
  fun s t => measure_inter_eq_min_of_nested_diff h0 (hf.diff_nested hg s t)

/-- The Hardy–Littlewood inequality for symmetric decreasing rearrangements: if `f'` and
`g'` are radially nonincreasing and equimeasurable with `f` and `g`, then
`∫ f g ≤ ∫ f' g'`. -/
theorem IsRadialNonincreasing.lintegral_mul_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} (h0 : μ {0} = 0) {f g f' g' : E → ℝ} (hf : 0 ≤ f)
    (hg : 0 ≤ g) (hf' : 0 ≤ f') (hg' : 0 ≤ g') (hfm : Measurable f) (hgm : Measurable g)
    (hfm' : Measurable f') (hgm' : Measurable g') (hff' : ∀ s, μ {x | s < f x} = μ {x | s < f' x})
    (hgg' : ∀ t, μ {x | t < g x} = μ {x | t < g' x}) (hfr : IsRadialNonincreasing f')
    (hgr : IsRadialNonincreasing g') :
    ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (f' x) * ENNReal.ofReal (g' x) ∂μ :=
  lintegral_mul_le_of_nested hf hg hf' hg' hfm hgm hfm' hgm' hff' hgg'
    (hfr.hasNestedLevels h0 hgr)

end Rearrangement
