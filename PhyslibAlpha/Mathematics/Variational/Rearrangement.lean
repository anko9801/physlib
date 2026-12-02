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

/-- Two functions have mutually nested superlevel sets. -/
def NestedSuperlevel (f g : α → ℝ) : Prop :=
  ∀ s t, {x | s < f x} ⊆ {x | t < g x} ∨ {x | t < g x} ⊆ {x | s < f x}

/-- For nested sets the measure of the intersection is the smaller of the two measures. -/
lemma measure_inter_eq_min_of_nested {A B : Set α} (h : A ⊆ B ∨ B ⊆ A) :
    μ (A ∩ B) = min (μ A) (μ B) := by
  rcases h with h | h
  · rw [inter_eq_left.2 h, min_eq_left (measure_mono h)]
  · rw [inter_eq_right.2 h, min_eq_right (measure_mono h)]

/-- The Hardy–Littlewood inequality: replacing `f` and `g` by equimeasurable functions `f'`
and `g'` with mutually nested superlevel sets does not decrease `∫ f g`. -/
theorem lintegral_mul_le_of_nested {f g f' g' : α → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (hf' : 0 ≤ f')
    (hg' : 0 ≤ g') (hfm : Measurable f) (hgm : Measurable g) (hfm' : Measurable f')
    (hgm' : Measurable g') (hff' : ∀ s, μ {x | s < f x} = μ {x | s < f' x})
    (hgg' : ∀ t, μ {x | t < g x} = μ {x | t < g' x}) (hnest : NestedSuperlevel f' g') :
    ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (f' x) * ENNReal.ofReal (g' x) ∂μ := by
  rw [lintegral_mul_eq_lintegral_meas_inter μ hf hg hfm hgm,
    lintegral_mul_eq_lintegral_meas_inter μ hf' hg' hfm' hgm']
  refine lintegral_mono fun s => lintegral_mono fun t => ?_
  rw [measure_inter_eq_min_of_nested (hnest s t), ← hff', ← hgg']
  exact le_min (measure_mono inter_subset_left) (measure_mono inter_subset_right)

/-! ## C. Radially nonincreasing functions -/

/-- A function of the norm that is nonincreasing in the norm. -/
def IsRadialNonincreasing {E : Type*} [Norm E] (f : E → ℝ) : Prop :=
  ∃ φ : ℝ → ℝ, Antitone φ ∧ ∀ x, f x = φ ‖x‖

/-- Two radially nonincreasing functions have mutually nested superlevel sets, all of which
are centered balls. -/
lemma IsRadialNonincreasing.nestedSuperlevel {E : Type*} [Norm E] {f g : E → ℝ}
    (hf : IsRadialNonincreasing f) (hg : IsRadialNonincreasing g) : NestedSuperlevel f g := by
  obtain ⟨φ, hφ, hfφ⟩ := hf
  obtain ⟨ψ, hψ, hgψ⟩ := hg
  intro s t
  by_contra h
  simp only [not_or, not_subset, mem_ofPred_eq, not_lt, hfφ, hgψ] at h
  obtain ⟨⟨x, hx₁, hx₂⟩, ⟨y, hy₁, hy₂⟩⟩ := h
  rcases le_total ‖x‖ ‖y‖ with hxy | hxy
  · exact absurd (hy₁.trans_le (hψ hxy)) (not_lt.2 hx₂)
  · exact absurd (hx₁.trans_le (hφ hxy)) (not_lt.2 hy₂)

/-- The Hardy–Littlewood inequality for symmetric decreasing rearrangements: if `f'` and
`g'` are radially nonincreasing and equimeasurable with `f` and `g`, then
`∫ f g ≤ ∫ f' g'`. -/
theorem IsRadialNonincreasing.lintegral_mul_le {E : Type*} [Norm E] [MeasurableSpace E]
    {μ : Measure E} {f g f' g' : E → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (hf' : 0 ≤ f') (hg' : 0 ≤ g')
    (hfm : Measurable f) (hgm : Measurable g) (hfm' : Measurable f') (hgm' : Measurable g')
    (hff' : ∀ s, μ {x | s < f x} = μ {x | s < f' x})
    (hgg' : ∀ t, μ {x | t < g x} = μ {x | t < g' x}) (hfr : IsRadialNonincreasing f')
    (hgr : IsRadialNonincreasing g') :
    ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (f' x) * ENNReal.ofReal (g' x) ∂μ :=
  lintegral_mul_le_of_nested hf hg hf' hg' hfm hgm hfm' hgm' hff' hgg'
    (hfr.nestedSuperlevel hgr)

end Rearrangement
