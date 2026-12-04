/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import PhyslibAlpha.Mathematics.MeasureTheory.PhaseEvolution

/-!
# Fourier translations on L²

Inverse Fourier transformation takes a frequency translation to multiplication by a phase.

## i. Overview

The identity for the Fourier integral extends from Schwartz functions to Hilbert-valued L²
by density and the continuity of translations, phase multiplication and the Fourier transform.

## ii. Key results

- `MeasureTheory.L2.fourierInv_translate` gives the operator identity on all L² inputs.

## iii. Table of contents

- A. Translations and the inverse transform

## iv. References

None.
-/

public noncomputable section

namespace MeasureTheory.L2

open FourierTransform SchwartzMap
open scoped FourierTransform RealInnerProductSpace

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-! ## A. Translations and the inverse transform -/

/-- Pullback by right translation on the frequency space. -/
def translate (q : V) : Lp E 2 (volume : Measure V) →ₗᵢ[ℂ] Lp E 2 (volume : Measure V) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_right volume q)

omit [CompleteSpace E] in
lemma translate_apply_ae (q : V) (f : Lp E 2 (volume : Measure V)) :
    ⇑(translate q f) =ᵐ[volume] fun x => f (x + q) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume q)

/-- The angular phase of a translation by a vector expressed in Fourier cycles. -/
def translationPhase (q x : V) : ℝ := 2 * Real.pi * inner ℝ q x

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma translationPhase_apply (q x : V) : translationPhase q x = 2 * Real.pi * inner ℝ q x := by rfl

omit [FiniteDimensional ℝ V] in
lemma measurable_translationPhase (q : V) : Measurable (translationPhase q) := by
  unfold translationPhase
  fun_prop

omit [CompleteSpace E] in
/-- Translating the `L²` class of a Schwartz function is the class of the translated Schwartz
function. -/
lemma schwartz_translate_toLp (q : V) (f : 𝓢(V, E)) :
    translate q (f.toLp 2) = (f.compSubConstCLM ℂ (-q)).toLp 2 := by
  apply Lp.ext
  filter_upwards [translate_apply_ae q (f.toLp 2),
    (f.coeFn_toLp 2).comp_tendsto
      (measurePreserving_add_right volume q).quasiMeasurePreserving.tendsto_ae,
    (f.compSubConstCLM ℂ (-q)).coeFn_toLp 2] with x h₁ h₂ h₃
  simpa [h₁, h₃] using h₂

omit [CompleteSpace E] in
private lemma fourierInv_schwartz_translate (q : V) (f : 𝓢(V, E)) (x : V) :
    𝓕⁻ (f.compSubConstCLM ℂ (-q)) x =
      Complex.exp (-Complex.I * (translationPhase q x : ℝ)) • 𝓕⁻ f x := by
  have he := congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar (volume : Measure V) (-innerₗ V) (f : V → E) q) x
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe]
  change VectorFourier.fourierIntegral _ _ _ _ x = _ • VectorFourier.fourierIntegral _ _ _ _ x
  convert he using 1
  · congr 2
    ext u
    simp
  · simp only [Circle.smul_def, LinearMap.neg_apply,
      show (innerₗ V q) x = inner ℝ q x from rfl,
      Real.fourierChar_apply, translationPhase]
    congr 2
    push_cast
    ring

/-- The inverse Fourier transform turns frequency translation into modulation, with
the Fourier normalization of mathlib. -/
lemma fourierInv_translate (q : V) (f : Lp E 2 (volume : Measure V)) :
    𝓕⁻ (translate q f) = phaseMul volume (measurable_translationPhase q) 1 (𝓕⁻ f) := by
  apply DenseRange.induction_on (p := fun f : Lp E 2 (volume : Measure V) =>
    𝓕⁻ (translate q f) = phaseMul volume (measurable_translationPhase q) 1 (𝓕⁻ f))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
  · exact isClosed_eq ((Lp.fourierTransformₗᵢ V E).symm.continuous.comp (translate q).continuous)
      ((phaseMul volume (measurable_translationPhase q) 1).continuous.comp
        (Lp.fourierTransformₗᵢ V E).symm.continuous)
  intro g
  change 𝓕⁻ (translate q (g.toLp 2)) = phaseMul _ _ _ (𝓕⁻ (g.toLp 2))
  rw [schwartz_translate_toLp, g.toLp_fourierInv_eq, SchwartzMap.toLp_fourierInv_eq]
  apply Lp.ext
  filter_upwards [(𝓕⁻ (g.compSubConstCLM ℂ (-q))).coeFn_toLp 2, (𝓕⁻ g).coeFn_toLp 2,
    phaseMul_apply_ae (measurable_translationPhase q) 1 ((𝓕⁻ g).toLp 2)] with x hl hg hr
  rw [hl, hr, hg, fourierInv_schwartz_translate]
  simp

end MeasureTheory.L2
