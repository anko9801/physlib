/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.Mathematics.Fourier.L2Translation
public import PhyslibAlpha.Mathematics.Fourier.Plancherel

/-!
# The convolution theorem for products of `L²` functions

For `f, g ∈ L²`, the product `f g` is integrable and its Fourier integral is the convolution of
the `L²` Fourier transforms: `∫ f g e^{-2πi⟪x, ξ⟫} dx = ∫ f̂(η) ĝ(ξ - η) dη` for every `ξ`.

## i. Overview

Conjugation and reflection act on the `L²` Fourier transform by `𝓕(f̄) = conj (𝓕 f)(-·)`. This
holds for Schwartz functions by a direct computation of the Fourier integral, and extends to `L²`
by density. Modulation by `e^{-2πi⟪x, ξ⟫}` becomes translation by `ξ` on the Fourier side
(`MeasureTheory.L2.fourierInv_translate`). The Fourier integral of `f g` at `ξ` is the inner
product of `f̄` with the modulated `g`, and Plancherel's theorem turns it into
`∫ f̂(-η) ĝ(η + ξ) dη`, which is the convolution after the substitution `η ↦ -η`.

## ii. Key results

- `MeasureTheory.L2.fourier_conjL` : `𝓕(f̄) = conj (𝓕 f)(-·)` on `L²`.
- `MeasureTheory.L2.integral_mul_fourierChar` : the convolution theorem for products of `L²`
  functions.

## iii. Table of contents

- A. Conjugation and reflection
- B. The convolution theorem
- C. Integrable functions with square-integrable Fourier transform

## iv. References

* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  (1971), Chapter I.
-/

@[expose] public noncomputable section

namespace MeasureTheory.L2

open FourierTransform SchwartzMap
open scoped FourierTransform RealInnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ## A. Conjugation and reflection -/

/-- Complex conjugation on `L²`. -/
def conjL : Lp ℂ 2 (volume : Measure V) →L[ℝ] Lp ℂ 2 (volume : Measure V) :=
  (Complex.conjCLE.toContinuousLinearMap).compLpL 2 volume

lemma conjL_apply_ae (f : Lp ℂ 2 (volume : Measure V)) :
    ⇑(conjL f) =ᵐ[volume] fun x => conj (f x) :=
  ContinuousLinearMap.coeFn_compLpL _ f

/-- Reflection `f ↦ f(-·)` on `L²`. -/
def reflectL : Lp ℂ 2 (volume : Measure V) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure V) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (Measure.measurePreserving_neg (volume : Measure V))

lemma reflectL_apply_ae (f : Lp ℂ 2 (volume : Measure V)) :
    ⇑(reflectL f) =ᵐ[volume] fun x => f (-x) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg (volume : Measure V))

private lemma fourier_conj_schwartz (g : 𝓢(V, ℂ)) (ξ : V) :
    𝓕 (fun x => conj (g x)) ξ = conj (𝓕 (g : V → ℂ) (-ξ)) := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Circle.smul_def, smul_eq_mul, map_mul, inner_neg_right, neg_neg,
    Real.fourierChar_apply]
  congr 1
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- **Conjugation and the `L²` Fourier transform.** `𝓕(f̄)(ξ) = conj (𝓕 f (-ξ))`. -/
lemma fourier_conjL (f : Lp ℂ 2 (volume : Measure V)) :
    𝓕 (conjL f) = conjL (reflectL (𝓕 f)) := by
  apply DenseRange.induction_on (p := fun f : Lp ℂ 2 (volume : Measure V) =>
    𝓕 (conjL f) = conjL (reflectL (𝓕 f)))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
  · exact isClosed_eq ((Lp.fourierTransformₗᵢ V ℂ).continuous.comp conjL.continuous)
      (conjL.continuous.comp (reflectL.continuous.comp (Lp.fourierTransformₗᵢ V ℂ).continuous))
  intro g
  change 𝓕 (conjL (g.toLp 2)) = conjL (reflectL (𝓕 (g.toLp 2)))
  have h2 : MemLp (fun x => conj (g x)) 2 volume := by
    simpa using (g.memLp 2).continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap
  have h1 : Integrable (fun x => conj (g x)) volume := by
    simpa using Complex.conjCLE.toContinuousLinearMap.integrable_comp g.integrable
  have hc : conjL (g.toLp 2) = h2.toLp _ := by
    apply Lp.ext
    filter_upwards [conjL_apply_ae (g.toLp 2), g.coeFn_toLp 2, h2.coeFn_toLp] with x ha hb hc
    rw [ha, hb, hc]
  rw [hc, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  have hmp := (Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving
  filter_upwards [FourierPlancherel.forward_rep h1 h2, conjL_apply_ae (reflectL ((𝓕 g).toLp 2)),
    reflectL_apply_ae ((𝓕 g).toLp 2), hmp.ae ((𝓕 g).coeFn_toLp 2 (volume : Measure V))] with ξ ha hb hc hd
  rw [ha, hb, hc, hd, fourier_conj_schwartz, SchwartzMap.fourier_coe]

/-! ## B. The convolution theorem -/

/-- **The convolution theorem for `L²` functions.** For `f, g ∈ L²`,
`∫ f g e^{-2πi⟪x, ξ⟫} dx = ∫ f̂(η) ĝ(ξ - η) dη`. -/
theorem integral_mul_fourierChar (f g : Lp ℂ 2 (volume : Measure V)) (ξ : V) :
    ∫ x, f x * g x * (Real.fourierChar (-⟪x, ξ⟫) : ℂ) =
      ∫ η, (𝓕 f : Lp ℂ 2 (volume : Measure V)) η *
        (𝓕 g : Lp ℂ 2 (volume : Measure V)) (ξ - η) := by
  have hM : 𝓕 (phaseMul volume (measurable_translationPhase ξ) 1 g) = translate ξ (𝓕 g) := by
    have := fourierInv_translate ξ (𝓕 g)
    rw [fourierInv_fourier_eq] at this
    rw [← this, fourier_fourierInv_eq]
  have key := Lp.inner_fourier_eq (conjL f) (phaseMul volume (measurable_translationPhase ξ) 1 g)
  rw [hM, fourier_conjL, L2.inner_def, L2.inner_def] at key
  have hL : ∫ x, f x * g x * (Real.fourierChar (-⟪x, ξ⟫) : ℂ) =
      ∫ x, inner ℂ ((conjL f) x) ((phaseMul volume (measurable_translationPhase ξ) 1 g) x) := by
    refine integral_congr_ae ?_
    filter_upwards [conjL_apply_ae f, phaseMul_apply_ae (measurable_translationPhase ξ) 1 g]
      with x h₁ h₂
    rw [RCLike.inner_apply, h₁, h₂, Complex.conj_conj, Real.fourierChar_apply, translationPhase_apply,
      smul_eq_mul, real_inner_comm]
    push_cast
    ring_nf
  have hmp := (Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving
  have hR : ∫ η, inner ℂ ((conjL (reflectL (𝓕 f : Lp ℂ 2 (volume : Measure V)))) η)
      ((translate ξ (𝓕 g : Lp ℂ 2 (volume : Measure V))) η) =
      ∫ η, (𝓕 f : Lp ℂ 2 (volume : Measure V)) (-η) *
        (𝓕 g : Lp ℂ 2 (volume : Measure V)) (η + ξ) := by
    refine integral_congr_ae ?_
    filter_upwards [conjL_apply_ae (reflectL (𝓕 f : Lp ℂ 2 (volume : Measure V))),
      reflectL_apply_ae (𝓕 f : Lp ℂ 2 (volume : Measure V)),
      translate_apply_ae ξ (𝓕 g : Lp ℂ 2 (volume : Measure V))] with η h₁ h₂ h₃
    rw [RCLike.inner_apply, h₁, h₂, h₃, Complex.conj_conj]
    ring
  rw [hL, ← key, hR, ← integral_neg_eq_self]
  simp only [neg_neg]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  simp only [neg_add_eq_sub]

/-- The Fourier integral of a product of `L²` functions is the convolution of their `L²`
Fourier transforms. -/
lemma fourier_mul (f g : Lp ℂ 2 (volume : Measure V)) (ξ : V) :
    𝓕 (fun x => f x * g x) ξ = ∫ η, (𝓕 f : Lp ℂ 2 (volume : Measure V)) η *
      (𝓕 g : Lp ℂ 2 (volume : Measure V)) (ξ - η) := by
  rw [Real.fourier_eq, ← integral_mul_fourierChar]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  ring

/-! ## C. Integrable functions with square-integrable Fourier transform -/

/-- An integrable function whose Fourier integral is a.e. an `L²` function `h` is a.e. the inverse
`L²` Fourier transform of `h`. -/
lemma ae_eq_fourierInv_of_fourier {φ : V → ℂ} (hφ : Integrable φ)
    {h : Lp ℂ 2 (volume : Measure V)} (hh : 𝓕 φ =ᵐ[volume] ⇑h) :
    φ =ᵐ[volume] ⇑(𝓕⁻ h : Lp ℂ 2 (volume : Measure V)) := by
  refine ae_eq_of_integral_contDiff_smul_eq hφ.locallyIntegrable
    ((Lp.memLp (𝓕⁻ h : Lp ℂ 2 (volume : Measure V))).locallyIntegrable (by norm_num))
    fun g hg hgc => ?_
  set G : 𝓢(V, ℂ) := (hgc.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have hG : ∀ x, G x = (g x : ℂ) := fun _ => rfl
  have rhs : ∫ x, g x • ((𝓕⁻ h : Lp ℂ 2 (volume : Measure V)) : V → ℂ) x =
      Lp.toTemperedDistribution (𝓕⁻ h : Lp ℂ 2 (volume : Measure V)) G := by
    rw [Lp.toTemperedDistribution_apply]; rfl
  rw [rhs, ← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply,
    Lp.toTemperedDistribution_apply]
  have e1 : ∫ x, (𝓕⁻ G) x • (h : V → ℂ) x = ∫ x, (𝓕⁻ G) x • 𝓕 φ x :=
    integral_congr_ae (hh.mono fun x hx => by simp only [hx])
  rw [e1]
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := volume) (ν := volume) (L := innerₗ V) Real.continuous_fourierChar
    (innerSL ℝ (E := V)).continuous₂ hφ (𝓕⁻ G).integrable
  have hflip : (innerₗ V).flip = innerₗ V := by
    ext x y; simp
  rw [hflip] at this
  calc ∫ x, g x • φ x = ∫ x, φ x • (𝓕 ((𝓕⁻ G : 𝓢(V, ℂ)) : V → ℂ)) x := by
        congr 1; funext x
        rw [← SchwartzMap.fourier_coe, fourier_fourierInv_eq, hG, Complex.real_smul,
          smul_eq_mul, mul_comm]
    _ = ∫ ξ, 𝓕 φ ξ • (𝓕⁻ G) ξ := this.symm
    _ = _ := by congr 1; funext ξ; rw [smul_eq_mul, smul_eq_mul, mul_comm]

lemma memLp_two_of_fourier {φ : V → ℂ} (hφ : Integrable φ) {h : Lp ℂ 2 (volume : Measure V)}
    (hh : 𝓕 φ =ᵐ[volume] ⇑h) : MemLp φ 2 volume :=
  (Lp.memLp _).ae_eq (ae_eq_fourierInv_of_fourier hφ hh).symm

/-- **Plancherel for integrable functions.** If the Fourier integral of an integrable function is
a.e. an `L²` function `h`, then the function is square-integrable with `‖φ‖₂ = ‖h‖₂`. -/
lemma eLpNorm_two_of_fourier {φ : V → ℂ} (hφ : Integrable φ) {h : Lp ℂ 2 (volume : Measure V)}
    (hh : 𝓕 φ =ᵐ[volume] ⇑h) : eLpNorm φ 2 volume = ‖h‖ₑ := by
  rw [eLpNorm_congr_ae (ae_eq_fourierInv_of_fourier hφ hh), ← Lp.eNorm_def, ← ofReal_norm,
    ← ofReal_norm]
  congr 1
  exact (Lp.fourierTransformₗᵢ V ℂ).symm.norm_map h

end MeasureTheory.L2
