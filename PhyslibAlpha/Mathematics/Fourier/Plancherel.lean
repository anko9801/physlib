/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import PhyslibAlpha.Mathematics.MeasureTheory.PhaseEvolution

/-!
# Integral and Hilbert-space Plancherel formulas

## i. Overview

On a finite-dimensional real inner product space, the square norm of the ordinary
Fourier integral agrees with the square norm of its input on the intersection of
the integrable and square-integrable functions, for values in any complex Hilbert space.

## ii. Key results

- `integral_eLpNorm` proves the raw-function form of Plancherel's theorem.
- `forward_rep` identifies the `L²` Fourier transform of an `L¹ ∩ L²` function with its
  Fourier integral.

## iii. Table of contents

- A. Fourier representatives and norms

## iv. References

- Mathlib, `MeasureTheory.Lp.fourierInv_toTemperedDistribution_eq`.
-/

@[expose] public noncomputable section

namespace FourierPlancherel

open MeasureTheory SchwartzMap
open scoped FourierTransform InnerProductSpace ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

local notation "Amp" => E →₂[(volume : Measure E)] F

/-! ## A. Fourier representatives and norms -/

/-- The inverse Fourier integral represents the inverse Hilbert-space transform
when the frequency-space representative is integrable. -/
lemma inverse_rep {u : Amp} {g : E → F} (hg : Integrable g)
    (hu : ⇑(𝓕 u : Amp) =ᵐ[volume] g) : (u : E → F) =ᵐ[volume] 𝓕⁻ g := by
  have hc : Continuous (𝓕⁻ g : E → F) := by
    change Continuous (fun x => 𝓕⁻ g x)
    simp_rw [Real.fourierInv_eq_fourier_neg]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg).comp continuous_neg
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp u).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro h hd hs
  have h₁ : HasCompactSupport (Complex.ofRealCLM ∘ h) := hs.comp_left rfl
  have h₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ h) := Complex.ofRealCLM.contDiff.comp hd
  let f := h₁.toSchwartzMap h₂
  have hf (x) : f x = (h x : ℂ) := rfl
  have hdist : Lp.toTemperedDistribution u =
      𝓕⁻ (Lp.toTemperedDistribution (𝓕 u : Amp)) := by
    rw [Lp.fourierInv_toTemperedDistribution_eq]
    simp
  calc
    _ = Lp.toTemperedDistribution u f := by
      simp only [Lp.toTemperedDistribution_apply, hf, Complex.coe_smul]
    _ = ∫ k, (𝓕⁻ f) k • (𝓕 u : Amp) k := by
      rw [hdist, TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
    _ = ∫ k, (𝓕⁻ f) k • g k := integral_congr_ae (hu.mono fun k hk => congrArg (_ • ·) hk)
    _ = ∫ x, f x • 𝓕⁻ g x := by
      have hflip : (-innerₗ E).flip = -innerₗ E := by
        ext x y
        exact congrArg Neg.neg (real_inner_comm x y)
      simpa only [SchwartzMap.fourierInv_coe, hflip] using!
        VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
          (L := -innerₗ E)
          Real.continuous_fourierChar (innerSL ℝ).continuous₂.neg f.integrable hg
    _ = _ := by simp only [hf, Complex.coe_smul]

/-- Plancherel's identity for the ordinary Fourier integral of an integrable L² function. -/
lemma integral_eLpNorm {g : E → F} (hg : Integrable g) (h₂ : MemLp g 2) :
    eLpNorm (𝓕 g) 2 volume = eLpNorm g 2 volume := by
  let v := h₂.toLp g
  let u : Amp := 𝓕⁻ v
  have hv : ⇑(𝓕 u : Amp) =ᵐ[volume] g := by simpa [u, v] using h₂.coeFn_toLp
  have hu := inverse_rep hg hv
  have hc : Continuous (𝓕 g : E → F) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
  calc
    _ = eLpNorm (𝓕⁻ g) 2 volume := by
      rw [show 𝓕⁻ g = (𝓕 g) ∘ Neg.neg from funext fun x => Real.fourierInv_eq_fourier_neg g x]
      exact (eLpNorm_comp_measurePreserving hc.aestronglyMeasurable
        (Measure.measurePreserving_neg (volume : Measure E))).symm
    _ = eLpNorm (⇑u) 2 volume := eLpNorm_congr_ae hu.symm
    _ = eLpNorm (⇑v) 2 volume := by
      rw [← Lp.eNorm_def, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm]
      congr 1
      exact (Lp.fourierTransformₗᵢ E F).symm.norm_map v
    _ = _ := eLpNorm_congr_ae h₂.coeFn_toLp

/-- The squared distance of ordinary inverse integrals equals the squared distance of the
frequency data when their difference is square integrable. -/
lemma inverse_difference {u v : E → F} (hu : Integrable u) (hv : Integrable v)
    (h₂ : MemLp (u - v) 2 volume) :
    (∫ x, ‖𝓕⁻ u x - 𝓕⁻ v x‖ ^ 2) = ∫ k, ‖u k - v k‖ ^ 2 := by
  let f := h₂.toLp (u - v)
  let b := (Lp.fourierTransformₗᵢ E F).symm f
  have he : ⇑(𝓕 b : Amp) =ᵐ[volume] (u - v) := by
    change ⇑((Lp.fourierTransformₗᵢ E F) ((Lp.fourierTransformₗᵢ E F).symm f)) =ᵐ[_] _
    simpa using h₂.coeFn_toLp
  have hm := FourierPlancherel.inverse_rep (hu.sub hv) he
  have split (x : E) : 𝓕⁻ (u - v) x = 𝓕⁻ u x - 𝓕⁻ v x := by
    simp only [Real.fourierInv_eq_fourier_neg, Real.fourier_eq, Pi.sub_apply, smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff (-x)).mpr hu)
      ((Real.fourierIntegral_convergent_iff (-x)).mpr hv)
  calc
    _ = ∫ x, ‖b x‖ ^ 2 := integral_congr_ae (hm.mono fun x hx =>
      congrArg (‖·‖ ^ 2) ((split x).symm.trans hx.symm))
    _ = ‖f‖ ^ 2 := by rw [← L2.norm_sq_eq_integral b, LinearIsometryEquiv.norm_map]
    _ = _ := by
      rw [L2.norm_sq_eq_integral f]
      exact integral_congr_ae (h₂.coeFn_toLp.mono fun _ h => congrArg (‖·‖ ^ 2) h)

/-- For an integrable square-integrable scalar function, the `L²` Fourier transform is
represented by the Fourier integral. -/
lemma forward_rep {f : E → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ⇑(𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] 𝓕 f := by
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ h1
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure E))).locallyIntegrable (by norm_num))
    hc.locallyIntegrable fun g hg hgc => ?_
  set G : 𝓢(E, ℂ) := (hgc.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have hG : ∀ x, G x = (g x : ℂ) := fun _ => rfl
  have lhs : ∫ x, g x • ((𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) x =
      Lp.toTemperedDistribution (𝓕 (h2.toLp f)) G := by
    rw [Lp.toTemperedDistribution_apply]; rfl
  rw [lhs, ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply]
  have e1 : ∫ x, (𝓕 G) x • (h2.toLp f : E → ℂ) x = ∫ x, (𝓕 G) x • f x :=
    integral_congr_ae (h2.coeFn_toLp.mono fun x hx => by simp only [hx])
  rw [e1]
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := volume) (ν := volume) (L := innerₗ E) Real.continuous_fourierChar
    (innerSL ℝ (E := E)).continuous₂ h1 G.integrable
  have hflip : (innerₗ E).flip = innerₗ E := by
    ext x y; simp [real_inner_comm]
  rw [hflip] at this
  calc ∫ x, (𝓕 G) x • f x = ∫ x, f x • (𝓕 (G : E → ℂ)) x := by
        congr 1; funext x; rw [smul_eq_mul, smul_eq_mul, mul_comm]; rfl
    _ = ∫ ξ, (𝓕 f) ξ • G ξ := this.symm
    _ = ∫ ξ, g ξ • 𝓕 f ξ := by
        congr 1; funext ξ; rw [hG, Complex.real_smul, smul_eq_mul, mul_comm]

end FourierPlancherel
