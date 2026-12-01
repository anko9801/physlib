/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Integral and Hilbert-space Plancherel formulas

## i. Overview

On a finite-dimensional real inner product space, the square norm of the ordinary
Fourier integral agrees with the square norm of its input on the intersection of
the integrable and square-integrable functions.

## ii. Key results

- `integral_eLpNorm` proves the raw-function form of Plancherel's theorem.

## iii. Table of contents

- A. Fourier representatives and norms

## iv. References

- Mathlib, `MeasureTheory.Lp.inner_fourier_eq`.
-/

@[expose] public noncomputable section

namespace FourierPlancherel

open MeasureTheory SchwartzMap
open scoped FourierTransform InnerProductSpace ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "Amp" => E →₂[(volume : Measure E)] ℂ

/-! ## A. Fourier representatives and norms -/

/-- The inverse Fourier integral represents the inverse Hilbert-space transform
when the frequency-space representative is integrable. -/
lemma inverse_rep {u : Amp} {g : E → ℂ} (hg : Integrable g)
    (hu : ⇑(𝓕 u : Amp) =ᵐ[volume] g) : (u : E → ℂ) =ᵐ[volume] 𝓕⁻ g := by
  have hc : Continuous (𝓕⁻ g : E → ℂ) := by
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
  have he (x : E) (z : ℂ) : inner ℂ (f x) z = h x • z := by
    change inner ℂ (h x : ℂ) z = _
    simp [RCLike.inner_apply, Complex.real_smul, mul_comm]
  calc
    _ = inner ℂ (f.toLp 2 volume) u := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [f.coeFn_toLp 2 volume] with x hx
      rw [hx, he]
    _ = inner ℂ ((𝓕 f).toLp 2 volume) (𝓕 u : Amp) := by
      rw [← SchwartzMap.toLp_fourier_eq, Lp.inner_fourier_eq]
    _ = ∫ k, inner ℂ (𝓕 f k) (g k) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(𝓕 f).coeFn_toLp 2 volume, hu] with k hk hu'
      rw [hk, hu']
    _ = ∫ x, inner ℂ (f x) (𝓕⁻ g x) := by
      simpa using! VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ)
        (L := innerₗ E) Real.continuous_fourierChar continuous_inner f.integrable hg
    _ = _ := by simp only [he]

/-- Plancherel's identity for the ordinary Fourier integral of an integrable L² function. -/
lemma integral_eLpNorm {g : E → ℂ} (hg : Integrable g) (h₂ : MemLp g 2) :
    eLpNorm (𝓕 g) 2 volume = eLpNorm g 2 volume := by
  let v := h₂.toLp g
  let u : Amp := 𝓕⁻ v
  have hv : ⇑(𝓕 u : Amp) =ᵐ[volume] g := by simpa [u, v] using h₂.coeFn_toLp
  have hu := inverse_rep hg hv
  have hc : Continuous (𝓕 g : E → ℂ) := VectorFourier.fourierIntegral_continuous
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
      exact (Lp.fourierTransformₗᵢ E ℂ).symm.norm_map v
    _ = _ := eLpNorm_congr_ae h₂.coeFn_toLp

end FourierPlancherel
