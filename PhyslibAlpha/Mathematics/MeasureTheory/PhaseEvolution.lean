/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import PhyslibAlpha.Mathematics.Analysis.IsometricEvolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Unitary phase evolution on Hilbert-valued L²

Multiplication by the phase of any real measurable dispersion gives an isometric group.

## i. Overview

The time dependence is strongly continuous even for unbounded dispersion. Dominated
convergence applies in the square norm to each fixed wave function.

## ii. Key results

- `MeasureTheory.L2.continuous_phaseMul` proves continuity of all orbits.
- `MeasureTheory.L2.phaseGroup` packages the phase evolution, read through any unitary
  representation, as an isometric group.

## iii. Table of contents

- A. Phase multiplication and strong continuity
- B. Phase evolution in another representation

## iv. References

None.
-/

public noncomputable section

namespace MeasureTheory.L2

open Filter
open scoped Topology InnerProductSpace

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {μ : Measure X} {ω : X → ℝ}

/-! ## A. Phase multiplication and strong continuity -/

private def wavePhase (ω : X → ℝ) (t : ℝ) (x : X) : ℂ := Complex.exp (-Complex.I * (t * ω x))

omit [MeasurableSpace X] in
private lemma norm_wavePhase (t : ℝ) (x : X) : ‖wavePhase ω t x‖ = 1 := by
  simp [wavePhase, Complex.norm_exp]

private lemma memLp_wavePhase (hω : Measurable ω) (t : ℝ) :
    MemLp (wavePhase ω t) ⊤ μ := by
  apply memLp_top_of_bound (C := 1)
  · apply Measurable.aestronglyMeasurable
    unfold wavePhase
    fun_prop
  · exact ae_of_all _ fun x => (norm_wavePhase t x).le

/-- Pointwise multiplication on L² by an essentially bounded complex coefficient. -/
def scalarMultiplier {a : X → ℂ} (ha : MemLp a ⊤ μ) : Lp E 2 μ →L[ℂ] Lp E 2 μ :=
  (ContinuousLinearMap.lsmul ℂ ℂ (E := E)).holderL μ ⊤ 2 2 (ha.toLp a)

lemma scalarMultiplier_apply_ae {a : X → ℂ} (ha : MemLp a ⊤ μ) (f : Lp E 2 μ) :
    ⇑(scalarMultiplier ha f) =ᵐ[μ] fun x => a x • f x := by
  have h := (ContinuousLinearMap.lsmul ℂ ℂ (E := E)).coeFn_holder (r := 2) (ha.toLp a) f
  filter_upwards [h, ha.coeFn_toLp] with x hx ha'
  exact hx.trans (congrArg (· • f x) ha')

/-- The free propagator for an arbitrary measurable real dispersion. -/
def phaseMul (μ : Measure X) (hω : Measurable ω) (t : ℝ) : Lp E 2 μ →L[ℂ] Lp E 2 μ :=
  scalarMultiplier (memLp_wavePhase hω t)

lemma phaseMul_apply_ae (hω : Measurable ω) (t : ℝ) (v : Lp E 2 μ) :
    ⇑(phaseMul μ hω t v) =ᵐ[μ] fun x => Complex.exp (-Complex.I * (t * ω x)) • v x := by
  exact scalarMultiplier_apply_ae _ _

lemma norm_phaseMul_apply (hω : Measurable ω) (t : ℝ) (v : Lp E 2 μ) :
    ‖phaseMul μ hω t v‖ = ‖v‖ := by
  have h := (phaseMul_apply_ae hω t v).mono fun x hx =>
    calc ‖phaseMul μ hω t v x‖ = ‖wavePhase ω t x‖ * ‖v x‖ := by rw [hx, norm_smul]; rfl
         _ = ‖v x‖ := by rw [norm_wavePhase, one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx => hx.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx => hx.ge))

@[simp] lemma phaseMul_zero (hω : Measurable ω) : phaseMul (E := E) μ hω 0 = 1 := by
  ext1 v
  apply Lp.ext
  filter_upwards [phaseMul_apply_ae hω 0 v] with x hx
  change phaseMul μ hω 0 v x = v x
  simpa only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] using hx

lemma phaseMul_add (hω : Measurable ω) (s t : ℝ) :
    phaseMul (E := E) μ hω (s + t) = phaseMul μ hω s * phaseMul μ hω t := by
  ext1 v
  apply Lp.ext
  filter_upwards [phaseMul_apply_ae hω (s + t) v, phaseMul_apply_ae hω s (phaseMul μ hω t v),
    phaseMul_apply_ae hω t v] with x ha hs ht
  change phaseMul μ hω (s + t) v x = phaseMul μ hω s (phaseMul μ hω t v) x
  rw [ha, hs, ht, smul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma norm_sq_eq_integral (v : Lp E 2 μ) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_def]
  rw [← integral_re (integrable_inner (𝕜 := ℂ) v v)]
  exact integral_congr_ae (ae_of_all _ fun x =>
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (v x)).symm)

lemma continuous_phaseMul (hω : Measurable ω) (v : Lp E 2 μ) :
    Continuous (fun t => phaseMul μ hω t v) := by
  apply continuous_iff_continuousAt.2
  intro t
  apply tendsto_iff_dist_tendsto_zero.2
  let f := fun s x => ‖wavePhase ω s x • v x - wavePhase ω t x • v x‖ ^ 2
  have he (s : ℝ) : dist (phaseMul μ hω s v) (phaseMul μ hω t v) ^ 2 = ∫ x, f s x ∂μ := by
    rw [dist_eq_norm, norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (phaseMul μ hω s v) (phaseMul μ hω t v),
      phaseMul_apply_ae hω s v, phaseMul_apply_ae hω t v] with x hx hs ht
    rw [hx]
    change ‖phaseMul μ hω s v x - phaseMul μ hω t v x‖ ^ 2 = _
    rw [hs, ht]; rfl
  have hD : Tendsto (fun s => ∫ x, f s x ∂μ) (𝓝 t) (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : X, (0 : ℝ) ∂μ by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (F := f) (f := fun _ => 0) (fun x => 4 * ‖v x‖ ^ 2) ?_ ?_ ?_ ?_
    · have hm (s : ℝ) := (memLp_wavePhase hω s (μ := μ)).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable v)
      exact .of_forall fun s => ((hm s).sub (hm t)).norm.pow 2
    · refine .of_forall fun s => ae_of_all _ fun x => ?_
      have h := norm_sub_le (wavePhase ω s x • v x) (wavePhase ω t x • v x)
      simp only [norm_smul, norm_wavePhase, one_mul] at h
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f s x from sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)
    · have h : Integrable (fun x => ‖v x‖ ^ 2) μ :=
        (show MemLp (v : X → E) (2 : ℕ) μ by simpa using Lp.memLp v).integrable_norm_pow (by decide)
      exact h.const_mul 4
    · refine ae_of_all _ fun x => ?_
      have hc : Continuous (fun s => f s x) := by dsimp [f, wavePhase]; fun_prop
      simpa [f] using hc.tendsto t
  have hS := Real.continuous_sqrt.continuousAt.tendsto.comp hD
  simpa only [Function.comp_def, ← he, Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using hS

/-! ## B. Phase evolution in another representation -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Phase multiplication transported along a unitary identification `e` of `F` with `L²`,
for example the free Schrödinger group read through the Fourier transform. -/
@[expose] def conjPhaseMul (e : F ≃ₗᵢ[ℂ] Lp E 2 μ) (hω : Measurable ω) (t : ℝ) : F →L[ℂ] F :=
  e.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L phaseMul μ hω t ∘L
    e.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] lemma conjPhaseMul_apply (e : F ≃ₗᵢ[ℂ] Lp E 2 μ) (hω : Measurable ω) (t : ℝ) (v : F) :
    conjPhaseMul e hω t v = e.symm (phaseMul μ hω t (e v)) := rfl

/-- The transported phase evolution is a jointly continuous isometric group. -/
@[expose] def phaseGroup (e : F ≃ₗᵢ[ℂ] Lp E 2 μ) (hω : Measurable ω) : IsometricGroup F where
  free t := (conjPhaseMul e hω t).restrictScalars ℝ
  free_norm t v := by simp [norm_phaseMul_apply]
  free_zero v := by simp
  free_add s t v := by simp [phaseMul_add]
  free_joint := continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun t => (AddMonoidHomClass.isometry_of_norm ((conjPhaseMul e hω t).restrictScalars ℝ)
      (fun v => by simp [norm_phaseMul_apply])).lipschitzWith)
    (fun v => e.symm.continuous.comp (continuous_phaseMul hω (e v)))

@[simp] lemma phaseGroup_free (e : F ≃ₗᵢ[ℂ] Lp E 2 μ) (hω : Measurable ω) (t : ℝ) (v : F) :
    (phaseGroup e hω).free t v = conjPhaseMul e hω t v := rfl

end MeasureTheory.L2
