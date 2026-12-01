/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Analytic dependence on the amplitude of a linear evolution

## i. Overview

On a compact time interval the integral equation is an equation on a Banach space of paths.
Near zero drive amplitude its inverse is analytic by the geometric series.

## ii. Key results

- `analyticAt_path` gives real analyticity in the uniform path norm.

## iii. Table of contents

- A. Integral operator
- B. Analytic dependence

## iv. References

None.
-/

@[expose] public noncomputable section

namespace AnalyticEvolution

open Set MeasureTheory Filter
open scoped Topology Ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {P : ℝ}

/-! ## A. Integral operator -/

private def extend (hP : 0 ≤ P) (u : C(Icc 0 P, E)) (t : ℝ) := IccExtend hP u t

omit [CompleteSpace E] in
private lemma integrand_cont (hP : 0 ≤ P) (A : ℝ → E →L[ℝ] E) (hA : Continuous A)
    (u : C(Icc 0 P, E)) : Continuous fun t => A t (extend hP u t) :=
  hA.clm_apply (continuous_IccExtend_iff.mpr u.continuous)

private def primitive (hP : 0 ≤ P) (A : ℝ → E →L[ℝ] E) (hA : Continuous A)
    (u : C(Icc 0 P, E)) : C(Icc 0 P, E) where
  toFun t := ∫ s in 0..(t : ℝ), A s (extend hP u s)
  continuous_toFun := (intervalIntegral.continuous_primitive
    (integrand_cont hP A hA u).intervalIntegrable 0).comp continuous_subtype_val

/-- The time-ordered first integral as an operator on continuous paths. -/
private def integralOperator (hP : 0 ≤ P) (A : ℝ → E →L[ℝ] E) (hA : Continuous A) :
    C(Icc 0 P, E) →L[ℝ] C(Icc 0 P, E) := by
  let L : C(Icc 0 P, E) →ₗ[ℝ] C(Icc 0 P, E) :=
    { toFun := primitive hP A hA
      map_add' := fun u v => by
        ext t
        change (∫ s in 0..(t : ℝ), A s (extend hP (u + v) s)) =
          (∫ s in 0..(t : ℝ), A s (extend hP u s)) + ∫ s in 0..(t : ℝ), A s (extend hP v s)
        rw [← intervalIntegral.integral_add ((integrand_cont hP A hA u).intervalIntegrable _ _)
          ((integrand_cont hP A hA v).intervalIntegrable _ _)]
        exact intervalIntegral.integral_congr fun s _ => by simp [extend, IccExtend]
      map_smul' := fun r u => by
        ext t
        change (∫ s in 0..(t : ℝ), A s (extend hP (r • u) s)) =
          r • ∫ s in 0..(t : ℝ), A s (extend hP u s)
        rw [← intervalIntegral.integral_smul]
        exact intervalIntegral.integral_congr fun s _ => by simp [extend, IccExtend] }
  have hbound := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 P) hA.continuousOn
  let M := hbound.choose
  have hM := hbound.choose_spec
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hP⟩)
  apply L.mkContinuous (M * P)
  intro u
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖∫ s in 0..(t : ℝ), A s (extend hP u s)‖ ≤ _
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * ‖u‖) ?_).trans ?_
  · intro s hs
    rw [uIoc_of_le t.property.1] at hs
    have hs' : s ∈ Icc 0 P := ⟨hs.1.le, hs.2.trans t.property.2⟩
    rw [extend, IccExtend_of_mem _ _ hs']
    exact ((A s).le_opNorm _).trans
      (mul_le_mul (hM s hs') (u.norm_coe_le_norm _) (norm_nonneg _) hM₀)
  · rw [sub_zero, abs_of_nonneg t.property.1, mul_right_comm]
    gcongr
    exact t.property.2

/-! ## B. Analytic dependence -/

local notation "PathSpace" => C(Icc (0 : ℝ) P, E)

/-- The entire path on one interval depends analytically near zero on the amplitude
multiplying a norm-continuous generator, with fixed initial data. -/
lemma analyticAt_path (hP : 0 ≤ P) (A : ℝ → E →L[ℝ] E) (hA : Continuous A)
    (u : ℝ → ℝ → E) (x : E) (hi : ∀ r, u r 0 = x)
    (hd : ∀ r t, HasDerivAt (u r) (r • A t (u r t)) t) :
    AnalyticAt ℝ (fun r => (⟨fun t => u r t,
      (continuous_iff_continuousAt.mpr fun t => (hd r t).continuousAt).comp
        continuous_subtype_val⟩ :
      C(Icc 0 P, E))) 0 := by
  let K : PathSpace →L[ℝ] PathSpace := integralOperator hP A hA
  let U (r : ℝ) : PathSpace := ⟨fun t => u r t, (continuous_iff_continuousAt.mpr
    fun t => (hd r t).continuousAt).comp continuous_subtype_val⟩
  let c : PathSpace := ContinuousMap.const _ x
  have he (r : ℝ) : (1 - r • K) (U r) = c := by
    ext t
    change u r t - r • (∫ s in 0..(t : ℝ), A s (extend hP (U r) s)) = x
    rw [← intervalIntegral.integral_smul]
    have hc := (continuous_iff_continuousAt.mpr fun s => (hd r s).continuousAt)
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (t : ℝ))
      (fun s _ => hd r s) ((continuous_const.smul (hA.clm_apply hc)).intervalIntegrable ..)
    suffices he : (∫ s in 0..(t : ℝ), r • A s (extend hP (U r) s)) = u r t - x by rw [he]; abel
    rw [← hi r]
    apply Eq.trans _ hh
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    have hm : s ∈ Icc 0 P := ⟨hs.1, hs.2.trans t.property.2⟩
    change r • A s (extend hP (U r) s) = r • A s (u r s)
    simp only [extend, IccExtend_of_mem _ _ hm]; rfl
  have ha : AnalyticAt ℝ (fun r : ℝ => r • K) 0 :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := ℝ) (F := PathSpace →L[ℝ] PathSpace)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight K) 0
  have hiA : AnalyticAt ℝ (fun r : ℝ => (1 - r • K)⁻¹ʳ) 0 := by
    simpa only [Function.comp_def] using!
      (analyticAt_inverse_one_sub ℝ (PathSpace →L[ℝ] PathSpace)).comp_of_eq ha (zero_smul ℝ K)
  have hunit : ∀ᶠ r in 𝓝 (0 : ℝ), ‖r • K‖ < 1 := by
    have ht : Tendsto (fun r : ℝ => r • K) (𝓝 0) (𝓝 ((0 : ℝ) • K)) := ha.continuousAt
    rw [zero_smul ℝ K] at ht
    have he := (Metric.tendsto_nhds (α := PathSpace →L[ℝ] PathSpace) (β := ℝ)).mp ht 1 zero_lt_one
    exact he.mono fun r hr => lt_of_eq_of_lt (dist_zero_right (r • K)).symm hr
  change AnalyticAt ℝ U 0
  apply (((ContinuousLinearMap.apply ℝ PathSpace c).analyticAt _).comp hiA).congr
  filter_upwards [hunit] with r hr
  have h := Ring.inverse_mul_cancel (1 - r • K) (Units.oneSub (r • K) hr).isUnit
  rw [← he r]
  exact congrArg (fun T : PathSpace →L[ℝ] PathSpace => T (U r)) h

end AnalyticEvolution
