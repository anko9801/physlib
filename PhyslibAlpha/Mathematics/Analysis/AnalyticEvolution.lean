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
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Analytic dependence on the amplitude of a linear evolution

## i. Overview

On a compact time interval the integral equation is an equation on a Banach space of paths.
Near zero drive amplitude its inverse is analytic by the geometric series.

## ii. Key results

- `exists_integral_path` constructs a path on the entire interval for every initial vector.
- `analyticAt_path` gives real analyticity in the uniform path norm.
- `exists_analytic_remainder` identifies every coefficient by an iterated time integral.

## iii. Table of contents

- A. Integral operator
- B. Analytic dependence
- C. Coefficients from ordered integrals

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

private lemma integral_equation (hP : 0 ≤ P) (A : ℝ → E →L[ℝ] E) (hA : Continuous A)
    (u : ℝ → ℝ → E) (x : E) (hi : ∀ r, u r 0 = x)
    (hd : ∀ r t, HasDerivAt (u r) (r • A t (u r t)) t) (r : ℝ) :
    let U : PathSpace := ⟨fun t => u r t, (continuous_iff_continuousAt.mpr
      fun t => (hd r t).continuousAt).comp continuous_subtype_val⟩
    (1 - r • integralOperator hP A hA) U = ContinuousMap.const _ x := by
  intro U
  ext t
  change u r t - r • (∫ s in 0..(t : ℝ), A s (extend hP U s)) = x
  rw [← intervalIntegral.integral_smul]
  have hc := (continuous_iff_continuousAt.mpr fun s => (hd r s).continuousAt)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (t : ℝ))
    (fun s _ => hd r s) ((continuous_const.smul (hA.clm_apply hc)).intervalIntegrable ..)
  suffices he : (∫ s in 0..(t : ℝ), r • A s (extend hP U s)) = u r t - x by rw [he]; abel
  rw [← hi r]
  apply Eq.trans _ hh
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.property.1] at hs
  have hm : s ∈ Icc 0 P := ⟨hs.1, hs.2.trans t.property.2⟩
  change r • A s (extend hP U s) = r • A s (u r s)
  simp only [extend, IccExtend_of_mem _ _ hm]; rfl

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
  have he (r : ℝ) : (1 - r • K) (U r) = c := integral_equation hP A hA u x hi hd r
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

/-! ## C. Coefficients from ordered integrals -/

/-- Iterated time-ordered integrals of a generator applied to a constant initial vector. -/
def orderedIntegral (A : ℝ → E →L[ℝ] E) (x : E) : ℕ → ℝ → E
  | 0 => fun _ => x
  | n + 1 => fun t => ∫ s in 0..t, A s (orderedIntegral A x n s)

omit [CompleteSpace E] in
private lemma integralOperator_pow_const (hP : 0 ≤ P) (A : ℝ → E →L[ℝ] E) (hA : Continuous A)
    (x : E) (n : ℕ) (t : Icc 0 P) :
    ((integralOperator hP A hA ^ n) (ContinuousMap.const _ x)) t = orderedIntegral A x n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change (∫ s in 0..(t : ℝ), A s (extend hP
      ((integralOperator hP A hA ^ n) (ContinuousMap.const _ x)) s)) = _
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    have hm : s ∈ Icc 0 P := ⟨hs.1, hs.2.trans t.property.2⟩
    change A s (IccExtend hP ((integralOperator hP A hA ^ n) (ContinuousMap.const _ x)) s) =
      A s (orderedIntegral A x n s)
    rw [IccExtend_of_mem _ _ hm, ih]

/-- Exact finite expansion at any amplitude. Its analytic remainder evaluated at zero is
the next ordered integral. The coefficients use the generator and initial value alone. -/
lemma exists_analytic_remainder (hP : 0 ≤ P) (A : ℝ → E →L[ℝ] E) (hA : Continuous A)
    (u : ℝ → ℝ → E) (x : E) (hi : ∀ r, u r 0 = x)
    (hd : ∀ r t, HasDerivAt (u r) (r • A t (u r t)) t) (n : ℕ) (t : Icc 0 P) :
    ∃ g : ℝ → E, AnalyticAt ℝ g 0 ∧ g 0 = orderedIntegral A x n t ∧
      ∀ r, u r t = ∑ k ∈ Finset.range n, r ^ k • orderedIntegral A x k t + r ^ n • g r := by
  let K := integralOperator hP A hA
  let c : PathSpace := ContinuousMap.const _ x
  let U (r : ℝ) : PathSpace := ⟨fun s => u r s, (continuous_iff_continuousAt.mpr
    fun s => (hd r s).continuousAt).comp continuous_subtype_val⟩
  have he (r : ℝ) : U r = c + r • K (U r) := by
    have h := integral_equation hP A hA u x hi hd r
    change U r - r • K (U r) = c at h
    exact sub_eq_iff_eq_add.mp h
  have hstep (k : ℕ) (r : ℝ) :
      (K ^ k) (U r) = (K ^ k) c + r • (K ^ (k + 1)) (U r) := by
    simpa only [map_add, map_smul, pow_succ, mul_apply_eq_comp] using
      congrArg ((K ^ k) ·) (he r)
  let ev : PathSpace →L[ℝ] E := ContinuousMap.evalCLM ℝ t
  refine ⟨fun r => ev ((K ^ n) (U r)), ((ev.comp (K ^ n)).analyticAt _).comp
    (analyticAt_path hP A hA u x hi hd), ?_, ?_⟩
  · have h₀ : U 0 = c := by simpa using he 0
    change ev ((K ^ n) (U 0)) = _
    rw [h₀]
    exact integralOperator_pow_const hP A hA x n t
  · intro r
    have hh (m : ℕ) : U r = ∑ k ∈ Finset.range m, r ^ k • (K ^ k) c +
        r ^ m • (K ^ m) (U r) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, add_assoc, pow_succ r, mul_smul, ← smul_add, ← hstep]
        exact ih
    simpa only [map_add, map_smul, map_sum, ev, ContinuousMap.evalCLM_apply, K, c,
      integralOperator_pow_const, U, ContinuousMap.coe_mk] using! congrArg ev (hh n)

omit [CompleteSpace E] in
private lemma orderedIntegral_bound (A : ℝ → E →L[ℝ] E) (x : E) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ s ∈ Icc 0 P, ‖A s‖ ≤ K) (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 P) :
    ‖orderedIntegral A x n t‖ ≤ (K * t) ^ n / n.factorial * ‖x‖ := by
  induction n generalizing t with
  | zero => simp [orderedIntegral]
  | succ n ih =>
    have he : (∫ s in 0..t, K * ((K * s) ^ n / n.factorial * ‖x‖)) =
        (K * t) ^ (n + 1) / (n + 1).factorial * ‖x‖ := by
      simp_rw [mul_pow, show ∀ s : ℝ, K * (K ^ n * s ^ n / n.factorial * ‖x‖) =
        K ^ (n + 1) * ‖x‖ / n.factorial * s ^ n by intro s; ring]
      rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
      push_cast
      simp only [zero_pow (Nat.succ_ne_zero n), sub_zero]
      field_simp
    rw [← he, orderedIntegral]
    apply intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall _)
      ((by fun_prop : Continuous fun s : ℝ => K * ((K * s) ^ n / n.factorial * ‖x‖)
        ).intervalIntegrable ..)
    intro s hs
    have hs' : s ∈ Icc 0 P := ⟨hs.1.le, hs.2.trans ht.2⟩
    exact ((A s).le_opNorm _).trans (mul_le_mul (hb s hs') (ih hs') (norm_nonneg _) hK)

/-- A continuous linear system with norm-continuous coefficients has an integral solution
on every compact forward interval. Its ordered series converges there in the uniform norm. -/
lemma exists_integral_path (hP : 0 ≤ P) (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (x : E) :
    ∃ w : ℝ → E, Continuous w ∧ ∀ t ∈ Icc 0 P,
      w t = x + ∫ s in 0..t, A s (w s) := by
  obtain ⟨K, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 P) hA.continuousOn
  have hK := (norm_nonneg _).trans (hb 0 ⟨le_rfl, hP⟩)
  let L := integralOperator hP A hA
  let c : PathSpace := ContinuousMap.const _ x
  let v (n : ℕ) := (L ^ n) c
  have hv : Summable v := ((Real.summable_pow_div_factorial (K * P)).mul_right ‖x‖
    ).of_norm_bounded fun n => by
      apply (ContinuousMap.norm_le _ (by positivity)).2
      intro t
      rw [show v n t = orderedIntegral A x n t from integralOperator_pow_const ..]
      apply (orderedIntegral_bound A x hK hb n t.property).trans
      gcongr
      · exact mul_nonneg hK t.property.1
      · exact t.property.2
  let z := ∑' n, v n
  have he : z = c + L z := by
    rw [show L z = ∑' n, L (v n) from L.map_tsum hv]
    simpa only [z, v, pow_zero, pow_succ', mul_apply_eq_comp, one_apply_eq_self] using
      hv.tsum_eq_zero_add
  refine ⟨extend hP z, continuous_IccExtend_iff.mpr z.continuous, fun t ht => ?_⟩
  rw [extend, IccExtend_of_mem _ _ ht]
  exact DFunLike.congr_fun he ⟨t, ht⟩

end AnalyticEvolution
