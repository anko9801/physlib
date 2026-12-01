/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarFloquetResolvent
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Time-ordered expansion of the continuum Floquet return

The interaction-picture generator determines the return by a convergent series.

## i. Overview

The amplitudes live in the full ordinary three-dimensional Fourier L² space. Removing
free propagation gives a bounded real-linear generator on one period. Joint continuity
of its action permits strong operator continuity without norm continuity in time.
Repeated integration gives factorial bounds in the operator norm on continuous paths.

## ii. Key results

- `iterate_bound` controls every time-ordered integral and `series_error` bounds the remainder.
- `path_eq_series` gives existence and uniqueness for the integral equation.
- `endpoint_reverse` constructs its inverse by solving backwards on the same period.
- `return_of_picture` identifies the series with the closure of the strong GP variations.

## iii. Table of contents

- A. The interaction-picture integral
- B. Convergent time-ordered series
- C. Backward evolution

## iv. References

- F. J. Dyson, *The Radiation Theories of Tomonaga, Schwinger, and Feynman*,
  https://doi.org/10.1103/PhysRev.75.486
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarFloquetExpansion

open DipolarFloquetResolvent Set MeasureTheory
open scoped Topology NNReal

/-- Interaction-picture paths of all three ordinary L² amplitudes on one period. -/
abbrev Path (P : ℝ) := C(Icc 0 P, X)

/-- Real-linear generator in a free propagation frame, uniformly bounded on one period. -/
structure Generator (P : ℝ) where
  /-- End time of a nontrivial observation interval. -/
  positive : 0 < P
  /-- Bounded part of the variational equation after removal of free propagation. -/
  A : ℝ → X →L[ℝ] X
  /-- Joint continuity in time and amplitude. -/
  continuous_action : Continuous (fun p : ℝ × X => A p.1 p.2)
  /-- Uniform bound on the norm of the generator. -/
  bound : ℝ≥0
  /-- One bound holds at all times in the period. -/
  norm_le : ∀ t ∈ Icc 0 P, ‖A t‖ ≤ bound

/-! ## A. The interaction-picture integral -/

variable {P : ℝ}

/-- Extend a path constantly beyond the interval endpoints. -/
def liftPath (g : Generator P) (v : Path P) (s : ℝ) : X :=
  IccExtend g.positive.le v s

private lemma lift_cont (g : Generator P) (v : Path P) : Continuous (liftPath g v) :=
  continuous_IccExtend_iff.mpr v.continuous

private lemma lift_mem (g : Generator P) (v : Path P) {s : ℝ} (hs : s ∈ Icc 0 P) :
    liftPath g v s = v ⟨s, hs⟩ := IccExtend_of_mem _ _ hs

lemma integrand_cont (g : Generator P) (v : Path P) :
    Continuous (fun s => g.A s (liftPath g v s)) :=
  g.continuous_action.comp (continuous_id.prodMk (lift_cont g v))

/-- Integral of the time-dependent generator applied to a path from time zero. -/
def integralPath (g : Generator P) (v : Path P) : Path P where
  toFun t := ∫ s in 0..(t : ℝ), g.A s (liftPath g v s)
  continuous_toFun := (intervalIntegral.continuous_primitive
    ((integrand_cont g v).intervalIntegrable) 0).comp continuous_subtype_val

/-- Volterra operator on the path space for one entire drive period. -/
def volterra (g : Generator P) : Path P →L[ℝ] Path P :=
  ({ toFun := integralPath g
     map_add' := by
       intro u v; apply ContinuousMap.ext; intro t
       change (∫ s in 0..(t : ℝ), g.A s (liftPath g (u + v) s)) =
         (∫ s in 0..(t : ℝ), g.A s (liftPath g u s)) + ∫ s in 0..(t : ℝ), g.A s (liftPath g v s)
       rw [← intervalIntegral.integral_add ((integrand_cont g u).intervalIntegrable _ _)
         ((integrand_cont g v).intervalIntegrable _ _)]
       exact intervalIntegral.integral_congr fun s hs => by
         simp [liftPath, IccExtend, map_add]
     map_smul' := by
       intro r u; apply ContinuousMap.ext; intro t
       change (∫ s in 0.._, g.A s (liftPath g (r • u) s)) = r • ∫ s in 0.._, _
       rw [← intervalIntegral.integral_smul]
       exact intervalIntegral.integral_congr fun s _ => by simp [liftPath, IccExtend]
   } : Path P →ₗ[ℝ] Path P).mkContinuous (g.bound * P) (fun u => by
    have hp := g.positive
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    change ‖∫ s in 0..(t : ℝ), g.A s (liftPath g u s)‖ ≤ _
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := g.bound * ‖u‖) ?_).trans ?_
    · intro s hs
      rw [uIoc_of_le t.property.1] at hs
      have hs' : s ∈ Icc 0 P := ⟨hs.1.le, hs.2.trans t.property.2⟩
      rw [lift_mem g u hs']
      exact ((g.A s).le_opNorm _).trans
        (mul_le_mul (g.norm_le s hs') (u.norm_coe_le_norm _) (norm_nonneg _) g.bound.coe_nonneg)
    · rw [sub_zero, abs_of_nonneg t.property.1, mul_right_comm]
      gcongr
      exact t.property.2)

private lemma factorial_integral (K M t : ℝ) (n : ℕ) :
    (∫ s in 0..t, K * ((K * s) ^ n / n.factorial * M)) =
      (K * t) ^ (n + 1) / (n + 1).factorial * M := by
  simp_rw [mul_pow, show ∀ s : ℝ, K * (K ^ n * s ^ n / n.factorial * M) =
    K ^ (n + 1) * M / n.factorial * s ^ n by intro s; ring]
  rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
  push_cast
  simp only [zero_pow (Nat.succ_ne_zero n), sub_zero]
  field_simp

private lemma pointwise_bound (g : Generator P) (n : ℕ) (v : Path P) (t : Icc 0 P) :
    ‖((volterra g ^ n) v) t‖ ≤ (g.bound * (t : ℝ)) ^ n / n.factorial * ‖v‖ := by
  induction n generalizing t with
  | zero => simpa using v.norm_coe_le_norm t
  | succ n ih =>
    rw [pow_succ' (volterra g)]
    change ‖∫ s in 0..(t : ℝ), g.A s (liftPath g ((volterra g ^ n) v) s)‖ ≤ _
    rw [← factorial_integral]
    apply intervalIntegral.norm_integral_le_of_norm_le t.property.1 (Filter.Eventually.of_forall _)
      ((by fun_prop : Continuous (fun s : ℝ =>
        (g.bound : ℝ) * (((g.bound : ℝ) * s) ^ n / n.factorial * ‖v‖))).intervalIntegrable _ _)
    intro s hs
    have hs' : s ∈ Icc 0 P := ⟨hs.1.le, hs.2.trans t.property.2⟩
    rw [lift_mem g _ hs']
    exact ((g.A s).le_opNorm _).trans
      (mul_le_mul (g.norm_le s hs') (ih ⟨_, hs'⟩) (norm_nonneg _) g.bound.coe_nonneg)

/-- Factorial bound valid for every order without a small-period assumption. -/
lemma iterate_bound (g : Generator P) (n : ℕ) :
    ‖volterra g ^ n‖ ≤ (g.bound * P) ^ n / n.factorial := by
  have hP := g.positive
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  apply (pointwise_bound g n v t).trans
  gcongr
  · exact mul_nonneg g.bound.coe_nonneg t.property.1
  · exact t.property.2

/-! ## B. Convergent time-ordered series -/

/-- Sum of all powers in the operator norm topology. -/
def powerSum {R : Type*} [NormedRing R] (V : R) : R := ∑' n : ℕ, V ^ n

private lemma powerSum_inv {R : Type*} [NormedRing R] [CompleteSpace R] (V : R) {L : ℝ}
    (hb : ∀ n : ℕ, ‖V ^ n‖ ≤ L ^ n / n.factorial) :
    powerSum V * (1 - V) = 1 ∧ (1 - V) * powerSum V = 1 := by
  have hs : Summable (V ^ ·) := (Real.summable_pow_div_factorial L).of_norm_bounded hb
  exact ⟨hs.tsum_pow_mul_one_sub, hs.one_sub_mul_tsum_pow⟩

/-- Uniformly convergent Dyson series on continuous L² paths. -/
def series (g : Generator P) : Path P →L[ℝ] Path P := powerSum (volterra g)

/-- Error in path operator norm after retaining the first `n` time-ordered integrals,
including the identity at order zero. -/
lemma series_error (g : Generator P) (n : ℕ) :
    ‖series g - ∑ j ∈ Finset.range n, volterra g ^ j‖ ≤
      ∑' k : ℕ, (g.bound * P) ^ (k + n) / (k + n).factorial := by
  suffices ∀ {R : Type} [NormedRing R] [CompleteSpace R] (V : R) (L : ℝ)
      (_ : ∀ j : ℕ, ‖V ^ j‖ ≤ L ^ j / j.factorial),
      ‖powerSum V - ∑ j ∈ Finset.range n, V ^ j‖ ≤ ∑' k : ℕ, L ^ (k + n) / (k + n).factorial
    from this _ _ (iterate_bound g)
  intro R _ _ V L hb
  have hL := Real.summable_pow_div_factorial L
  have hV : Summable (fun j : ℕ => ‖V ^ j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hL
  have htail := (summable_nat_add_iff n).mpr hV
  rw [powerSum, ← hV.of_norm.sum_add_tsum_nat_add n, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm htail).trans
    (htail.tsum_le_tsum (fun k => hb (k + n)) ((summable_nat_add_iff n).mpr hL))

/-- The series gives the unique mild evolution for every initial amplitude. -/
lemma path_eq_series (g : Generator P) (x : X) (v : Path P) :
    v = ContinuousMap.const _ x + volterra g v ↔ v = series g (ContinuousMap.const _ x) := by
  obtain ⟨h₁, h₂⟩ := powerSum_inv (volterra g) (iterate_bound g)
  let c : Path P := ContinuousMap.const _ x
  change v = c + volterra g v ↔ v = series g c
  constructor
  · intro h
    have hv : (1 - volterra g) v = c := by change v - _ = c; rw [sub_eq_iff_eq_add]; exact h
    rw [← hv]
    exact (DFunLike.congr_fun h₁ v).symm
  · rintro rfl
    have hc : (1 - volterra g) (series g c) = c := DFunLike.congr_fun h₂ c
    exact sub_eq_iff_eq_add.mp hc

/-- Regard an initial amplitude as a path constant in time. -/
def constantPath : X →L[ℝ] Path P :=
  ({ toFun := ContinuousMap.const _
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : X →ₗ[ℝ] Path P).mkContinuous 1 (by
    intro x; apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro _; exact (one_mul ‖x‖).ge)

/-- Laboratory return reconstructed from the bounded generator and the known free
frame at the final time (including removal of the background phase). -/
def endpoint (g : Generator P) (W : X →L[ℝ] X) : X →L[ℝ] X :=
  W.comp ((ContinuousMap.evalCLM ℝ (⟨P, g.positive.le, le_rfl⟩ : Icc 0 P)).comp
    ((series g).comp constantPath))

/-- The Dyson endpoint comes from a differentiable orbit for every initial amplitude.
Extending the primitive gives ordinary derivatives also at the ends of the period. -/
lemma exists_endpoint_path (g : Generator P) (x : X) :
    ∃ v : ℝ → X, v 0 = x ∧ v P = endpoint g (ContinuousLinearMap.id ℝ X) x ∧
      ∀ t ∈ Icc 0 P, HasDerivAt v (g.A t (v t)) t := by
  let w := series g (ContinuousMap.const _ x)
  let F := fun s => g.A s (liftPath g w s)
  let v := fun t => x + ∫ s in 0..t, F s
  have hF : Continuous F := integrand_cont g w
  have he := (path_eq_series g x w).mpr rfl
  have hw (t : Icc 0 P) : w t = v t := DFunLike.congr_fun he t
  refine ⟨v, by simp [v], (hw ⟨P, g.positive.le, le_rfl⟩).symm, fun t ht => ?_⟩
  have hd := (intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 t)
    hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt).const_add x
  change HasDerivAt v (F t) t at hd
  exact hd.congr_deriv (congrArg (g.A t) ((lift_mem g w ht).trans (hw ⟨t, ht⟩)))

/-- An infinitesimal bilinear conservation law propagates through the time-ordered
series. The final frame change must also preserve the form. -/
lemma endpoint_preserves_bilinear (g : Generator P) (W : X →L[ℝ] X)
    (Q : X →L[ℝ] X →L[ℝ] ℝ)
    (hA : ∀ t ∈ Icc 0 P, ∀ x y, Q (g.A t x) y + Q x (g.A t y) = 0)
    (hW : ∀ x y, Q (W x) (W y) = Q x y) (x y : X) :
    Q (endpoint g W x) (endpoint g W y) = Q x y := by
  obtain ⟨u, hu₀, huP, hu⟩ := exists_endpoint_path g x
  obtain ⟨v, hv₀, hvP, hv⟩ := exists_endpoint_path g y
  change Q (W (endpoint g (ContinuousLinearMap.id ℝ X) x))
    (W (endpoint g (ContinuousLinearMap.id ℝ X) y)) = _
  rw [hW, ← huP, ← hvP, ← hu₀, ← hv₀]
  have hd (t) (ht : t ∈ Set.uIcc 0 P) : HasDerivAt (fun s => Q (u s) (v s)) 0 t := by
    rw [Set.uIcc_of_le g.positive.le] at ht
    exact (Q.hasDerivAt_of_bilinear (fun _ => hu t ht) (fun _ => hv t ht)).congr_deriv
      (by simpa only [add_comm] using hA t ht (u t) (v t))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_const)
  exact sub_eq_zero.mp (by simpa using he.symm)

/-! ## C. Backward evolution -/

/-- Interaction-picture generator for backwards traversal of the period. -/
def Generator.reverse (g : Generator P) : Generator P where
  positive := g.positive
  A t := -g.A (P - t)
  continuous_action := g.continuous_action.comp
    ((continuous_const.sub continuous_fst).prodMk continuous_snd) |>.neg
  bound := g.bound
  norm_le t ht := by
    rw [norm_neg]
    exact g.norm_le _ ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

private lemma reverse_reverse (g : Generator P) : g.reverse.reverse = g := by
  cases g
  simp [Generator.reverse]

private def reflected (v : Path P) : Path P where
  toFun t := v ⟨P - t, sub_nonneg.mpr t.2.2, sub_le_self _ t.2.1⟩
  continuous_toFun := by fun_prop

private lemma reflected_integral (g : Generator P) (v : Path P) (t : Set.Icc 0 P) :
    volterra g.reverse (reflected v) t =
      reflected (volterra g v) t - volterra g v ⟨P, g.positive.le, le_rfl⟩ := by
  let F s := g.A s (liftPath g v s)
  have hF : Continuous F := integrand_cont g v
  change (∫ s in 0..(t : ℝ), -(g.A (P - s)) (liftPath g.reverse (reflected v) s)) =
    (∫ s in 0..P - (t : ℝ), F s) - ∫ s in 0..P, F s
  calc
    _ = ∫ s in 0..(t : ℝ), -F (P - s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le t.2.1] at hs
      have hs' : s ∈ Set.Icc 0 P := ⟨hs.1, hs.2.trans t.2.2⟩
      simp [F, lift_mem g.reverse _ hs', reflected, lift_mem g _
        (show P - s ∈ Set.Icc 0 P from ⟨sub_nonneg.mpr hs'.2, sub_le_self _ hs'.1⟩)]
    _ = _ := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left, sub_zero]
      have h := intervalIntegral.integral_add_adjacent_intervals
        (hF.intervalIntegrable (μ := volume) 0 (P - t)) (hF.intervalIntegrable (P - t) P)
      rw [← h]
      abel

/-- Solving the reflected equation exactly inverts the full forward evolution.
No reversibility or symmetry of the background is assumed. -/
lemma endpoint_reverse (g : Generator P) (x : X) :
    endpoint g.reverse (ContinuousLinearMap.id ℝ X)
      (endpoint g (ContinuousLinearMap.id ℝ X) x) = x := by
  let v := series g (ContinuousMap.const _ x)
  have hv := (path_eq_series g x v).mpr rfl
  let y := endpoint g (ContinuousLinearMap.id ℝ X) x
  have hr : reflected v = ContinuousMap.const _ y + volterra g.reverse (reflected v) := by
    apply ContinuousMap.ext
    intro t
    change reflected v t = y + volterra g.reverse (reflected v) t
    rw [reflected_integral]
    let t' : Set.Icc 0 P := ⟨P - t, sub_nonneg.mpr t.2.2, sub_le_self _ t.2.1⟩
    let last : Set.Icc 0 P := ⟨P, g.positive.le, le_rfl⟩
    change v t' = v last + (volterra g v t' - volterra g v last)
    have h₁ : v t' = x + volterra g v t' := DFunLike.congr_fun hv t'
    have h₂ : v last = x + volterra g v last := DFunLike.congr_fun hv last
    rw [h₁, h₂]
    abel
  change series g.reverse (ContinuousMap.const _ y) _ = x
  rw [← (path_eq_series _ _ _).mp hr]
  have h₀ := DFunLike.congr_fun hv (⟨0, le_rfl, g.positive.le⟩ : Set.Icc 0 P)
  simpa [reflected, volterra, integralPath] using h₀

/-- The initial-to-final amplitude map is a bijection on the entire continuum space. -/
lemma endpoint_bijective (g : Generator P) :
    Function.Bijective (endpoint g (ContinuousLinearMap.id ℝ X)) := by
  refine ⟨Function.LeftInverse.injective (endpoint_reverse g), fun y =>
    ⟨endpoint g.reverse (ContinuousLinearMap.id ℝ X) y, ?_⟩⟩
  simpa only [reverse_reverse] using endpoint_reverse g.reverse y

/-- Identify the computed return with the GP differential graph when strong initial
data are dense and their paths satisfy the interaction-picture integral equation. -/
lemma return_of_picture {d ψ ζ} (g : Generator P) (W : X →L[ℝ] X)
    (hd : Dense (Prod.fst '' strongReturns d ψ P ζ))
    (hp : ∀ p ∈ strongReturns d ψ P ζ, ∃ v : Path P,
      v = ContinuousMap.const _ p.1 + volterra g v ∧
        p.2 = W (v ⟨P, g.positive.le, le_rfl⟩)) : IsReturn d ψ P ζ (endpoint g W) := by
  have he (p) (h : p ∈ strongReturns d ψ P ζ) : p.2 = endpoint g W p.1 := by
    obtain ⟨v, hv, h₂⟩ := hp p h
    rw [(path_eq_series ..).mp hv] at h₂
    exact h₂
  intro x y
  constructor
  · exact fun h => closure_minimal (fun p hp => he p hp)
      (isClosed_eq continuous_snd ((endpoint g W).continuous.comp continuous_fst)) h
  · rintro rfl
    apply closure_minimal (s := Prod.fst '' strongReturns d ψ P ζ)
      (t := {x | (x, endpoint g W x) ∈ returnGraph d ψ P ζ}) _ _ (hd x)
    · rintro _ ⟨p, h, rfl⟩
      change (p.1, endpoint g W p.1) ∈ closure _
      rw [← he p h]
      exact subset_closure h
    · exact isClosed_closure.preimage (continuous_id.prodMk (endpoint g W).continuous)

end ColdAtoms.DipolarFloquetExpansion
