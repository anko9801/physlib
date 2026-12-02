/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Long-time behaviour of `exp (t f)` in finite dimension

Spectral conditions on an operator decide where `exp (t f) x` goes as `t → ∞`.

## i. Overview

Let `f` be a linear operator on a finite-dimensional complex normed space. On the generalized
eigenspace of `μ`, `exp (t f) x` is `e^{tμ}` times a polynomial in `t`. Hence it tends to `0`
when `Re μ < 0`, and it is constant on the kernel. If every nonzero eigenvalue has negative real
part and `0` is semisimple, then `exp (t f) x` converges to a vector in the kernel of `f`.

## ii. Key results

- `exp_smul_apply_eq_sum` : the explicit form of `exp (t f) x` on a generalized eigenspace.
- `tendsto_exp_smul_apply_of_re_neg` : decay on a generalized eigenspace with `Re μ < 0`.
- `exists_tendsto_exp_smul_apply` : convergence into the kernel under a spectral gap.

## iii. Table of contents

- A. The exponential on a generalized eigenspace
- B. Decay and convergence

## iv. References

M. W. Hirsch, S. Smale, *Differential Equations, Dynamical Systems, and Linear Algebra* (1974),
Chapter 7.
-/

@[expose] public section

open Filter Topology NormedSpace Finset
open scoped Nat

namespace ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-! ## A. The exponential on a generalized eigenspace -/

/-- On the generalized eigenspace of `μ`, `exp (t f) x = e^{tμ} Σ_{j<k} tʲ/j! (f - μ)ʲ x`. -/
lemma exp_smul_apply_eq_sum (f : V →L[ℂ] V) (μ : ℂ) {x : V} {k : ℕ}
    (hx : ((f - μ • 1) ^ k) x = 0) (t : ℂ) :
    exp (t • f) x = ∑ j ∈ range k,
      (Complex.exp (t * μ) * (t ^ j / (j ! : ℂ))) • (((f - μ • 1) ^ j) x) := by
  have _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let _ : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℂ _
  set N := f - μ • (1 : V →L[ℂ] V)
  have hsplit : t • f = t • N + (t * μ) • (1 : V →L[ℂ] V) := by
    simp only [N, smul_sub, smul_smul]
    abel
  have hscalar : exp ((t * μ) • (1 : V →L[ℂ] V)) = Complex.exp (t * μ) • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one, ← algebraMap_exp_comm, Complex.exp_eq_exp_ℂ,
      Algebra.algebraMap_eq_smul_one]
  rw [hsplit, exp_add_of_commute ((Commute.one_right _).smul_right _), hscalar, mul_smul_comm,
    mul_one, smul_apply, exp_eq_tsum ℂ]
  dsimp only
  have hsum := (ContinuousLinearMap.apply ℂ V x).map_tsum (expSeries_summable' (𝕂 := ℂ) (t • N))
  simp only [apply_apply] at hsum
  rw [hsum]
  rw [tsum_eq_sum (s := range k) fun j hj => ?_, smul_sum]
  · refine sum_congr rfl fun j _ => ?_
    simp only [smul_apply, smul_pow, smul_smul]
    congr 1
    ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (mem_range.not.mp hj))
    have h0 : ((t • N) ^ (k + m)) x = 0 := by
      rw [smul_pow, smul_apply, Nat.add_comm k m, pow_add N m k, mul_apply_eq_comp, hx,
        map_zero, smul_zero]
    simp [smul_apply, h0]

omit [FiniteDimensional ℂ V] in
/-- The powers of `f - μ` as continuous linear maps and as endomorphisms agree. -/
lemma pow_sub_smul_apply (f : V →L[ℂ] V) (μ : ℂ) (k : ℕ) (x : V) :
    ((f - μ • 1) ^ k) x = (((f : Module.End ℂ V) - μ • 1) ^ k) x := by
  have e : (((f - μ • 1) ^ k : V →L[ℂ] V) : Module.End ℂ V) =
      ((f : Module.End ℂ V) - μ • 1) ^ k := by
    rw [toLinearMap_pow]
    congr 1
  exact LinearMap.congr_fun e x

/-! ## B. Decay and convergence -/

/-- `tʲ e^{-a t} → 0` for `a > 0`, written with `|e^{tμ}| = e^{t Re μ}`. -/
lemma tendsto_exp_mul_pow (μ : ℂ) (hμ : μ.re < 0) (j : ℕ) :
    Tendsto (fun t : ℝ => Complex.exp (t * μ) * ((t : ℂ) ^ j / (j ! : ℂ))) atTop (𝓝 0) := by
  set a := -μ.re
  have ha : 0 < a := by simp [a, hμ]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
    (tendsto_id.const_mul_atTop ha)).const_mul ((a ^ j)⁻¹ * (j ! : ℝ)⁻¹)
  rw [mul_zero] at h
  refine h.congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
  simp only [Function.comp_apply, id, norm_mul, Complex.norm_exp, norm_div, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, Complex.norm_natCast,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_pow]
  rw [show -(a * t) = t * μ.re by simp [a]; ring]
  field_simp

/-- On the generalized eigenspace of `μ` with `Re μ < 0`, `exp (t f) x → 0`. -/
lemma tendsto_exp_smul_apply_of_re_neg (f : V →L[ℂ] V) {μ : ℂ} (hμ : μ.re < 0) {x : V}
    (hx : x ∈ Module.End.maxGenEigenspace (f : Module.End ℂ V) μ) :
    Tendsto (fun t : ℝ => exp ((t : ℂ) • f) x) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
  have hk' : ((f - μ • 1) ^ k) x = 0 := by rw [pow_sub_smul_apply]; exact hk
  simp_rw [exp_smul_apply_eq_sum f μ hk']
  rw [← sum_const_zero (s := range k)]
  exact tendsto_finsetSum _ fun j _ => by
    simpa using (tendsto_exp_mul_pow μ hμ j).smul_const (((f - μ • 1) ^ j) x)

omit [FiniteDimensional ℂ V] in
/-- If `f² x = 0` always forces `f x = 0`, the generalized `0`-eigenspace is the kernel. -/
lemma apply_eq_zero_of_pow_apply_eq_zero (f : V →L[ℂ] V) (hsemi : ∀ x, f (f x) = 0 → f x = 0)
    (k : ℕ) : ∀ x, (f ^ k) x = 0 → f x = 0 := by
  induction k with
  | zero => intro x hx; simp_all
  | succ k ih =>
    intro x hx
    rw [pow_succ, mul_apply_eq_comp] at hx
    exact hsemi x (ih (f x) hx)

/-- **Convergence under a spectral gap.** If every nonzero eigenvalue of `f` has negative real
part and `0` is semisimple, then `exp (t f) x` converges, as `t → ∞`, to a vector in the kernel
of `f`. -/
lemma exists_tendsto_exp_smul_apply (f : V →L[ℂ] V)
    (hgap : ∀ μ : ℂ, μ ≠ 0 → Module.End.HasEigenvalue (f : Module.End ℂ V) μ → μ.re < 0)
    (hsemi : ∀ x, f (f x) = 0 → f x = 0) (x : V) :
    ∃ w, f w = 0 ∧ Tendsto (fun t : ℝ => exp ((t : ℂ) • f) x) atTop (𝓝 w) := by
  have hx : x ∈ ⨆ μ, Module.End.maxGenEigenspace (f : Module.End ℂ V) μ := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top (f : Module.End ℂ V)]
    trivial
  refine Submodule.iSup_induction _ (motive := fun x => ∃ w, f w = 0 ∧
    Tendsto (fun t : ℝ => exp ((t : ℂ) • f) x) atTop (𝓝 w)) hx (fun μ y hy => ?_)
    ⟨0, map_zero f, by simp⟩ fun y z ⟨w, hw, hy⟩ ⟨w', hw', hz⟩ =>
      ⟨w + w', by simp [hw, hw'], by simpa using hy.add hz⟩
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hy
  have hk' : ((f - μ • 1) ^ k) y = 0 := by rw [pow_sub_smul_apply]; exact hk
  rcases eq_or_ne μ 0 with rfl | hμ
  · have hfy : f y = 0 :=
      apply_eq_zero_of_pow_apply_eq_zero f hsemi k y (by simpa using hk')
    refine ⟨y, hfy, tendsto_const_nhds.congr fun t => ?_⟩
    rw [exp_smul_apply_eq_sum f 0 (k := 1) (by simpa using hfy)]
    simp
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, map_zero f, by simp⟩
  have hev : Module.End.HasEigenvalue (f : Module.End ℂ V) μ :=
    Module.End.hasEigenvalue_of_hasGenEigenvalue (k := k) fun h => hy0 <| by
      have : y ∈ Module.End.genEigenspace (f : Module.End ℂ V) μ k :=
        Module.End.mem_genEigenspace_nat.mpr hk
      rw [h] at this
      exact (Submodule.mem_bot ℂ).mp this
  exact ⟨0, map_zero f, tendsto_exp_smul_apply_of_re_neg f (hgap μ hμ hev) hy⟩

end ContinuousLinearMap
