/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.Mathematics.Analysis.AnalyticEvolution
public import PhyslibAlpha.Mathematics.Analysis.AnalyticKernel
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarPolarFloquet
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Analytic continuation of driven polar condensates

## i. Overview

For an arbitrary periodic waveform, the zero-drive spin return is triply degenerate.
Analytic kernel selection continues a nonzero real rotation axis through that degeneracy.
The scalar condensate retains its nonlinear density interaction along the whole branch.

## ii. Key results

- `exists_polar_branch` continues the stationary orbital as a relative-periodic strong GP solution.
- `prescribed_director_iff` determines the possible initial axes for nonzero integrated drive.

## iii. Table of contents

- A. Analytic selection of the director
- B. The branch of nonlinear condensates
- C. Selection by the integrated field

## iv. References

None.
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarPolarBranch

open DipolarTensor DipolarEuclidean DipolarZeemanFlow DipolarKineticHeating DipolarPolarFloquet
open Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

/-! ## A. Analytic selection of the director -/

/-- Apply the same waveform with variable drive amplitude. -/
def scaled (d : Drive) (r : ℝ) : Drive := { d with zeeman := fun t => r • d.zeeman t }

lemma scaled_cont {d : Drive} (hc : Continuous d.zeeman) (r : ℝ) :
    Continuous (scaled d r).zeeman := by unfold scaled; fun_prop

private lemma periodic_scaled {d : Drive} {P : ℝ} (hp : Function.Periodic d.zeeman P) (r : ℝ) :
    Function.Periodic (scaled d r).zeeman P := fun t => congrArg (r • ·) (hp t)

private def rot (d : Drive) (hc : Continuous d.zeeman) (t r : ℝ) :=
  frame (scaled d r).zeeman (scaled_cont hc r) t

private lemma analytic_rot {d : Drive} (hc : Continuous d.zeeman) {P t : ℝ} (hP : 0 ≤ P)
    (ht : t ∈ Icc 0 P) (i j : Spin) : AnalyticAt ℝ (fun r => rot d hc t r i j) 0 := by
  let e : Cartesian := Pi.single j 1
  let u (r t : ℝ) := transport (scaled d r).zeeman (scaled_cont hc r) t e
  have hd (r t : ℝ) : HasDerivAt (u r) (r • crossL (d.zeeman t) (u r t)) t := by
    simpa [u, scaled, crossL] using transport_deriv (scaled d r).zeeman (scaled_cont hc r) e t
  have h := AnalyticEvolution.analyticAt_path hP (fun s => crossL (d.zeeman s))
    (crossL.continuous.comp hc) u e (fun _ => transport_zero ..) hd
  let ev : C(Icc 0 P, Cartesian) →L[ℝ] Cartesian := ContinuousMap.evalCLM ℝ ⟨t, ht⟩
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Spin => ℝ) i).analyticAt _).comp
    ((ev.analyticAt _).comp h)

private lemma dot_pos {v : Cartesian} (h : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (Ne.symm (dotProduct_self_eq_zero.not.mpr h))

/-- A normalized periodic director depends real-analytically on amplitude near zero.
The selected zero-drive axis can depend on the entire waveform. -/
lemma exists_analytic_director {d : Drive} (hc : Continuous d.zeeman) {P : ℝ} (hP : 0 < P)
    (hp : Function.Periodic d.zeeman P) :
    ∃ v : ℝ → Cartesian, AnalyticAt ℝ v 0 ∧ ∀ᶠ r in 𝓝 0, v r ⬝ᵥ v r = 1 ∧
      Function.Periodic (fun t => transport (scaled d r).zeeman (scaled_cont hc r) t (v r)) P := by
  let A (r : ℝ) : Matrix Spin Spin ℝ := 1 - rot d hc P r
  have hana (i j : Spin) : AnalyticAt ℝ (fun r => A r i j) 0 :=
    analyticAt_const.sub (analytic_rot hc hP.le ⟨hP.le, le_rfl⟩ i j)
  have hs (r : ℝ) : (A r).det = 0 := by
    obtain ⟨v, hv, h⟩ := exists_periodic_director _ (scaled_cont hc r) (periodic_scaled hp r)
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v, fun h₀ => by simp [h₀] at hv, ?_⟩
    change (1 - frame _ _ P) *ᵥ v = 0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, frame_action, sub_eq_zero]
    simpa using (h 0).symm
  obtain ⟨w, hw, hw₀, hker⟩ := Matrix.exists_analytic_kernel A hana (Eventually.of_forall hs)
  let N := fun r => w r ⬝ᵥ w r
  have hn : AnalyticAt ℝ N 0 := Finset.univ.analyticAt_fun_sum fun i _ =>
    (analyticAt_pi_iff.mp hw i).mul (analyticAt_pi_iff.mp hw i)
  have hn₀ : 0 < N 0 := dot_pos hw₀
  have hroot := (Real.contDiffAt_sqrt (n := ω) hn₀.ne').analyticAt.comp hn
  let c := fun r => (Real.sqrt (N r))⁻¹
  have hc' : AnalyticAt ℝ c 0 := hroot.inv (Real.sqrt_pos.mpr hn₀).ne'
  refine ⟨fun r => c r • w r, hc'.smul hw, ?_⟩
  have hpos : ∀ᶠ r in 𝓝 0, 0 < N r := hn.continuousAt (lt_mem_nhds hn₀)
  filter_upwards [hker, hpos] with r hr hr₀
  have hfix : transport (scaled d r).zeeman (scaled_cont hc r) P (w r) = w r := by
    change (1 - frame _ _ P) *ᵥ w r = 0 at hr
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, frame_action, sub_eq_zero] at hr
    exact hr.symm
  constructor
  · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← sq, c, inv_pow,
      Real.sq_sqrt hr₀.le, N, inv_mul_cancel₀ hr₀.ne']
  · intro t
    change transport _ _ (t + P) (c r • w r) = _
    rw [transport_add_period _ _ (periodic_scaled hp r), ← frame_action _ _ (c r • w r) P,
      Matrix.mulVec_smul, frame_action, hfix]

/-! ## B. The branch of nonlinear condensates -/

/-- The propagated spinor coefficient is analytic in amplitude at any time in the period,
including for parameter-dependent initial directors. -/
lemma analytic_coeff {d : Drive} (hc : Continuous d.zeeman) {v : ℝ → Cartesian}
    (hv : AnalyticAt ℝ v 0) {P t : ℝ} (hP : 0 ≤ P) (ht : t ∈ Icc 0 P) (μ : ℝ) (i : Spin) :
    AnalyticAt ℝ (fun r => coeff (scaled d r) (scaled_cont hc r) (v r) μ t i) 0 := by
  have he (r : ℝ) : transport (scaled d r).zeeman (scaled_cont hc r) t (v r) i =
      ∑ j, rot d hc t r i j * v r j := congrFun (frame_action _ _ _ _).symm i
  have ha : AnalyticAt ℝ
      (fun r => ∑ j, rot d hc t r i j * v r j) 0 := Finset.univ.analyticAt_fun_sum fun j _ =>
    (analytic_rot hc hP ht i j).mul (analyticAt_pi_iff.mp hv j)
  simp only [coeff, he]
  exact analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp ha)

/-- Every stationary scalar orbital continues along an amplitude-analytic choice of
initial spinors. Each nearby amplitude gives an all-time strong solution with the same
orbital phase per period. Neither a frequency gap nor a nonzero mean drive is assumed. -/
lemma exists_polar_branch {d : Drive} {φ : Wave → ℂ} {f : Profile} {μ : ℝ}
    (h : IsStationary d μ φ f) (hf : f ≠ 0) (hc : Continuous d.zeeman) {P : ℝ}
    (hP : 0 < P) (hp : Function.Periodic d.zeeman P) :
    ∃ v : ℝ → Cartesian, AnalyticAt ℝ v 0 ∧
      (∀ t ∈ Icc 0 P, ∀ i, AnalyticAt ℝ (fun r => coeff (scaled d r) (scaled_cont hc r)
        (v r) μ t i) 0) ∧ ∀ᶠ r in 𝓝 0,
      let a := coeff (scaled d r) (scaled_cont hc r) (v r) μ
      v r ⬝ᵥ v r = 1 ∧
        (∀ t, IsStrongAt (scaled d r) (fun s x i => a s i * φ x) (fun s i => a s i • f) t) ∧
        (∃ i, a 0 i • f ≠ 0) ∧ (∀ t x i, a (t + P) i * φ x = phase μ P * (a t i * φ x)) ∧
        ∀ t x, ∑ i, ‖a t i * φ x‖ ^ 2 = ‖φ x‖ ^ 2 := by
  obtain ⟨v, hv, hh⟩ := exists_analytic_director hc hP hp
  refine ⟨v, hv, fun _ ht i => analytic_coeff hc hv hP.le ht μ i, ?_⟩
  filter_upwards [hh] with r hr
  obtain ⟨hu, ht⟩ := hr
  have hs : IsStationary (scaled d r) μ φ f :=
    ⟨h.integrable, h.force_integrable, h.represents, h.equation⟩
  exact ⟨hu, hs.periodic_solution hf (scaled_cont hc r) hu ht⟩

/-- For a waveform antisymmetric about its midpoint, the branch passes through any
prescribed unit polar director and exists for all amplitudes. -/
lemma reflected_branch {d : Drive} {φ : Wave → ℂ} {f : Profile} {μ : ℝ}
    (h : IsStationary d μ φ f) (hf : f ≠ 0) (hc : Continuous d.zeeman) {P : ℝ}
    (hp : Function.Periodic d.zeeman P) (hr : ∀ t, d.zeeman (P - t) = -d.zeeman t)
    {v : Cartesian} (hv : v ⬝ᵥ v = 1) (r : ℝ) :
    let a := coeff (scaled d r) (scaled_cont hc r) v μ
    (∀ t, IsStrongAt (scaled d r) (fun s x i => a s i * φ x) (fun s i => a s i • f) t) ∧
      (∃ i, a 0 i • f ≠ 0) ∧ (∀ t x i, a (t + P) i * φ x = phase μ P * (a t i * φ x)) ∧
      ∀ t x, ∑ i, ‖a t i * φ x‖ ^ 2 = ‖φ x‖ ^ 2 := by
  have hs : IsStationary (scaled d r) μ φ f :=
    ⟨h.integrable, h.force_integrable, h.represents, h.equation⟩
  have hfix := transport_reflected_period (scaled d r).zeeman (scaled_cont hc r) (P := P)
    (fun s => by simp [scaled, hr s, smul_neg]) v
  exact hs.periodic_solution hf (scaled_cont hc r) hv fun t =>
    (transport_add_period _ _ (periodic_scaled hp r) v t).trans (congrArg _ hfix)

/-! ## C. Selection by the integrated field -/

/-- The first-order return condition for a small-amplitude branch is determined by the
integrated field, even when successive fields do not commute. -/
lemma mean_cross_eq_zero {d : Drive} (hc : Continuous d.zeeman) {P : ℝ} (hP : 0 < P)
    {v : ℝ → Cartesian} (hv : ContinuousAt v 0)
    (hb : ∀ᶠ r in 𝓝 0, v r ⬝ᵥ v r = 1 ∧
      transport (scaled d r).zeeman (scaled_cont hc r) P (v r) = v r) :
    crossProduct (∫ t in 0..P, d.zeeman t) (v 0) = 0 := by
  let u (r t : ℝ) := transport (scaled d r).zeeman (scaled_cont hc r) t (v r)
  let G (r t : ℝ) := crossL (d.zeeman t) (u r t)
  have hd (r t : ℝ) : HasDerivAt (u r) (r • G r t) t := by
    simpa [G, u, scaled, crossL] using transport_deriv (scaled d r).zeeman _ (v r) t
  have hu (r : ℝ) : Continuous (u r) :=
    continuous_iff_continuousAt.mpr fun t => (hd r t).continuousAt
  have hg (r : ℝ) : Continuous (G r) := (crossL.continuous.comp hc).clm_apply (hu r)
  have h₀ (t : ℝ) : u 0 t = v 0 := by
    have hconst := is_const_of_deriv_eq_zero (fun s => (hd 0 s).differentiableAt)
      (fun s => by simpa only [zero_smul] using (hd 0 s).deriv) t 0
    simpa [u] using hconst
  have hlim {t : ℝ} (ht : t ∈ Icc 0 P) : ContinuousAt (fun r => u r t) 0 := by
    apply continuousAt_pi.mpr
    intro i
    have he (r : ℝ) : u r t i = ∑ j, rot d hc t r i j * v r j :=
      congrFun (frame_action _ _ _ _).symm i
    simp only [he]
    have hterm (j : Spin) := (analytic_rot hc hP.le ht i j).continuousAt.mul
      ((continuousAt_pi.mp hv) j)
    simpa only [Fin.sum_univ_three, Pi.mul_def, Pi.add_def] using
      ((hterm 0).add (hterm 1)).add (hterm 2)
  have hunit {w : Cartesian} (hw : w ⬝ᵥ w = 1) : ‖w‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    have hi : w i ^ 2 ≤ 1 := by
      rw [← hw]
      simpa only [dotProduct, ← sq] using
        (Finset.single_le_sum (f := fun j => w j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (w i + 1), sq_nonneg (w i - 1)]
  have hgint := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := 0) (b := P) (l := 𝓝 (0 : ℝ)) (F := G)
    (f := fun s => crossL (d.zeeman s) (v 0)) (fun s => ‖crossL (d.zeeman s)‖)
    (Eventually.of_forall fun r => (hg r).aestronglyMeasurable)
    (hb.mono fun r hr => Eventually.of_forall fun t _ => by
      have he := (transport_dot (scaled d r).zeeman (scaled_cont hc r) (v r) (v r) t).trans hr.1
      simpa only [mul_one] using ((crossL (d.zeeman t)).le_opNorm (u r t)).trans
        (mul_le_mul_of_nonneg_left (hunit he) (norm_nonneg _)))
    ((crossL.continuous.comp hc).norm.intervalIntegrable 0 P)
    (Eventually.of_forall fun s hs => by
      rw [uIoc_of_le hP.le] at hs
      have ht := (crossL (d.zeeman s)).continuous.continuousAt.comp (hlim ⟨hs.1.le, hs.2⟩)
      change Tendsto (fun r => G r s) (𝓝 0) (𝓝 (crossL (d.zeeman s) (v 0)))
      rw [← h₀ s]
      exact ht)
  have he : ∀ᶠ r in 𝓝[≠] (0 : ℝ), (∫ s in 0..P, G r s) = 0 := by
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hn
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := P)
      (fun t _ => hd r t) (((hg r).const_smul r).intervalIntegrable ..)
    rw [intervalIntegral.integral_smul, show u r P = v r from hr.2,
      show u r 0 = v r from transport_zero .., sub_self] at hi
    exact (smul_eq_zero.mp hi).resolve_left hn
  have hh := tendsto_nhds_unique (hgint.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))
  exact ((crossL.flip (v 0)).intervalIntegral_comp_comm (hc.intervalIntegrable 0 P)).symm.trans hh

private lemma parallel_of_cross_zero {m v : Cartesian} (hm : m ≠ 0) (h : crossProduct m v = 0) :
    ∃ a : ℝ, a • m = v := by
  have hn := mt crossProduct_ne_zero_iff_linearIndependent.mpr (not_ne_iff.mpr h)
  simpa [LinearIndependent.pair_iff' hm] using hn

/-- With nonzero integrated drive, the exact criterion for a prescribed unit polar director
to start an analytic periodic branch is alignment with that integrated field. -/
lemma prescribed_director_iff {d : Drive} (hc : Continuous d.zeeman) {P : ℝ} (hP : 0 < P)
    (hp : Function.Periodic d.zeeman P) (hm : (∫ t in 0..P, d.zeeman t) ≠ 0)
    {v₀ : Cartesian} (hv₀ : v₀ ⬝ᵥ v₀ = 1) :
    (∃ v : ℝ → Cartesian, AnalyticAt ℝ v 0 ∧ v 0 = v₀ ∧ ∀ᶠ r in 𝓝 0, v r ⬝ᵥ v r = 1 ∧
      Function.Periodic (fun t => transport (scaled d r).zeeman (scaled_cont hc r) t (v r)) P) ↔
      crossProduct (∫ t in 0..P, d.zeeman t) v₀ = 0 := by
  have ret {v : ℝ → Cartesian} (h : ∀ᶠ r in 𝓝 0, v r ⬝ᵥ v r = 1 ∧
      Function.Periodic (fun t => transport (scaled d r).zeeman (scaled_cont hc r) t (v r)) P) :
      ∀ᶠ r in 𝓝 0, v r ⬝ᵥ v r = 1 ∧
        transport (scaled d r).zeeman (scaled_cont hc r) P (v r) = v r :=
    h.mono fun r hr => ⟨hr.1, by simpa using hr.2 0⟩
  constructor
  · rintro ⟨v, hv, rfl, hh⟩
    exact mean_cross_eq_zero hc hP hv.continuousAt (ret hh)
  · intro hcross
    obtain ⟨w, hw, hh⟩ := exists_analytic_director hc hP hp
    obtain ⟨a, ha⟩ := parallel_of_cross_zero hm (mean_cross_eq_zero hc hP hw.continuousAt (ret hh))
    obtain ⟨b, hb⟩ := parallel_of_cross_zero hm hcross
    have hu := (mem_of_mem_nhds hh).1
    have ha₀ : a ≠ 0 := by rintro rfl; simp [← ha] at hu
    let c := b / a
    have hcw : c • w 0 = v₀ := by rw [← ha, smul_smul, div_mul_cancel₀ _ ha₀, hb]
    have hc₂ : c * c = 1 := by
      rw [← hcw, smul_dotProduct, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul, mul_one] at hv₀
      exact hv₀
    refine ⟨fun r => c • w r, (analyticAt_const (v := c)).smul hw, hcw, ?_⟩
    filter_upwards [hh] with r hr
    refine ⟨by simp only [smul_dotProduct, dotProduct_smul, hr.1, smul_eq_mul, mul_one, hc₂], ?_⟩
    intro t
    change transport _ _ (t + P) (c • w r) = transport _ _ t (c • w r)
    simp only [← frame_action, Matrix.mulVec_smul]
    exact congrArg (c • ·) <|
      (frame_action _ _ _ _).trans ((hr.2 t).trans (frame_action _ _ _ _).symm)

/-- For nonzero integrated drive this is the return criterion for the actual strong
polar states, allowing the relative phase to be chosen independently at each amplitude. -/
lemma prescribed_condensate_iff {d : Drive} {φ : Wave → ℂ} {f : Profile} {μ : ℝ}
    (h : IsStationary d μ φ f) (hf : f ≠ 0) (hc : Continuous d.zeeman) {P : ℝ} (hP : 0 < P)
    (hp : Function.Periodic d.zeeman P) (hm : (∫ t in 0..P, d.zeeman t) ≠ 0)
    {v₀ : Cartesian} (hv₀ : v₀ ⬝ᵥ v₀ = 1) :
    (∃ v : ℝ → Cartesian, AnalyticAt ℝ v 0 ∧ v 0 = v₀ ∧ ∀ᶠ r in 𝓝 0,
      let a := coeff (scaled d r) (scaled_cont hc r) (v r) μ
      v r ⬝ᵥ v r = 1 ∧
        (∀ t, IsStrongAt (scaled d r) (fun s x i => a s i * φ x) (fun s i => a s i • f) t) ∧
        ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ t x i, a (t + P) i * φ x = ζ * (a t i * φ x)) ↔
      crossProduct (∫ t in 0..P, d.zeeman t) v₀ = 0 := by
  have hφ : ∃ x, φ x ≠ 0 := by
    by_contra! hz
    apply hf
    apply Lp.ext
    filter_upwards [h.represents, Lp.coeFn_zero ℂ _ kineticMeasure] with k hk he
    calc
      f k = _ := hk
      _ = 0 := by simp [Real.fourier_eq, hz]
      _ = _ := he.symm
  constructor
  · rintro ⟨v, hv, rfl, hh⟩
    let T (r : ℝ) := transport (scaled d r).zeeman (scaled_cont hc r) P (v r)
    have ht : ContinuousAt T 0 := by
      apply continuousAt_pi.mpr
      intro i
      have hh' := Complex.continuous_re.continuousAt.comp
        (analytic_coeff hc hv hP.le ⟨hP.le, le_rfl⟩ 0 i).continuousAt
      simpa [T, coeff, phase, Function.comp_def] using hh'
    have ht₀ : T 0 = v 0 := by
      let u := fun s => transport (scaled d 0).zeeman (scaled_cont hc 0) s (v 0)
      have hd (s : ℝ) : HasDerivAt u 0 s := by
        simpa [u, scaled] using transport_deriv (scaled d 0).zeeman (scaled_cont hc 0) (v 0) s
      simpa [T, u] using is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
        (fun s => (hd s).deriv) P 0
    have hn : ∀ᶠ r in 𝓝 0, T r + v r ≠ 0 := by
      apply (ht.add hv.continuousAt).eventually_ne
      change T 0 + v 0 ≠ 0
      rw [ht₀, ← two_smul ℝ]
      exact smul_ne_zero (by norm_num) (fun hz => by simp [hz] at hv₀)
    apply mean_cross_eq_zero hc hP hv.continuousAt
    filter_upwards [hh, hn] with r hr hn'
    obtain ⟨hu, _, ζ, hζ, hrel⟩ := hr
    have hv' : v r ≠ 0 := fun hz => by simp [hz] at hu
    have hret :=
      (relative_periodic_iff (scaled_cont hc r) (periodic_scaled hp r) hv' hφ μ hζ).mp hrel
    rcases hret with
      ⟨hfix, _⟩ | ⟨hflip, _⟩
    · exact ⟨hu, hfix⟩
    · exact False.elim (hn' ((congrArg (· + v r) hflip).trans (neg_add_cancel _)))
  · intro he
    obtain ⟨v, hv, hv₀', hh⟩ := (prescribed_director_iff hc hP hp hm hv₀).mpr he
    refine ⟨v, hv, hv₀', ?_⟩
    filter_upwards [hh] with r hr
    have hs : IsStationary (scaled d r) μ φ f :=
      ⟨h.integrable, h.force_integrable, h.represents, h.equation⟩
    obtain ⟨hstrong, _, hrel, _⟩ := hs.periodic_solution hf (scaled_cont hc r) hr.1 hr.2
    exact ⟨hr.1, hstrong, phase μ P, by simp [phase, Complex.norm_exp, Complex.mul_re], hrel⟩

end ColdAtoms.DipolarPolarBranch
