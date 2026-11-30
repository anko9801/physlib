/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarEuclidean
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic.FunProp

/-!
# Fast periodic modulation of the three-dimensional spinor Gross–Pitaevskii flow

Nonzero temporal Fourier modes average out on a common local interval for Fourier-integrable data.

## i. Overview

The free kinetic propagator and the cubic convolution vertices act on continuous three-dimensional
momentum space. A finite sum of oscillatory vertices drives the spinor. The primitive of the
forcing along the averaged solution tends uniformly to zero by the Banach-valued Riemann–Lebesgue
lemma. A uniform local Picard estimate then controls the difference of the nonlinear solutions.

## ii. Key results

- `primitive_uniform` controls the oscillatory Bochner integral with moving upper endpoint.
- `exists_solutions_average` gives a common existence interval and uniform convergence.
- `solution_unique` gives uniqueness among all continuous mild solutions on the interval.

## iii. Table of contents

- A. Oscillatory time integrals
- B. Driven spinor dynamics

## iv. References

- D. Baillie and P. B. Blakie, *Rotational tuning of the dipole-dipole interaction in a Bose
  gas of magnetic atoms*. https://arxiv.org/abs/1906.06115
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarFastRotation

open DipolarEuclidean Filter Set Metric MeasureTheory
open scoped FourierTransform Topology NNReal

/-! ## A. Oscillatory time integrals -/

/-- The temporal Fourier phase at signed frequency `d * ω` in cycles per unit time. -/
def phase (d ω t : ℝ) : ℂ := 𝐞 (-(t * (d * ω)))

private lemma phase_continuous (d ω : ℝ) : Continuous (phase d ω) :=
  continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))

private lemma phase_norm (d ω t : ℝ) : ‖phase d ω t‖ = 1 := Circle.norm_coe _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma primitive_pointwise {d : ℝ} (hd : d ≠ 0) (f : ℝ → E) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun ω => ∫ s in 0..t, phase d ω s • f s) atTop (𝓝 0) := by
  have hω : Tendsto (fun ω : ℝ => d * ω) atTop (cocompact ℝ) := by
    rcases lt_or_gt_of_ne hd with h | h
    · exact ((tendsto_const_mul_atBot_of_neg h).2 tendsto_id).mono_right atBot_le_cocompact
    · exact ((tendsto_const_mul_atTop_of_pos h).2 tendsto_id).mono_right atTop_le_cocompact
  have h := (Real.tendsto_integral_exp_smul_cocompact ((Ioc 0 t).indicator f)).comp hω
  convert h using 1
  funext ω
  rw [intervalIntegral.integral_of_le ht, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  apply ae_of_all
  intro s
  by_cases hs : s ∈ Ioc 0 t <;> simp [hs, phase, Circle.smul_def]

/-- Oscillatory primitives tend to zero uniformly up to a moving endpoint on a compact
forward interval. Continuity of the amplitude suffices without a time derivative. -/
lemma primitive_uniform {d T : ℝ} (hd : d ≠ 0) (hT : 0 ≤ T) (f : ℝ → E) (hf : Continuous f) :
    TendstoUniformlyOn (fun ω t => ∫ s in 0..t, phase d ω s • f s)
      (fun _ => 0) atTop (Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 T) hf.continuousOn
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
    Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  let r := ε / (2 * (M + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨ball x r ∩ Icc 0 T, inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr))
    self_mem_nhdsWithin, ?_⟩
  have hxlim := (primitive_pointwise hd f hx.1).norm
  filter_upwards [hxlim.eventually (gt_mem_nhds (show ‖(0 : E)‖ < ε / 2 by simpa))] with ω hω
  intro y hy
  have hc : Continuous (fun s => phase d ω s • f s) := (phase_continuous d ω).smul hf
  have hdiff := intervalIntegral.integral_interval_sub_left (μ := volume)
    (hc.intervalIntegrable 0 y) (hc.intervalIntegrable 0 x)
  have hh : ‖∫ s in x..y, phase d ω s • f s‖ ≤ M * |y - x| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [norm_smul, phase_norm, one_mul]
    exact hM s (uIcc_subset_Icc hx hy.2 (uIoc_subset_uIcc hs))
  have hdist : |y - x| < r := hy.1
  have hsmall : M * |y - x| < ε / 2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * (M + 1))).mp hdist
    nlinarith [abs_nonneg (y - x)]
  rw [dist_zero_left]
  rw [← sub_add_cancel (∫ s in 0..y, phase d ω s • f s) (∫ s in 0..x, phase d ω s • f s)]
  exact (norm_add_le _ _).trans_lt (by rw [hdiff]; linarith)

/-! ## B. Driven spinor dynamics -/

variable {J : Type*} [Fintype J]

/-- Temporal weight of one cubic vertex. Averaging retains exactly its zero-frequency part. -/
def weight (drive : Option ℝ) (d t : ℝ) : ℂ :=
  if d = 0 then 1 else drive.elim 0 (fun ω => phase d ω t)

lemma weight_norm_le (drive : Option ℝ) (d t : ℝ) : ‖weight drive d t‖ ≤ 1 := by
  by_cases h : d = 0 <;> cases drive <;> simp [weight, h, phase_norm]

lemma weight_continuous (drive : Option ℝ) (d : ℝ) : Continuous (weight drive d) := by
  unfold weight
  by_cases h : d = 0 <;> cases drive <;> simp [h, phase_continuous, continuous_const]

/-- Driven cubic vector field in the interaction picture of the free Schrödinger evolution. -/
def field (κ : ℝ) (m : J → Coupling) (d : J → ℝ) (drive : Option ℝ) (t : ℝ) (a : State) :=
  ∑ j, weight drive (d j) t • rhs κ (m j) t a

private lemma along (κ : ℝ) (m : J → Coupling) (d : J → ℝ) (drive : Option ℝ)
    {u : ℝ → State} (hu : Continuous u) : Continuous (fun s => field κ m d drive s (u s)) := by
  apply continuous_finsetSum
  intro j _
  exact (weight_continuous drive _).smul
    (continuousOn_univ.mp (rhs_along_continuousOn κ _ hu.continuousOn))

private lemma field_bound (κ : ℝ) (m : J → Coupling) (d : J → ℝ) (drive : Option ℝ) (t : ℝ)
    {A : ℝ≥0} {u : State} (hu : u ∈ closedBall (0 : State) A) :
    ‖field κ m d drive t u‖ ≤ (∑ j, (bound (m j) : ℝ)) * (A : ℝ) ^ 3 := by
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (weight_norm_le ..)).trans (norm_rhs_le le_rfl hu)

private lemma field_lipschitz (κ : ℝ) (m : J → Coupling) (d : J → ℝ) (drive : Option ℝ) (A : ℝ≥0)
    (t : ℝ) : LipschitzOnWith (∑ j, 3 * bound (m j) * A ^ 2) (field κ m d drive t)
      (closedBall (0 : State) A) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro u hu v hv
  rw [dist_eq_norm, field, field, ← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [← smul_sub, norm_smul, ← dist_eq_norm]
  exact (mul_le_of_le_one_left dist_nonneg (weight_norm_le ..)).trans
    ((rhs_lipschitz κ (m j) A t).dist_le_mul u hu v hv)

/-- Duhamel equation for the spinor, written with the free kinetic propagator factored
out of the time integral. Each vertex uses the continuous three-dimensional convolutions. -/
def IsDrivenSolution (κ : ℝ) (m : J → Coupling) (d : J → ℝ) (drive : Option ℝ) (a : State)
    (T : ℝ) (u : ℝ → State) : Prop :=
  ContinuousOn u (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
    u t = evolve κ t (a + ∫ s in 0..t, field κ m d drive s (evolve κ (-s) (u s)))

private structure Path (F : ℝ → State → State) (a : State) (T : ℝ) (A : ℝ≥0) where
  path : ℝ → State
  cont : Continuous path
  bounded : ∀ t ∈ Icc 0 T, path t ∈ closedBall (0 : State) A
  integral : ∀ t ∈ Icc 0 T, path t = a + ∫ s in 0..t, F s (path s)

private lemma exists_path (F : ℝ → State → State) (a : State) {T : ℝ} (hT : 0 < T)
    {L K : ℝ≥0} (hL : (L : ℝ) * T ≤ 1) (hc : ∀ x, Continuous (fun t => F t x))
    (hK : ∀ t, LipschitzOnWith K (F t) (closedBall (0 : State) (‖a‖₊ + 1)))
    (hb : ∀ t x, x ∈ closedBall (0 : State) (‖a‖₊ + 1) → ‖F t x‖ ≤ L) :
    Nonempty (Path F a T (‖a‖₊ + 1)) := by
  let A := ‖a‖₊ + 1
  let t₀ : Icc 0 T := ⟨0, le_rfl, hT.le⟩
  have hp : IsPicardLindelof F t₀ 0 A ‖a‖₊
      L K := by
    refine ⟨fun t _ => hK t, fun x _ => (hc x).continuousOn, fun t _ x hx => hb t x hx, ?_⟩
    · simpa [t₀, A, hT.le] using hL
  have ha : a ∈ closedBall (0 : State) ‖a‖₊ := by simp
  obtain ⟨u, hu⟩ := ODE.FunSpace.exists_isFixedPt_next hp ha
  refine ⟨⟨u.compProj, u.continuous_compProj, fun _ _ => u.compProj_mem_closedBall hp.mul_max_le,
    fun t ht => ?_⟩⟩
  exact (u.compProj_of_mem ht).trans ((ODE.FunSpace.isFixedPt_next_iff hp ha).mp hu ⟨t, ht⟩)



/-- Oscillatory averaging for finitely many continuous, time-dependent interaction profiles. -/
lemma vertex_forcing_small (d : J → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (R : J → ℝ → State) (hcR : ∀ j, Continuous (R j)) :
    TendstoUniformlyOn (fun ω t => ∫ s in 0..t,
        (∑ j, weight (some ω) (d j) s • R j s) - ∑ j, weight none (d j) s • R j s)
      (fun _ => 0) atTop (Icc 0 T) := by
  classical
  let H (j : J) (ω t : ℝ) := (weight (some ω) (d j) t - weight none (d j) t) • R j t
  have hc (j : J) (ω : ℝ) : Continuous (H j ω) :=
    ((weight_continuous _ _).sub (weight_continuous _ _)).smul
      (hcR j)
  have h (j : J) : TendstoUniformlyOn (fun ω t => ∫ s in 0..t, H j ω s) (fun _ => 0) atTop
      (Icc 0 T) := by
    by_cases he : d j = 0
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      exact Eventually.of_forall fun ω t _ => by simpa [H, weight, he]
    · rw [Metric.tendstoUniformlyOn_iff]
      have hlim := primitive_uniform he hT (R j)
        (hcR j)
      have hmetric := Metric.tendstoUniformlyOn_iff.mp hlim
      have hreal : (NormedSpace.complexToReal : NormedSpace ℝ State) =
          (inferInstance : NormedSpace ℝ State) := by
        apply NormedSpace.ext
        funext r x
        exact algebraMap_smul ℂ r x
      rw [hreal] at hmetric
      simpa [H, weight, he] using hmetric
  have hs (s : Finset J) : TendstoUniformlyOn (fun ω t => ∑ j ∈ s, ∫ x in 0..t, H j ω x)
      (fun _ => 0) atTop (Icc 0 T) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      exact Eventually.of_forall fun ω t _ => by simpa
    | insert j s hj ih => simpa [hj, Pi.add_def] using (h j).add ih
  convert hs Finset.univ using 1
  funext ω t
  simp only [← Finset.sum_sub_distrib, ← sub_smul]
  exact intervalIntegral.integral_finsetSum fun j _ => (hc j ω).intervalIntegrable _ _

private lemma compare {T : ℝ} {F G : ℝ → State → State} {a : State} {A K : ℝ≥0}
    (u : Path F a T A) (v : Path G a T A) (hT : 0 < T) (hK : (K : ℝ) * T ≤ 1 / 2)
    (hF : ∀ {w : ℝ → State}, Continuous w → Continuous (fun t => F t (w t)))
    (hG : ∀ {w : ℝ → State}, Continuous w → Continuous (fun t => G t (w t)))
    (hLip : ∀ t, LipschitzOnWith K (F t) (closedBall (0 : State) A))
    {ε : ℝ} (hε : ∀ t ∈ Icc 0 T, ‖∫ s in 0..t, F s (v.path s) - G s (v.path s)‖ < ε) :
    ∀ t ∈ Icc 0 T, dist (u.path t) (v.path t) < 2 * ε := by
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT.le⟩
    (u.cont.dist v.cont).continuousOn
  let D := dist (u.path r) (v.path r)
  have hdiff : u.path r - v.path r =
      (∫ s in 0..r, F s (u.path s) - F s (v.path s)) +
        ∫ s in 0..r, F s (v.path s) - G s (v.path s) := by
    rw [intervalIntegral.integral_sub ((hF u.cont).intervalIntegrable _ _)
      ((hF v.cont).intervalIntegrable _ _),
      intervalIntegral.integral_sub ((hF v.cont).intervalIntegrable _ _)
      ((hG v.cont).intervalIntegrable _ _)]
    rw [u.integral r hr, v.integral r hr]
    abel
  have hi : ‖∫ s in 0..r, F s (u.path s) - F s (v.path s)‖ ≤ ((K : ℝ) * D) * r := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := (K : ℝ) * D) ?_).trans
    · simp [abs_of_nonneg hr.1]
    · intro s hs
      have hs' : s ∈ Icc 0 T := uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hr (uIoc_subset_uIcc hs)
      rw [← dist_eq_norm]
      exact ((hLip s).dist_le_mul _ (u.bounded _ hs') _
        (v.bounded _ hs')).trans (mul_le_mul_of_nonneg_left (hmax hs') K.2)
  have hD : D < ((K : ℝ) * D) * r + ε := by
    have he : D = ‖u.path r - v.path r‖ := dist_eq_norm ..
    nth_rw 1 [he, hdiff]
    exact (norm_add_le _ _).trans_lt (add_lt_add_of_le_of_lt hi (hε r hr))
  have hKr : (K : ℝ) * r ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hr.2 K.2).trans hK
  have hmul := mul_le_mul_of_nonneg_right hKr (show 0 ≤ D from dist_nonneg)
  intro t ht
  exact (hmax ht).trans_lt (by change D < _; nlinarith)

/-- Duhamel identity with an extra stationary spatial potential in the kinetic interaction
picture. The same potential acts in the full and averaged equations. -/
def IsTrappedSolution (V : ℝ → State → State) (κ : ℝ) (m : J → Coupling) (d : J → ℝ)
    (drive : Option ℝ) (a : State) (T : ℝ) (u : ℝ → State) : Prop :=
  ContinuousOn u (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, u t = evolve κ t (a + ∫ s in 0..t,
    (V s + field κ m d drive s) (evolve κ (-s) (u s)))

/-- Uniform local solutions of a family of interaction-picture equations with a vanishing
oscillatory primitive along each fixed continuous trajectory. -/
lemma exists_averaging_paths (F : Option ℝ → ℝ → State → State) (a : State) (L K : ℝ≥0)
    (hc : ∀ o {w : ℝ → State}, Continuous w → Continuous (fun t => F o t (w t)))
    (hK : ∀ o t, LipschitzOnWith K (F o t) (closedBall (0 : State) (‖a‖₊ + 1)))
    (hb : ∀ o t x, x ∈ closedBall (0 : State) (‖a‖₊ + 1) → ‖F o t x‖ ≤ L)
    (hforce : ∀ {T : ℝ}, 0 ≤ T → ∀ w : ℝ → State, Continuous w →
      TendstoUniformlyOn (fun ω t => ∫ s in 0..t, F (some ω) s (w s) - F none s (w s))
        (fun _ => 0) atTop (Icc 0 T)) :
    ∃ T > 0, ∃ u : Option ℝ → ℝ → State,
      (∀ o, Continuous (u o) ∧ ∀ t ∈ Icc 0 T, u o t = a + ∫ s in 0..t, F o s (u o s)) ∧
      TendstoUniformlyOn (fun ω => u (some ω)) (u none) atTop (Icc 0 T) := by
  let T : ℝ := 1 / (2 * (L + K + 1))
  have hT : 0 < T := by dsimp [T]; positivity
  have hl : (L : ℝ) * T ≤ 1 := by
    dsimp only [T]; rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
    linarith [L.coe_nonneg, K.coe_nonneg]
  have hk : (K : ℝ) * T ≤ 1 / 2 := by
    dsimp only [T]; rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [L.coe_nonneg]
  let P (o : Option ℝ) := (exists_path (F o) a hT hl (fun _ => hc o continuous_const)
    (hK o) (hb o)).some
  refine ⟨T, hT, fun o => (P o).path, fun o => ⟨(P o).cont, (P o).integral⟩, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h := Metric.tendstoUniformlyOn_iff.mp (hforce hT.le (P none).path (P none).cont)
    (ε / 2) (by positivity)
  filter_upwards [h] with ω hω
  intro t ht
  rw [dist_comm]
  have herr (x : ℝ) (hx : x ∈ Icc 0 T) :
      ‖∫ s in 0..x, F (some ω) s ((P none).path s) - F none s ((P none).path s)‖ < ε / 2 := by
    simpa only [dist_zero_left] using hω x hx
  have he := compare (P (some ω)) (P none) hT hk (fun hw => hc _ hw) (fun hw => hc _ hw)
    (hK _) herr t ht
  linarith

/-- Averaging of time-dependent cubic vertices with a common bound and local Lipschitz
constants. In lens coordinates the vertex can vary in both kinetic phase and dipolar symbol. -/
lemma cubic_paths (R : J → ℝ → State → State) (d : J → ℝ) (B : J → ℝ≥0) (a : State)
    (hc : ∀ j {w : ℝ → State}, Continuous w → Continuous (fun t => R j t (w t)))
    (hL : ∀ j t (A : ℝ≥0), LipschitzOnWith (3 * B j * A ^ 2) (R j t) (closedBall 0 A))
    (hb : ∀ j t (A : ℝ≥0) x, x ∈ closedBall (0 : State) A → ‖R j t x‖ ≤ B j * (A : ℝ) ^ 3) :
    ∃ T > 0, ∃ u : Option ℝ → ℝ → State,
      (∀ o, Continuous (u o) ∧ ∀ t ∈ Icc 0 T, u o t = a + ∫ s in 0..t,
        ∑ j, weight o (d j) s • R j s (u o s)) ∧
      TendstoUniformlyOn (fun ω => u (some ω)) (u none) atTop (Icc 0 T) := by
  let A := ‖a‖₊ + 1
  apply exists_averaging_paths (fun o t x => ∑ j, weight o (d j) t • R j t x) a
    (∑ j, B j * A ^ 3) (∑ j, 3 * B j * A ^ 2)
  · intro o w hw
    exact continuous_finsetSum _ fun j _ => (weight_continuous _ _).smul (hc j hw)
  · intro o t
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [dist_eq_norm, ← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← smul_sub, norm_smul, ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg (weight_norm_le ..)).trans
      ((hL j t A).dist_le_mul x hx y hy)
  · intro o t x hx
    rw [NNReal.coe_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (weight_norm_le ..)).trans (hb j t A x hx)
  · intro T ht w hw
    exact vertex_forcing_small d ht _ fun j => hc j hw

/-- Adding a common bounded Lipschitz background preserves local nonlinear averaging.
The hypotheses concern the background alone and are independent of the drive frequency. -/
lemma exists_trapped_average (V : ℝ → State → State) (κ : ℝ) (m : J → Coupling) (d : J → ℝ)
    (a : State) {B : ℝ≥0} (hV : ∀ {w : ℝ → State}, Continuous w → Continuous (fun t => V t (w t)))
    (hLip : ∀ t, LipschitzWith B (V t)) (hz : ∀ t, V t 0 = 0) :
    ∃ T > 0, ∃ (u : ℝ → State) (v : ℝ → ℝ → State), IsTrappedSolution V κ m d none a T u ∧
      (∀ ω, IsTrappedSolution V κ m d (some ω) a T (v ω)) ∧
      TendstoUniformlyOn v u atTop (Icc 0 T) := by
  let A := ‖a‖₊ + 1
  let L : ℝ≥0 := B * A + (∑ j, bound (m j)) * A ^ 3
  let K : ℝ≥0 := B + ∑ j, 3 * bound (m j) * A ^ 2
  let F (o : Option ℝ) (t : ℝ) := V t + field κ m d o t
  have hc (o) {w : ℝ → State} (hw : Continuous w) : Continuous (fun t => F o t (w t)) :=
    (hV hw).add (along κ m d o hw)
  have hK (o t) : LipschitzOnWith K (F o t) (closedBall (0 : State) A) :=
    (hLip t).lipschitzOnWith.add (field_lipschitz κ m d o A t)
  have hb (o t x) (hx : x ∈ closedBall (0 : State) A) : ‖F o t x‖ ≤ L := by
    have h := (hLip t).dist_le_mul x 0
    rw [hz, dist_zero_right, dist_zero_right] at h
    apply (norm_add_le _ _).trans
    simpa [L] using add_le_add (h.trans (mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.mp hx) B.coe_nonneg)) (field_bound κ m d o t hx)
  obtain ⟨T, hT, U, hU, hav⟩ := exists_averaging_paths F a L K (fun o _ hw => hc o hw) hK hb
    (by
      intro T ht v hv
      simpa only [F, Pi.add_apply, add_sub_add_left_eq_sub, field] using
        vertex_forcing_small d ht (fun j s => rhs κ (m j) s (v s))
          (fun j => continuousOn_univ.mp (rhs_along_continuousOn κ _ hv.continuousOn)))
  have hs (o) : IsTrappedSolution V κ m d o a T (fun t => evolve κ t (U o t)) := by
    refine ⟨((evolve_continuous κ).comp (continuous_id.prodMk (hU o).1)).continuousOn,
      fun t ht => ?_⟩
    simp only [evolve_group, neg_add_cancel, evolve_zero]
    exact congrArg (evolve κ t) ((hU o).2 t ht)
  refine ⟨T, hT, _, _, hs none, fun ω => hs (some ω), ?_⟩
  simpa only [Metric.tendstoUniformlyOn_iff, (evolve_isometry κ _).dist_eq] using! hav

/-- The spinors driven by finitely many temporal Fourier modes converge in the
three-dimensional Fourier Wiener norm, uniformly on a common positive time interval, to the
solution obtained by retaining only the zero modes. The initial state is arbitrary in this space. -/
lemma exists_solutions_average (κ : ℝ) (m : J → Coupling) (d : J → ℝ) (a : State) :
    ∃ T > 0, ∃ (u : ℝ → State) (v : ℝ → ℝ → State), IsDrivenSolution κ m d none a T u ∧
      (∀ ω, IsDrivenSolution κ m d (some ω) a T (v ω)) ∧
      TendstoUniformlyOn v u atTop (Icc 0 T) := by
  simpa [IsTrappedSolution, IsDrivenSolution] using
    exists_trapped_average (fun _ _ => 0) κ m d a (B := 0) (fun _ => continuous_const)
      (fun _ => LipschitzWith.const 0) (fun _ => rfl)

private lemma integral_extension {κ T : ℝ} {m : J → Coupling} {d : J → ℝ} {drive : Option ℝ}
    {W : ℝ → State → State} (hW : ∀ {w : ℝ → State}, Continuous w → Continuous (fun t => W t (w t)))
    {a : State} {u : ℝ → State} (hu : IsTrappedSolution W κ m d drive a T u) (hT : 0 ≤ T) :
    ∃ U : ℝ → State, U 0 = a ∧ Continuous U ∧
      EqOn u (fun t => evolve κ t (U t)) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, HasDerivAt U ((W t + field κ m d drive t) (U t)) t := by
  let P := fun s => evolve κ (-s) (u s)
  have hP : ContinuousOn P (Icc 0 T) := (evolve_continuous κ).comp_continuousOn'
    (continuous_neg.continuousOn.prodMk hu.1)
  let V := IccExtend hT ((Icc 0 T).domRestrict P)
  have hc : Continuous V := continuous_IccExtend_iff.mpr
    (continuousOn_iff_continuous_domRestrict.mp hP)
  have he (s : ℝ) (hs : s ∈ Icc 0 T) : V s = P s := IccExtend_of_mem _ _ hs
  let F := fun s => (W s + field κ m d drive s) (V s)
  have hF : Continuous F := (hW hc).add (along κ m d drive hc)
  let U := fun t => a + ∫ s in 0..t, F s
  have hder (t : ℝ) : HasDerivAt U (F t) t := (intervalIntegral.integral_hasDerivAt_right
    (hF.intervalIntegrable 0 t) (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt).const_add a
  have hpath (t : ℝ) (ht : t ∈ Icc 0 T) : u t = evolve κ t (U t) := by
    rw [hu.2 t ht]
    apply congrArg (fun z => evolve κ t (a + z))
    exact intervalIntegral.integral_congr fun s hs => by
      rw [show F s = (W s + field κ m d drive s) (V s) from rfl,
        he s (uIcc_subset_Icc ⟨le_rfl, hT⟩ ht hs)]
  refine ⟨U, by simp [U], continuous_iff_continuousAt.mpr (fun t => (hder t).continuousAt),
    fun _ ht => hpath _ ht, fun t ht => ?_⟩
  have hV : V t = U t := by
    rw [he t ht]
    simp only [P, hpath t ht, evolve_group, neg_add_cancel, evolve_zero]
  simpa only [F, hV] using hder t

/-- Any two continuous mild solutions with the same initial spinor coincide
on their common forward interval. This includes the averaged equation. -/
lemma trapped_solution_unique {κ T : ℝ} {m : J → Coupling} {d : J → ℝ} {drive : Option ℝ}
    {W : ℝ → State → State} {B : ℝ≥0} (hl : ∀ t, LipschitzWith B (W t))
    (hW : ∀ {w : ℝ → State}, Continuous w → Continuous (fun t => W t (w t)))
    {a : State} {u v : ℝ → State} (hu : IsTrappedSolution W κ m d drive a T u)
    (hv : IsTrappedSolution W κ m d drive a T v) (hT : 0 ≤ T) : EqOn u v (Icc 0 T) := by
  obtain ⟨U, hU, cU, eU, dU⟩ := integral_extension hW hu hT
  obtain ⟨V, hV, cV, eV, dV⟩ := integral_extension hW hv hT
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) cU.continuousOn
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) cV.continuousOn
  let A := (max M N).toNNReal
  have hA : max M N ≤ (A : ℝ) := Real.le_coe_toNNReal _
  have he := ODE_solution_unique_of_mem_Icc_right (s := fun _ => closedBall (0 : State) A)
    (fun t _ => (hl t).lipschitzOnWith.add (field_lipschitz κ m d drive A t)) cU.continuousOn
    (fun t ht => (dU t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => mem_closedBall_zero_iff.mpr
      ((hM t (Ico_subset_Icc_self ht)).trans ((le_max_left ..).trans hA)))
    cV.continuousOn (fun t ht => (dV t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => mem_closedBall_zero_iff.mpr
      ((hN t (Ico_subset_Icc_self ht)).trans ((le_max_right ..).trans hA)))
    (hU.trans hV.symm)
  intro t ht
  exact (eU ht).trans ((congrArg (evolve κ t) (he ht)).trans (eV ht).symm)

/-- Any two continuous mild solutions with the same initial spinor coincide
on their common forward interval. This includes the averaged equation. -/
lemma solution_unique {κ T : ℝ} {m : J → Coupling} {d : J → ℝ} {drive : Option ℝ}
    {a : State} {u v : ℝ → State} (hu : IsDrivenSolution κ m d drive a T u)
    (hv : IsDrivenSolution κ m d drive a T v) (hT : 0 ≤ T) : EqOn u v (Icc 0 T) := by
  apply trapped_solution_unique (κ := κ) (m := m) (d := d) (drive := drive) (a := a)
    (W := fun _ _ => 0) (B := 0) (fun _ => LipschitzWith.const 0)
    (fun _ => continuous_const) (hT := hT)
  · simpa [IsTrappedSolution, IsDrivenSolution] using hu
  · simpa [IsTrappedSolution, IsDrivenSolution] using hv

end ColdAtoms.DipolarFastRotation
