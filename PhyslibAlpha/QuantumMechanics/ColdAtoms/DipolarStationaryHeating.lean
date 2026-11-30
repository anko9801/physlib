/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarKineticHeating
public import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.StrongLaw
public import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Function.Floor

/-!
# Heating of a stationary kinetic-energy distribution

Finite mean kinetic energy and stroboscopic stationarity imply zero net rate almost surely.

## i. Overview

The sampled nonlinear amplitudes may be unbounded along a trajectory. Equal energy
distributions control the probability of a gain proportional to the number of periods.
A finite first moment makes these probabilities summable. No independence or ergodicity
of the repeated observations is needed.

## ii. Key results

- `stationary_net_rate` gives almost-sure convergence for full-amplitude spinor trajectories.
- `stationary_work_rate` identifies the same limit for the nonlinear GP interaction work.
- `invariant_work_rate` only needs integrability of the positive one-cycle gain under an
  invariant period map. Recurrence and summability of level crossings give the pathwise limit.
- `invariant_rate_all_times` extends this result to all real observation times using the
  absolute kinetic work during a cycle.

## iii. Table of contents

- A. Stationary tails and work
- B. Invariant ensembles with integrable positive work

## iv. References

- Mathlib, `ProbabilityTheory.tsum_prob_mem_Ioi_lt_top` and
  `MeasureTheory.ae_eventually_notMem`.
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarStationaryHeating

open MeasureTheory ProbabilityTheory Filter DipolarKineticHeating
open scoped Topology ENNReal

/-! ## A. Stationary tails and work -/

variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]

private lemma eventually_small {E : ℕ → Ω → ℝ} (hE : ∀ n x, 0 ≤ E n x)
    (hi : Integrable (E 0)) (hs : ∀ n, IdentDistrib (E n) (E 0) volume volume) {a : ℝ}
    (ha : 0 < a) : ∀ᵐ x, ∀ᶠ n : ℕ in atTop, E n x ≤ n / a := by
  have hp := tsum_prob_mem_Ioi_lt_top (hi.const_mul a)
    (show 0 ≤ fun x => a * E 0 x from fun x => mul_nonneg ha.le (hE 0 x))
  have H : (∑' n : ℕ, volume {x | a * E n x ∈ Set.Ioi (n : ℝ)}) < ∞ := by
    convert hp using 1
    congr 1
    funext n
    exact ((hs n).comp (u := fun y => a * y) (measurable_const.mul measurable_id)).measure_mem_eq
      measurableSet_Ioi
  filter_upwards [ae_eventually_notMem H.ne] with x hx
  filter_upwards [hx] with n hn
  apply (le_div_iff₀ ha).mpr
  simpa [mul_comm] using hn

private lemma marginal_sublinear {E : ℕ → Ω → ℝ} (hE : ∀ n x, 0 ≤ E n x)
    (hi : Integrable (E 0)) (hs : ∀ n, IdentDistrib (E n) (E 0) volume volume) :
    ∀ᵐ x, Tendsto (fun n : ℕ => E n x / n) atTop (𝓝 0) := by
  have h (k : ℕ) := eventually_small hE hi hs (a := (k : ℝ) + 1) (by positivity)
  filter_upwards [ae_all_iff.mpr h] with x hx
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt he
  filter_upwards [hx k, eventually_gt_atTop 0] with n hn hp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hE ..) (Nat.cast_nonneg _))]
  have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr hp
  apply lt_of_le_of_lt _ hk
  apply (div_le_iff₀ hnp).mpr
  simpa [div_eq_mul_inv, mul_comm] using hn

/-- For an ensemble with stationary kinetic marginal and a finite first moment,
the net heating rate of almost every finite-amplitude trajectory exists and equals zero. -/
lemma stationary_net_rate (u : Ω → ℝ → DipolarEuclidean.Spin → Profile) {P : ℝ} (hP : 0 < P)
    (hi : Integrable (fun x => kinetic (u x 0)))
    (hs : ∀ n : ℕ, IdentDistrib (fun x => kinetic (u x (n * P)))
      (fun x => kinetic (u x 0)) volume volume) :
    ∀ᵐ x, Tendsto (fun n : ℕ => (kinetic (u x (n * P)) - kinetic (u x 0)) / (n * P))
      atTop (𝓝 0) := by
  let E (n : ℕ) (x : Ω) := kinetic (u x (n * P))
  have hE (n x) : 0 ≤ E n x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  filter_upwards [marginal_sublinear hE (by simpa [E] using hi)
    (by simpa [E] using hs)] with x hz
  have h₀ : Tendsto (fun n : ℕ => kinetic (u x 0) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [Pi.div_def, Pi.sub_def, ← sub_div, ← div_mul_eq_div_div, sub_zero, zero_div, E]
    using (hz.sub h₀).div tendsto_const_nhds hP.ne'

/-- For strong GP trajectories the time-integrated three-dimensional kinetic power has
zero long-time mean almost surely under the same stationary marginal law. -/
lemma stationary_work_rate {d : Drive}
    {ψ : Ω → ℝ → DipolarEuclidean.Wave → DipolarEuclidean.Spin → ℂ}
    {u : Ω → ℝ → DipolarEuclidean.Spin → Profile} {P : ℝ} (hP : 0 < P)
    (h : ∀ x : Ω, ∀ t, IsStrongAt d (ψ x) (u x) t) (hc : ∀ x, Continuous (power d (ψ x)))
    (hi : Integrable (fun x => kinetic (u x 0)))
    (hs : ∀ n : ℕ, IdentDistrib (fun x => kinetic (u x (n * P)))
      (fun x => kinetic (u x 0)) volume volume) :
    ∀ᵐ x, Tendsto (fun n : ℕ => (∫ t in 0..(n * P), power d (ψ x) t) / (n * P))
      atTop (𝓝 0) := by
  filter_upwards [stationary_net_rate u hP hi hs] with x hx
  exact (net_rate_iff (h x) (hc x) P 0).mp hx

/-! ## B. Invariant ensembles with integrable positive work -/

omit [IsProbabilityMeasure (volume : Measure Ω)] in
private lemma crossing_sum {F : Ω → ℕ} (hF : Measurable F) {T : Ω → Ω}
    (hT : MeasurePreserving T volume volume)
    (hi : Integrable (fun x => ((F (T x) - F x : ℕ) : ℝ))) :
    (∑' n : ℕ, volume {x | F x ≤ n ∧ n < F (T x)}) ≠ ∞ := by
  let S (n : ℕ) := {x | F x ≤ n ∧ n < F (T x)}
  have hm n : MeasurableSet (S n) :=
    (measurableSet_le hF measurable_const).inter (measurableSet_lt measurable_const
      (hF.comp hT.measurable))
  have he (x : Ω) : (∑' n : ℕ, (S n).indicator (fun _ => (1 : ℝ≥0∞)) x) =
      ((F (T x) - F x : ℕ) : ℝ≥0∞) := by
    rw [tsum_eq_sum (s := Finset.Ico (F x) (F (T x)))]
    · trans ∑ _n ∈ Finset.Ico (F x) (F (T x)), (1 : ℝ≥0∞)
      · apply Finset.sum_congr rfl
        intro n hn
        exact Set.indicator_of_mem (s := S n) (Finset.mem_Ico.mp hn) _
      · simp
    · intro n hn
      exact Set.indicator_of_notMem (fun h => hn (Finset.mem_Ico.mpr h)) _
  have h n : volume (S n) = ∫⁻ x, (S n).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    rw [lintegral_indicator (hm n)]
    simp
  change (∑' n, volume (S n)) ≠ ∞
  simp_rw [h]
  rw [← lintegral_tsum (fun n => (measurable_const.indicator (hm n)).aemeasurable)]
  simp_rw [he]
  simpa using hi.hasFiniteIntegral.ne

private lemma orbit_eventually_le {T : Ω → Ω} (hT : MeasurePreserving T volume volume)
    {F : Ω → ℕ} (hF : Measurable F) (hi : Integrable (fun x => ((F (T x) - F x : ℕ) : ℝ))) :
    ∀ᵐ x, ∀ᶠ n : ℕ in atTop, F (T^[n] x) ≤ n := by
  let S (n : ℕ) := {x | F x ≤ n ∧ n < F (T x)}
  have hm n : MeasurableSet (S n) :=
    (measurableSet_le hF measurable_const).inter (measurableSet_lt measurable_const
      (hF.comp hT.measurable))
  have he n : volume ((T^[n]) ⁻¹' S n) = volume (S n) :=
    (hT.iterate n).measure_preimage (hm n).nullMeasurableSet
  have hsum : (∑' n : ℕ, volume ((T^[n]) ⁻¹' S n)) ≠ ∞ := by
    simp_rw [he]
    exact crossing_sum hF hT hi
  have hr (m : ℕ) := hT.conservative.ae_mem_imp_frequently_image_mem
    (measurableSet_le hF (measurable_const (a := m))).nullMeasurableSet
  filter_upwards [ae_eventually_notMem hsum, ae_all_iff.mpr hr] with x hx hrx
  obtain ⟨N, hN⟩ := eventually_atTop.mp hx
  have hfreq := hrx (F x) le_rfl
  obtain ⟨n, hn, hstart⟩ := frequently_atTop.mp hfreq (max N (F x))
  apply eventually_atTop.mpr
  refine ⟨n, fun j hj => ?_⟩
  induction j, hj using Nat.le_induction with
  | base => exact hstart.trans ((le_max_right ..).trans hn)
  | succ j hj ih =>
    have hnot := hN j (((le_max_left ..).trans hn).trans hj)
    have hle : F (T (T^[j] x)) ≤ j := le_of_not_gt (fun h => hnot ⟨ih, h⟩)
    simpa only [Function.iterate_succ_apply'] using hle.trans (Nat.le_succ j)

private lemma orbit_scaled {T : Ω → Ω} (hT : MeasurePreserving T volume volume)
    {E : Ω → ℝ} (hm : Measurable E) (hE : ∀ x, 0 ≤ E x)
    (hp : Integrable (fun x => max (E (T x) - E x) 0)) {a : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ x, ∀ᶠ n : ℕ in atTop, a * E (T^[n] x) ≤ n := by
  let F x := ⌈a * E x⌉₊
  have hF : Measurable F := Nat.measurable_ceil.comp (measurable_const.mul hm)
  have hM : Integrable (fun x => a * max (E (T x) - E x) 0 + 1) :=
    (hp.const_mul a).add (integrable_const 1)
  have hI : Integrable (fun x => ((F (T x) - F x : ℕ) : ℝ)) := by
    apply hM.mono' ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      ((hF.comp hT.measurable).sub hF)).aestronglyMeasurable
    filter_upwards with x
    change ‖((F (T x) - F x : ℕ) : ℝ)‖ ≤ _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    by_cases hx : F x ≤ F (T x)
    · rw [Nat.cast_sub hx]
      have h₁ := Nat.ceil_lt_add_one (mul_nonneg ha (hE (T x)))
      have h₂ := Nat.le_ceil (a * E x)
      have h₃ := mul_le_mul_of_nonneg_left (le_max_left (E (T x) - E x) 0) ha
      dsimp [F]
      linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hx), Nat.cast_zero]
      positivity
  filter_upwards [orbit_eventually_le hT hF hI] with x hx
  filter_upwards [hx] with n hn
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)

/-- Under an invariant Poincaré map, the positive part of one period's kinetic work
suffices for zero almost-sure heating, even for infinite mean kinetic energy. -/
lemma invariant_work_rate {T : Ω → Ω} (hT : MeasurePreserving T volume volume)
    (u : Ω → ℝ → DipolarEuclidean.Spin → Profile) {P : ℝ} (hP : 0 < P)
    (hm : Measurable (fun x => kinetic (u x 0)))
    (horbit : ∀ x (n : ℕ), kinetic (u x (n * P)) = kinetic (u (T^[n] x) 0))
    (hi : Integrable (fun x => max (kinetic (u x P) - kinetic (u x 0)) 0)) :
    ∀ᵐ x, Tendsto (fun n : ℕ => (kinetic (u x (n * P)) - kinetic (u x 0)) / (n * P))
      atTop (𝓝 0) := by
  let E x := kinetic (u x 0)
  have hE x : 0 ≤ E x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hstep x : kinetic (u x P) = E (T x) := by simpa [E] using horbit x 1
  have hp : Integrable (fun x => max (E (T x) - E x) 0) := by simpa only [hstep] using hi
  have h (k : ℕ) : ∀ᵐ x, ∀ᶠ n : ℕ in atTop, ((k : ℝ) + 1) * E (T^[n] x) ≤ n := by
    exact orbit_scaled hT hm hE hp (by positivity)
  filter_upwards [ae_all_iff.mpr h] with x hx
  have hz : Tendsto (fun n : ℕ => E (T^[n] x) / n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    filter_upwards [hx k, eventually_gt_atTop 0] with n hn hnp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hE _) (Nat.cast_nonneg _))]
    apply lt_of_le_of_lt _ hk
    apply (div_le_div_iff₀ (Nat.cast_pos.mpr hnp) (by positivity)).mpr
    linarith
  have h₀ : Tendsto (fun n : ℕ => E x / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [Pi.div_def, Pi.sub_def, ← sub_div, ← div_mul_eq_div_div, horbit, sub_zero,
    zero_div, E] using (hz.sub h₀).div tendsto_const_nhds hP.ne'

/-- Vanishing net kinetic heating at arbitrary real observation times for an invariant
ensemble of strong GP solutions. Only the single-cycle absolute work needs a finite
mean and a stationary marginal distribution. -/
lemma invariant_rate_all_times {T : Ω → Ω} (hT : MeasurePreserving T volume volume)
    {d : Drive} {ψ : Ω → ℝ → DipolarEuclidean.Wave → DipolarEuclidean.Spin → ℂ}
    {u : Ω → ℝ → DipolarEuclidean.Spin → Profile} {P : ℝ} (hP : 0 < P)
    (h : ∀ x t, IsStrongAt d (ψ x) (u x) t) (hc : ∀ x, Continuous (power d (ψ x)))
    (hm : Measurable (fun x => kinetic (u x 0)))
    (horbit : ∀ x (n : ℕ), kinetic (u x (n * P)) = kinetic (u (T^[n] x) 0))
    (hi : Integrable (fun x => cycleWork (power d (ψ x)) P 0))
    (hs : ∀ n, IdentDistrib (fun x => cycleWork (power d (ψ x)) P n)
      (fun x => cycleWork (power d (ψ x)) P 0) volume volume) :
    ∀ᵐ x, Tendsto (fun t : ℝ => (kinetic (u x t) - kinetic (u x 0)) / t) atTop (𝓝 0) := by
  let Q n x := cycleWork (power d (ψ x)) P n
  have hQ (n : ℕ) x : 0 ≤ Q n x := intervalIntegral.integral_nonneg
    (by nlinarith [hP] : (n : ℝ) * P ≤ (n + 1) * P) (fun t _ => abs_nonneg _)
  have he x : kinetic (u x P) = kinetic (u (T x) 0) := by simpa using horbit x 1
  have hw : Integrable (fun x => max (kinetic (u x P) - kinetic (u x 0)) 0) := by
    apply hi.mono'
    · simp_rw [he]
      exact (((hm.comp hT.measurable).sub hm).max measurable_const).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_of_nonneg (le_max_right ..)]
      apply max_le _ (hQ 0 x)
      apply (le_abs_self _).trans
      simpa using within_cycle (h x) (hc x) (P := P) (t := P) (n := 0) (by simp [hP.le])
  filter_upwards [invariant_work_rate hT u hP hm horbit hw, marginal_sublinear hQ hi hs]
    with x hr hq
  apply rate_all_times (h x) (hc x) hP hr
  simpa only [Pi.div_def, zero_div, ← div_mul_eq_div_div] using
    hq.div (tendsto_const_nhds (x := P)) hP.ne'

end ColdAtoms.DipolarStationaryHeating
