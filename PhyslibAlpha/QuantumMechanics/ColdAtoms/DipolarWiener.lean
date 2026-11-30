/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Periodic Gross–Pitaevskii evolution of a polarized dipolar gas

## i. Overview

Fourier amplitudes on the three-torus form the Wiener algebra `ℓ¹(ℤ³, ℂ)`. In the interaction
picture, the free Schrödinger propagator contributes a phase of modulus one to each cubic
Fourier interaction. The z-polarized dipolar multiplier is bounded and has zero mean mode.

## ii. Key results

- `norm_interaction_le` bounds the absolutely convergent Fourier interaction in the Wiener norm.
- `exists_local_flow` and `solution_unique` prove local existence, uniqueness and Lipschitz
  dependence on initial data.
- `hasDerivAt_labState` recovers the original kinetic and interaction terms in each Fourier mode.
- `exists_lab_solution` constructs a norm-continuous laboratory-frame solution for each
  initial datum.

## iii. Table of contents

- A. Fourier interaction coefficients
- B. Convergence and local evolution
- C. Reconstruction of the physical amplitudes

## iv. References

- R. Carles, P. Markowich and C. Sparber, *On the Gross–Pitaevskii equation for trapped
  dipolar quantum gases*, Lemma 2.3 for the dipolar Fourier multiplier.
  https://arxiv.org/abs/0805.0716
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarWiener

open scoped lp ENNReal NNReal ComplexConjugate Topology
open Complex Filter Metric

/-! ## A. Fourier interaction coefficients -/

/-- Integer wave vectors on the torus of side length `2π`. -/
abbrev Wave := Fin 3 → ℤ

/-- Absolutely summable complex Fourier coefficients, with their Banach space norm. -/
abbrev State := ℓ¹(Wave, ℂ)

/-- Squared wave number for a torus of side length `2π`. -/
def waveSq (k : Wave) : ℝ := ∑ j, (k j : ℝ) ^ 2

/-- The contact coupling plus the z-polarized dipolar symbol. Only the contact part
contributes at zero wave number in this periodic convention. -/
def symbol (g c : ℝ) (k : Wave) : ℝ :=
  g + if k = 0 then 0 else c * (3 * ((k 2 : ℝ) ^ 2 / waveSq k) - 1)

private lemma ratio_le (k : Wave) : (k 2 : ℝ) ^ 2 / waveSq k ≤ 1 := by
  have h : (k 2 : ℝ) ^ 2 ≤ waveSq k :=
    Finset.single_le_sum (f := fun i => (k i : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 2)
  by_cases hk : waveSq k = 0
  · simp [hk]
  · exact (div_le_one (lt_of_le_of_ne ((sq_nonneg _).trans h) (Ne.symm hk))).mpr h

/-- Uniform bound of the contact plus dipolar multiplier. -/
lemma abs_symbol_le (g c : ℝ) (k : Wave) : |symbol g c k| ≤ |g| + 2 * |c| := by
  by_cases hk : k = 0
  · simp [symbol, hk, abs_nonneg]
  · have hq : 0 ≤ (k 2 : ℝ) ^ 2 / waveSq k :=
      div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have ha : |3 * ((k 2 : ℝ) ^ 2 / waveSq k) - 1| ≤ 2 :=
      abs_le.mpr ⟨by linarith, by linarith [ratio_le k]⟩
    simp only [symbol, hk, ↓reduceIte]
    grw [abs_add_le, abs_mul, ha]
    ring_nf; rfl

/-- A cubic Fourier interaction consists of a conjugated amplitude and two ordinary amplitudes. -/
abbrev Triad := Wave × Wave × Wave

/-- Momentum conservation sends the triple `(p,m,n)` to `m−p+n`. -/
def outputWave (q : Triad) : Wave := q.2.1 - q.1 + q.2.2

/-- Exact frequency mismatch from the quadratic dispersion `κ |k|²`. -/
def mismatch (κ : ℝ) (q : Triad) : ℝ :=
  κ * (waveSq (outputWave q) + waveSq q.1 - waveSq q.2.1 - waveSq q.2.2)

/-- Complex coefficient of the cubic interaction in the interaction picture. -/
def coefficient (κ g c t : ℝ) (q : Triad) : ℂ :=
  (-I) * (symbol g c (q.2.1 - q.1) : ℂ) * exp (((t * mismatch κ q : ℝ) : ℂ) * I)

private lemma norm_coefficient (κ g c t : ℝ) (q : Triad) :
    ‖coefficient κ g c t q‖ ≤ |g| + 2 * |c| := by
  simpa [coefficient, norm_mul, Complex.norm_exp] using abs_symbol_le g c (q.2.1 - q.1)

/-! ## B. Convergence and local evolution -/

private def weight (a b d : State) (q : Triad) : ℝ := ‖a q.1‖ * (‖b q.2.1‖ * ‖d q.2.2‖)

private lemma norm_summable (a : State) : Summable (fun k => ‖a k‖) := by
  simpa using (memℓp_gen_iff (p := 1) (by norm_num)).mp (lp.memℓp a)

private lemma norm_eq (a : State) : ‖a‖ = ∑' k, ‖a k‖ := by
  simpa using lp.norm_eq_tsum_rpow (p := 1) (by norm_num) a

private lemma weight_summable (a b d : State) : Summable (weight a b d) :=
  (norm_summable a).mul_of_nonneg
    ((norm_summable b).mul_of_nonneg (norm_summable d)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
    (fun _ => norm_nonneg _) (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma weight_sum (a b d : State) : (∑' q, weight a b d q) = ‖a‖ * (‖b‖ * ‖d‖) := by
  have h (v : State) : Summable fun k => ‖‖v k‖‖ := by simpa using norm_summable v
  have hbd : Summable (fun p : Wave × Wave => ‖‖b p.1‖ * ‖d p.2‖‖) := by
    simpa [norm_mul] using (norm_summable b).mul_of_nonneg (norm_summable d)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  rw [norm_eq a, norm_eq b, norm_eq d, tsum_mul_tsum_of_summable_norm (h b) (h d),
    tsum_mul_tsum_of_summable_norm (h a) hbd]
  rfl

/-- The Fourier contribution at the output wave vector of a single triad. -/
def packet (κ g c t : ℝ) (a b d : State) (q : Triad) : State :=
  lp.single 1 (outputWave q) (coefficient κ g c t q * conj (a q.1) * b q.2.1 * d q.2.2)

private lemma packet_bound (κ g c t : ℝ) (a b d : State) (q : Triad) :
    ‖packet κ g c t a b d q‖ ≤ (|g| + 2 * |c|) * weight a b d q := by
  simp only [packet, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1), norm_mul, Complex.norm_conj]
  unfold weight
  grw [norm_coefficient]
  ring_nf; rfl

private lemma packet_summable (κ g c t : ℝ) (a b d : State) :
    Summable (packet κ g c t a b d) :=
  ((weight_summable a b d).mul_left _).of_norm_bounded (packet_bound κ g c t a b d)

/-- The absolutely convergent Fourier interaction, conjugate-linear in its first input. -/
def interaction (κ g c t : ℝ) (a b d : State) : State := ∑' q, packet κ g c t a b d q

/-- Young's cubic bound in the Wiener norm, uniform in time. -/
lemma norm_interaction_le (κ g c t : ℝ) (a b d : State) :
    ‖interaction κ g c t a b d‖ ≤ (|g| + 2 * |c|) * (‖a‖ * (‖b‖ * ‖d‖)) := by
  have hb := packet_bound κ g c t a b d
  have hs := (weight_summable a b d).mul_left (|g| + 2 * |c|)
  have hn := Summable.of_nonneg_of_le (fun q => norm_nonneg (packet κ g c t a b d q)) hb hs
  exact (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hb hs).trans_eq (by
    rw [Summable.tsum_mul_left (|g| + 2 * |c|) (weight_summable a b d), weight_sum]))

private lemma interaction_continuous (κ g c : ℝ) (a b d : State) :
    Continuous (fun t => interaction κ g c t a b d) := by
  apply continuous_tsum (u := fun q => (|g| + 2 * |c|) * weight a b d q)
  · intro q
    apply (lp.singleContinuousLinearMap ℂ (fun _ : Wave => ℂ) 1 (outputWave q)).continuous.comp
    unfold coefficient
    fun_prop
  · exact (weight_summable a b d).mul_left _
  · exact fun q t => packet_bound κ g c t a b d q

/-- The interaction-picture vector field for the contact and dipolar GP couplings. -/
def rhs (κ g c t : ℝ) (a : State) : State := interaction κ g c t a a a

private lemma rhs_sub (κ g c t : ℝ) (a b : State) :
    rhs κ g c t a - rhs κ g c t b =
      interaction κ g c t (a - b) a a + interaction κ g c t b (a - b) a +
        interaction κ g c t b b (a - b) := by
  unfold rhs interaction
  have h := packet_summable κ g c t
  rw [← (h a a a).tsum_sub (h b b b), ← (h (a - b) a a).tsum_add (h b (a - b) a),
    ← ((h (a - b) a a).add (h b (a - b) a)).tsum_add (h b b (a - b))]
  apply tsum_congr
  intro q
  simp only [packet, ← lp.single_sub, ← lp.single_add, lp.coeFn_sub,
    Pi.sub_apply, map_sub]
  congr 1
  ring

private def couplingBound (g c : ℝ) : ℝ≥0 := ⟨|g| + 2 * |c|, by positivity⟩

private lemma rhs_lipschitz (κ g c t : ℝ) (M : ℝ≥0) :
    LipschitzOnWith (3 * couplingBound g c * M ^ 2) (rhs κ g c t) (closedBall 0 M) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  rw [dist_eq_norm, dist_eq_norm, rhs_sub]
  have ha' := mem_closedBall_zero_iff.mp ha
  have hb' := mem_closedBall_zero_iff.mp hb
  change _ ≤ 3 * (|g| + 2 * |c|) * (M : ℝ) ^ 2 * ‖a - b‖
  grw [norm_add_le, norm_add_le, norm_interaction_le, norm_interaction_le, norm_interaction_le]
  repeat grw [ha']
  repeat grw [hb']
  ring_nf; rfl

private lemma picard_bound (κ g c : ℝ) (r : ℝ≥0) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ∃ a L K : ℝ≥0,
      IsPicardLindelof (rhs κ g c) (tmin := -ε) (tmax := ε)
        ⟨0, ⟨by linarith, hε.le⟩⟩ (0 : State) a r L K := by
  let a := r + 1
  let L := couplingBound g c * a ^ 3
  let ε : ℝ := 1 / ((L : ℝ) + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε, hε, a, L, 3 * couplingBound g c * a ^ 2, ?_⟩
  constructor
  · exact fun t _ => rhs_lipschitz κ g c t a
  · exact fun x _ => (interaction_continuous κ g c x x x).continuousOn
  · intro t _ x hx
    have hbound := mem_closedBall_zero_iff.mp hx
    change ‖interaction κ g c t x x x‖ ≤ (|g| + 2 * |c|) * (a : ℝ) ^ 3
    grw [norm_interaction_le, hbound, hbound, hbound]
    ring_nf; rfl
  · change (L : ℝ) * max (ε - 0) (0 - -ε) ≤ (a : ℝ) - r
    simp only [sub_zero, sub_neg_eq_add, zero_add, max_self, a, NNReal.coe_add, NNReal.coe_one,
      add_sub_cancel_left]
    change (L : ℝ) * (1 / ((L : ℝ) + 1)) ≤ 1
    rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
    linarith

/-- The interaction-picture GP flow exists on a common time interval for all initial data in
a Wiener ball and is Lipschitz in the initial data there. The Fourier lattice is infinite. -/
lemma exists_local_flow (κ g c : ℝ) (r : ℝ≥0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ (u : State → ℝ → State) (K : ℝ≥0),
      (∀ a ∈ closedBall (0 : State) r, u a 0 = a ∧
        ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt (u a) (rhs κ g c t (u a t)) t) ∧
      (∀ t ∈ Set.Icc (-ε) ε, LipschitzOnWith K (fun a => u a t) (closedBall 0 r)) := by
  obtain ⟨ε, hε, _, _, _, h⟩ := picard_bound κ g c r
  obtain ⟨u, hu, K, hK⟩ := h.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  refine ⟨ε, hε, u, K, ?_, hK⟩
  intro a ha
  refine ⟨(hu a ha).1, fun t ht => ?_⟩
  exact ((hu a ha).2 t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- A Wiener initial state determines a unique germ of a solution at the initial time. -/
lemma solution_unique {κ g c : ℝ} {u v : ℝ → State}
    (hu : ∀ᶠ t in 𝓝 0, HasDerivAt u (rhs κ g c t (u t)) t)
    (hv : ∀ᶠ t in 𝓝 0, HasDerivAt v (rhs κ g c t (v t)) t) (h0 : u 0 = v 0) :
    u =ᶠ[𝓝 0] v := by
  let M := ‖u 0‖₊ + 1
  have hM : ‖u 0‖ < (M : ℝ) := by simp [M]
  have hm : closedBall (0 : State) M ∈ 𝓝 (u 0) :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds (by simpa using hM)) ball_subset_closedBall
  have humem := (hu.self_of_nhds.continuousAt).eventually_mem hm
  have hvmem := (hv.self_of_nhds.continuousAt).eventually_mem (h0 ▸ hm)
  exact ODE_solution_unique_of_eventually
    (Eventually.of_forall fun t => rhs_lipschitz κ g c t M) (hu.and humem) (hv.and hvmem) h0

/-! ## C. Reconstruction of the physical amplitudes -/

/-- A complex phase of unit modulus. -/
def phase (θ : ℝ) : ℂ := exp ((θ : ℂ) * I)

private lemma norm_phase (θ : ℝ) : ‖phase θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

private lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp [phase, add_mul, exp_add]

private lemma conj_phase (x : ℝ) : conj (phase x) = phase (-x) := by
  simp [phase, ← exp_conj]

/-- Undo the interaction picture by the free Schrödinger propagator at each wave number.
Because the propagator has modulus one this preserves absolute Fourier summability. -/
def labState (κ t : ℝ) (a : State) : State :=
  ⟨fun k => phase (-(t * (κ * waveSq k))) * a k,
    (memℓp_gen_iff (p := 1) (by norm_num)).mpr (by
      simpa only [ENNReal.toReal_one, Real.rpow_one, norm_mul, norm_phase, one_mul]
        using norm_summable a)⟩

private lemma labState_isometry (κ t : ℝ) : Isometry (labState κ t) := by
  apply Isometry.of_dist_eq
  intro a b
  rw [dist_eq_norm, dist_eq_norm, norm_eq, norm_eq]
  apply tsum_congr
  intro k
  change ‖phase (-(t * (κ * waveSq k))) * a k - phase (-(t * (κ * waveSq k))) * b k‖ =
    ‖a k - b k‖
  rw [← mul_sub, norm_mul, norm_phase, one_mul]

private lemma labState_continuous (κ : ℝ) (a : State) : Continuous (fun t => labState κ t a) := by
  have hs (t : ℝ) := (lp.hasSum_single (p := 1) (by simp) (labState κ t a)).tsum_eq
  rw [show (fun t => labState κ t a) =
      (fun t => ∑' k, lp.single 1 k (labState κ t a k)) from funext fun t => (hs t).symm]
  apply continuous_tsum (u := fun k => ‖a k‖)
  · intro k
    apply (lp.singleContinuousLinearMap ℂ (fun _ : Wave => ℂ) 1 k).continuous.comp
    change Continuous (fun t : ℝ => exp (((-(t * (κ * waveSq k)) : ℝ) : ℂ) * I) * a k)
    fun_prop
  · exact norm_summable a
  · intro k t
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1)]
    change ‖phase (-(t * (κ * waveSq k))) * a k‖ ≤ _
    rw [norm_mul, norm_phase, one_mul]

private lemma continuousAt_labState {κ t : ℝ} {u : ℝ → State} (hu : ContinuousAt u t) :
    ContinuousAt (fun s => labState κ s (u s)) t := by
  rw [Metric.continuousAt_iff] at hu ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.mp
    ((labState_continuous κ (u t)).continuousAt (x := t)) (ε / 2) (half_pos hε)
  refine ⟨min δ η, lt_min hδ hη, ?_⟩
  intro s hs
  calc
    _ ≤ dist (labState κ s (u s)) (labState κ s (u t)) +
        dist (labState κ s (u t)) (labState κ t (u t)) := dist_triangle _ _ _
    _ = dist (u s) (u t) + _ := by rw [(labState_isometry κ s).dist_eq]
    _ < ε := by linarith [hδ' ((lt_min_iff.mp hs).1), hη' ((lt_min_iff.mp hs).2)]

private lemma eval_rhs (κ g c t : ℝ) (a : State) (k : Wave) :
    rhs κ g c t a k = ∑' q, packet κ g c t a a a q k :=
  (lp.evalCLM ℂ (fun _ : Wave => ℂ) 1 k).map_tsum (packet_summable κ g c t a a a)

private lemma gauge_rhs (κ g c t : ℝ) (a : State) (k : Wave) :
    phase (-(t * (κ * waveSq k))) * rhs κ g c t a k = rhs κ g c 0 (labState κ t a) k := by
  rw [eval_rhs, eval_rhs, ← tsum_mul_left]
  apply tsum_congr
  intro q
  by_cases hk : k = outputWave q
  · subst k
    let v (k : Wave) := -(t * (κ * waveSq k))
    have hphase : phase (v (outputWave q)) * phase (t * mismatch κ q) =
        conj (phase (v q.1)) * phase (v q.2.1) * phase (v q.2.2) := by
      simp only [conj_phase, ← phase_add]
      congr 1
      dsimp [v, mismatch]
      ring
    simp only [packet, lp.single_apply_self]
    change phase (v (outputWave q)) * ((-I * _ * phase (t * mismatch κ q)) *
      conj (a q.1) * a q.2.1 * a q.2.2) =
        (-I * (symbol g c (q.2.1 - q.1) : ℂ) * phase (0 * mismatch κ q)) *
          conj (phase (v q.1) * a q.1) * (phase (v q.2.1) * a q.2.1) *
          (phase (v q.2.2) * a q.2.2)
    have hz : phase 0 = 1 := by simp [phase]
    simp only [zero_mul, hz, mul_one, map_mul]
    linear_combination (-I * (symbol g c (q.2.1 - q.1) : ℂ) * conj (a q.1) *
      a q.2.1 * a q.2.2) * hphase
  · simp only [packet, lp.single_apply_ne _ _ _ hk, mul_zero]

/-- Each laboratory-frame Fourier amplitude solves the untransformed mode equation.
The kinetic term is `−i κ |k|² ψ_k`; the remaining term is the time-zero cubic Fourier
interaction evaluated on the current laboratory state. -/
lemma hasDerivAt_labState {κ g c t : ℝ} {u : ℝ → State}
    (hu : HasDerivAt u (rhs κ g c t (u t)) t) (k : Wave) :
    HasDerivAt (fun s => labState κ s (u s) k)
      ((-I * (κ * waveSq k : ℝ)) * labState κ t (u t) k +
        rhs κ g c 0 (labState κ t (u t)) k) t := by
  have hp := ((((hasDerivAt_id t).mul_const (κ * waveSq k)).neg.ofReal_comp).mul_const I).cexp
  have he := (lp.evalCLM ℝ (fun _ : Wave => ℂ) 1 k).hasFDerivAt.comp_hasDerivAt t hu
  have hh := hp.mul he
  change HasDerivAt (fun s => phase (-(s * (κ * waveSq k))) * u s k)
    (phase (-(t * (κ * waveSq k))) * ((-(1 * (κ * waveSq k)) : ℝ) * I) * u t k +
      phase (-(t * (κ * waveSq k))) * rhs κ g c t (u t) k) t at hh
  change HasDerivAt (fun s => phase (-(s * (κ * waveSq k))) * u s k) _ t
  convert hh using 1
  rw [← gauge_rhs]
  change (-I * ((κ * waveSq k : ℝ) : ℂ)) *
    (phase (-(t * (κ * waveSq k))) * u t k) + _ = _
  simp only [one_mul, ofReal_neg]
  ring

/-- For every Wiener datum the polarized periodic GP equation has a norm-continuous local
solution whose physical Fourier amplitudes satisfy the kinetic plus nonlinear mode equation. -/
lemma exists_lab_solution (κ g c : ℝ) (a : State) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ ψ : ℝ → State, ψ 0 = a ∧ ContinuousOn ψ (Set.Ioo (-ε) ε) ∧
      ∀ t ∈ Set.Ioo (-ε) ε, ∀ k : Wave, HasDerivAt (fun s => ψ s k)
        ((-I * (κ * waveSq k : ℝ)) * ψ t k + rhs κ g c 0 (ψ t) k) t := by
  obtain ⟨ε, hε, u, _, hu, _⟩ := exists_local_flow κ g c ‖a‖₊
  obtain ⟨h₀, h⟩ := hu a (mem_closedBall_zero_iff.mpr le_rfl)
  refine ⟨ε, hε, fun t => labState κ t (u a t), ?_, ?_, ?_⟩
  · change labState κ 0 (u a 0) = a
    rw [h₀]
    apply Subtype.ext
    funext k
    change phase (-(0 * (κ * waveSq k))) * a k = a k
    simp [phase]
  · exact fun t ht => (continuousAt_labState (h t ht).continuousAt).continuousWithinAt
  · exact fun t ht k => hasDerivAt_labState (h t ht) k

end ColdAtoms.DipolarWiener
