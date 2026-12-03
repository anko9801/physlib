/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Minimal resolvents of positive perturbations and their conservativity

The Dyson series of a positive perturbation converges to the smallest positive resolvent.

## i. Overview

A quantum Markov semigroup with an unbounded Lindblad generator
`𝓛 ρ = G ρ + ρ G† + ∑ₗ Lₗ ρ Lₗ†` is constructed, following Davies and Fagnola, from its
resolvent at a fixed rate `λ > 0`. Write `R⁰ = (λ - 𝓖)⁻¹` for the resolvent of the free part
`𝓖 ρ = G ρ + ρ G†`, and `K = 𝓙 R⁰` for the jump part `𝓙 ρ = ∑ₗ Lₗ ρ Lₗ†` composed with it.
Both are bounded and positive even though `𝓙` itself is not, and the dissipativity relation
`2 Re ⟪u, G u⟫ + ∑ₗ ‖Lₗ u‖² ≤ 0` becomes the trace inequality
`λ tr (R⁰ ρ) + tr (K ρ) ≤ tr ρ` on the positive cone.

The minimal resolvent is the Dyson series `R = ∑ₙ R⁰ Kⁿ`. We work on an abstract ordered
Banach space with a trace functional that dominates the norm on the positive cone, as the
trace does on self-adjoint trace-class operators. The series converges because its partial
sums increase and their traces are bounded. The limit solves the resolvent equation
`R = R⁰ + R K`, and it lies below every positive supersolution of that equation.

When the formal dissipativity relation is an equality, the minimal resolvent still need not
preserve the trace: the lost trace is the limit of `tr (Kⁿ ρ)`, the weight carried away by
infinitely many jumps (Kato's honesty criterion). The Chebotarev–Fagnola criterion rules this
out with an unbounded Lyapunov weight `c ρ = tr (C^{1/2} ρ C^{1/2})`. In resolvent form its
two hypotheses read `tr (K ρ) ≤ c (R⁰ ρ)` (the jump rate `∑ₗ Lₗ†Lₗ` is dominated by `C`) and
`c (K ρ) + (λ - b) c (R⁰ ρ) ≤ c ρ` (the drift bound `𝓛†(C) ≤ b C` with `b < λ`). Iterating
the second one makes `∑ₙ c (R⁰ Kⁿ ρ)` finite, so `tr (Kⁿ ρ) → 0` wherever `c ρ` is finite,
and a density argument extends conservativity to the whole positive cone.

A bounded jump part never loses trace: if `K = 𝓙 R⁰` with `𝓙` bounded, the weight
`‖tr‖ ‖𝓙‖ tr` satisfies the Chebotarev–Fagnola hypotheses, whatever the free part.

In the time domain, a trace-nonincreasing evolution preserves the trace exactly when its
Laplace transform `∫₀^∞ e^{-λ t} T_t dt` does, because the trace it loses is a continuous
nonnegative function of time. So the minimal quantum dynamical semigroup, the evolution whose
Laplace transform is the minimal resolvent, is conservative under the Chebotarev–Fagnola
hypotheses.

The minimal semigroup itself is constructed from these resolvents by the Hille–Yosida theorem
in `PhyslibAlpha.Mathematics.Analysis.MinimalSemigroup`, which discharges the assumed semigroup
of the time-domain results below. `PhyslibAlpha.Mathematics.Analysis.DissipativeOrbit` derives
the resolvent inequalities from the operator conditions on `G`, `Lₗ` and `C` on vector states.

## ii. Key results

- `ResolventPerturbation.tendsto_partialSum` : the Dyson series converges strongly.
- `ResolventPerturbation.minimalResolvent_eq` : the minimal resolvent solves `R = R⁰ + R K`.
- `ResolventPerturbation.rate_mul_tr_minimalResolvent_le` : it does not increase the trace.
- `ResolventPerturbation.isConservative_iff` : conservativity is honesty, `tr (Kⁿ ρ) → 0`.
- `ResolventPerturbation.isConservative_of_lyapunov` : the Chebotarev–Fagnola criterion.
- `ResolventPerturbation.isConservative_of_jump_eq` : bounded jumps never lose trace.
- `ResolventPerturbation.Evolution.conserved_iff` : conservativity in time and in resolvent agree.
- `ResolventPerturbation.Evolution.conserved_of_lyapunov` : Chebotarev–Fagnola in time.
- `ResolventPerturbation.minimalResolvent_le` : it lies below every positive supersolution.

## iii. Table of contents

- A. Positive perturbation data
- B. Partial sums of the Dyson series
- C. The minimal resolvent
- D. Conservativity and honesty
- E. The Chebotarev–Fagnola criterion
- F. The time-dependent semigroup
- G. Positivity and minimality

## iv. References

E. B. Davies, *Quantum dynamical semigroups and the neutron diffusion equation*,
Rep. Math. Phys. 11 (1977) 169–188.

A. M. Chebotarev and F. Fagnola, *Sufficient conditions for conservativity of minimal quantum
dynamical semigroups*, J. Funct. Anal. 153 (1998) 382–404.

F. Fagnola, *Quantum Markov semigroups and quantum flows*, Proyecciones 18 (1999), no. 3.
-/

public noncomputable section

open Filter Set Finset MeasureTheory
open scoped Topology ENNReal

/-! ## A. Positive perturbation data -/

/-- The resolvent data of a positive perturbation at a fixed rate `rate > 0`: the free
resolvent `free = (rate - 𝓖)⁻¹`, the jump operator `jump = 𝓙 (rate - 𝓖)⁻¹`, and a trace that
dominates the norm on a generating positive cone. -/
structure ResolventPerturbation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PartialOrder E] where
  /-- The trace functional. -/
  tr : E →L[ℝ] ℝ
  /-- The trace dominates the norm of positive elements. -/
  norm_le_tr : ∀ x : E, 0 ≤ x → ‖x‖ ≤ tr x
  /-- Every element is a difference of positive elements. -/
  generating : ∀ x : E, ∃ a b : E, 0 ≤ a ∧ 0 ≤ b ∧ x = a - b
  /-- The rate at which the resolvents are taken. -/
  rate : ℝ
  /-- The rate is positive. -/
  rate_pos : 0 < rate
  /-- The resolvent of the free part of the generator. -/
  free : E →L[ℝ] E
  /-- The jump part of the generator composed with the free resolvent. -/
  jump : E →L[ℝ] E
  /-- The free resolvent is positive. -/
  free_nonneg : ∀ x : E, 0 ≤ x → 0 ≤ free x
  /-- The jump operator is positive. -/
  jump_nonneg : ∀ x : E, 0 ≤ x → 0 ≤ jump x
  /-- The resolvent form of the dissipativity of the generator. -/
  dissipation : ∀ x : E, 0 ≤ x → rate * tr (free x) + tr (jump x) ≤ tr x

namespace ResolventPerturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]
  (d : ResolventPerturbation E)

lemma tr_nonneg {x : E} (hx : 0 ≤ x) : 0 ≤ d.tr x :=
  (norm_nonneg x).trans (d.norm_le_tr x hx)

lemma jump_pow_succ (n : ℕ) (x : E) : (d.jump ^ (n + 1)) x = d.jump ((d.jump ^ n) x) := by
  rw [pow_succ']; rfl

lemma jump_pow_nonneg (n : ℕ) {x : E} (hx : 0 ≤ x) : 0 ≤ (d.jump ^ n) x := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [jump_pow_succ]; exact d.jump_nonneg _ ih

/-- The perturbation is formally conservative when the dissipativity relation is an
equality, that is, when the formal generator annihilates the trace. -/
@[expose] def IsFormallyConservative : Prop :=
  ∀ x, d.rate * d.tr (d.free x) + d.tr (d.jump x) = d.tr x

/-! ## B. Partial sums of the Dyson series -/

/-- The partial sums `∑_{n < N} R⁰ Kⁿ` of the Dyson series. -/
def partialSum (N : ℕ) : E →L[ℝ] E := ∑ n ∈ range N, d.free * d.jump ^ n

@[simp] lemma partialSum_zero : d.partialSum 0 = 0 := by simp [partialSum]

lemma partialSum_succ (N : ℕ) (x : E) :
    d.partialSum (N + 1) x = d.partialSum N x + d.free ((d.jump ^ N) x) := by
  simp only [partialSum, sum_range_succ]; rfl

lemma partialSum_succ' (N : ℕ) (x : E) :
    d.partialSum (N + 1) x = d.free x + d.partialSum N (d.jump x) := by
  have h : d.partialSum (N + 1) = d.free + d.partialSum N * d.jump := by
    simp only [partialSum, sum_range_succ', pow_zero, mul_one, Finset.sum_mul, pow_succ,
      mul_assoc]
    rw [add_comm]
  rw [h]; rfl

/-- The trace lost by the first `N` terms of the Dyson series is at least the trace of
`Kᴺ x`. -/
lemma rate_mul_tr_partialSum_add_le (N : ℕ) {x : E} (hx : 0 ≤ x) :
    d.rate * d.tr (d.partialSum N x) + d.tr ((d.jump ^ N) x) ≤ d.tr x := by
  induction N with
  | zero => simp [partialSum]
  | succ N ih =>
    have h := d.dissipation _ (d.jump_pow_nonneg N hx)
    rw [partialSum_succ, jump_pow_succ, map_add]
    linarith

/-- For a formally conservative perturbation the trace lost by the first `N` terms of the
Dyson series is exactly the trace of `Kᴺ x`. -/
lemma rate_mul_tr_partialSum_add_eq (hF : d.IsFormallyConservative) (N : ℕ) (x : E) :
    d.rate * d.tr (d.partialSum N x) + d.tr ((d.jump ^ N) x) = d.tr x := by
  induction N with
  | zero => simp [partialSum]
  | succ N ih =>
    have h := hF ((d.jump ^ N) x)
    rw [partialSum_succ, jump_pow_succ, map_add]
    linarith

lemma rate_mul_tr_partialSum_le (N : ℕ) {x : E} (hx : 0 ≤ x) :
    d.rate * d.tr (d.partialSum N x) ≤ d.tr x := by
  have := d.rate_mul_tr_partialSum_add_le N hx
  have := d.tr_nonneg (d.jump_pow_nonneg N hx)
  linarith

variable [IsOrderedAddMonoid E]

lemma partialSum_nonneg (N : ℕ) {x : E} (hx : 0 ≤ x) : 0 ≤ d.partialSum N x := by
  induction N with
  | zero => simp [partialSum]
  | succ N ih =>
    rw [partialSum_succ]
    exact add_nonneg ih (d.free_nonneg _ (d.jump_pow_nonneg N hx))

lemma partialSum_mono {x : E} (hx : 0 ≤ x) : Monotone fun N => d.partialSum N x :=
  monotone_nat_of_le_succ fun N => by
    rw [partialSum_succ]
    exact le_add_of_nonneg_right (d.free_nonneg _ (d.jump_pow_nonneg N hx))

/-- On a positive element the partial sums form a Cauchy sequence, since they increase and
the trace controls the norm of their increments. -/
lemma cauchySeq_partialSum {x : E} (hx : 0 ≤ x) : CauchySeq fun N => d.partialSum N x := by
  set t : ℕ → ℝ := fun N => d.tr (d.partialSum N x)
  have ht_mono : Monotone t := fun M N h => by
    simpa only [t, map_sub, sub_nonneg] using d.tr_nonneg (sub_nonneg.2 (d.partialSum_mono hx h))
  have ht_bdd : BddAbove (range t) := ⟨d.tr x / d.rate, by
    rintro _ ⟨N, rfl⟩
    rw [le_div_iff₀ d.rate_pos, mul_comm]
    exact d.rate_mul_tr_partialSum_le N hx⟩
  have hc : CauchySeq t := (tendsto_atTop_ciSup ht_mono ht_bdd).cauchySeq
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hc ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hle := d.partialSum_mono hx hn
  rw [dist_eq_norm]
  calc ‖d.partialSum n x - d.partialSum N x‖
      ≤ d.tr (d.partialSum n x - d.partialSum N x) := d.norm_le_tr _ (sub_nonneg.2 hle)
    _ = t n - t N := map_sub _ _ _
    _ ≤ dist (t n) (t N) := by rw [Real.dist_eq]; exact le_abs_self _
    _ < ε := hN n hn

/-! ## C. The minimal resolvent -/

variable [CompleteSpace E]

lemma exists_tendsto_partialSum (x : E) :
    ∃ y, Tendsto (fun N => d.partialSum N x) atTop (𝓝 y) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := d.generating x
  obtain ⟨ya, hya⟩ := cauchySeq_tendsto_of_complete (d.cauchySeq_partialSum ha)
  obtain ⟨yb, hyb⟩ := cauchySeq_tendsto_of_complete (d.cauchySeq_partialSum hb)
  exact ⟨ya - yb, by simpa only [map_sub] using hya.sub hyb⟩

/-- The minimal resolvent `∑ₙ R⁰ Kⁿ`, the strong limit of the Dyson series. -/
def minimalResolvent : E →L[ℝ] E :=
  continuousLinearMapOfTendsto d.partialSum
    (f := fun x => (d.exists_tendsto_partialSum x).choose)
    (tendsto_pi_nhds.2 fun x => (d.exists_tendsto_partialSum x).choose_spec)

lemma tendsto_partialSum (x : E) :
    Tendsto (fun N => d.partialSum N x) atTop (𝓝 (d.minimalResolvent x)) :=
  (d.exists_tendsto_partialSum x).choose_spec

/-- The minimal resolvent solves the resolvent equation `R = R⁰ + R K`. -/
lemma minimalResolvent_eq (x : E) :
    d.minimalResolvent x = d.free x + d.minimalResolvent (d.jump x) := by
  have h1 := (tendsto_add_atTop_iff_nat 1).2 (d.tendsto_partialSum x)
  have h2 := (d.tendsto_partialSum (d.jump x)).const_add (d.free x)
  simp only [partialSum_succ'] at h1
  exact tendsto_nhds_unique h1 h2

/-- The minimal resolvent does not increase the trace: `λ tr (R ρ) ≤ tr ρ`. -/
lemma rate_mul_tr_minimalResolvent_le {x : E} (hx : 0 ≤ x) :
    d.rate * d.tr (d.minimalResolvent x) ≤ d.tr x :=
  le_of_tendsto' (((d.tr.continuous.tendsto _).comp (d.tendsto_partialSum x)).const_mul _)
    fun N => d.rate_mul_tr_partialSum_le N hx

/-! ## D. Conservativity and honesty -/

/-- The minimal resolvent is conservative when it preserves the trace, `λ tr (R ρ) = tr ρ`. -/
@[expose] def IsConservative : Prop := ∀ x, 0 ≤ x → d.rate * d.tr (d.minimalResolvent x) = d.tr x

/-- For a formally conservative perturbation the trace lost by the minimal resolvent is the
trace carried by `Kⁿ ρ` in the limit of infinitely many jumps. -/
lemma tendsto_tr_jump_pow (hF : d.IsFormallyConservative) (x : E) :
    Tendsto (fun N => d.tr ((d.jump ^ N) x)) atTop
      (𝓝 (d.tr x - d.rate * d.tr (d.minimalResolvent x))) := by
  have h := (((d.tr.continuous.tendsto _).comp (d.tendsto_partialSum x)).const_mul
    d.rate).const_sub (d.tr x)
  refine h.congr fun N => ?_
  have := d.rate_mul_tr_partialSum_add_eq hF N x
  simp only [Function.comp_apply]
  linarith

/-- Kato's honesty criterion: a formally conservative minimal resolvent is conservative
exactly when the trace of `Kⁿ ρ` tends to zero for every positive `ρ`. -/
lemma isConservative_iff (hF : d.IsFormallyConservative) :
    d.IsConservative ↔
      ∀ x, 0 ≤ x → Tendsto (fun N => d.tr ((d.jump ^ N) x)) atTop (𝓝 0) := by
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · simpa [h x hx] using d.tendsto_tr_jump_pow hF x
  · have := tendsto_nhds_unique (d.tendsto_tr_jump_pow hF x) (h x hx)
    linarith

/-! ## E. The Chebotarev–Fagnola criterion -/

omit [IsOrderedAddMonoid E] [CompleteSpace E] in
/-- Iterating the Lyapunov drift bound controls the weight of every term of the Dyson series. -/
lemma lyapunov_add_sum_le (c : E → ℝ≥0∞) {a : ℝ≥0∞}
    (hdrift : ∀ x, 0 ≤ x → c (d.jump x) + a * c (d.free x) ≤ c x) (n : ℕ) {x : E}
    (hx : 0 ≤ x) :
    c ((d.jump ^ n) x) + a * ∑ k ∈ range n, c (d.free ((d.jump ^ k) x)) ≤ c x := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc c ((d.jump ^ (n + 1)) x) + a * ∑ k ∈ range (n + 1), c (d.free ((d.jump ^ k) x))
        = (c (d.jump ((d.jump ^ n) x)) + a * c (d.free ((d.jump ^ n) x))) +
            a * ∑ k ∈ range n, c (d.free ((d.jump ^ k) x)) := by
          rw [jump_pow_succ, sum_range_succ, mul_add]; ring
      _ ≤ c ((d.jump ^ n) x) + a * ∑ k ∈ range n, c (d.free ((d.jump ^ k) x)) := by
          gcongr; exact hdrift _ (d.jump_pow_nonneg n hx)
      _ ≤ c x := ih

omit [IsOrderedAddMonoid E] [CompleteSpace E] in
/-- Under the Chebotarev–Fagnola hypotheses the trace carried by `Kⁿ ρ` tends to zero for
every positive `ρ` of finite weight. -/
lemma tendsto_tr_jump_pow_zero_of_lyapunov (c : E → ℝ≥0∞) {a : ℝ≥0∞} (ha : a ≠ 0)
    (hrate : ∀ x, 0 ≤ x → ENNReal.ofReal (d.tr (d.jump x)) ≤ c (d.free x))
    (hdrift : ∀ x, 0 ≤ x → c (d.jump x) + a * c (d.free x) ≤ c x)
    {y : E} (hy : 0 ≤ y) (hcy : c y ≠ ∞) :
    Tendsto (fun N => d.tr ((d.jump ^ N) y)) atTop (𝓝 0) := by
  set f : ℕ → ℝ≥0∞ := fun k => c (d.free ((d.jump ^ k) y))
  have hsum : ∑' k, f k ≠ ∞ := by
    have hle : a * ∑' k, f k ≤ c y := by
      rw [ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
      exact iSup_le fun n => le_add_self.trans (d.lyapunov_add_sum_le c hdrift n hy)
    intro htop
    rw [htop, ENNReal.mul_top ha] at hle
    exact hcy (top_le_iff.1 hle)
  have hf0 : Tendsto (fun k => (f k).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum)
  refine (tendsto_add_atTop_iff_nat 1).1 (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hf0 (fun k => d.tr_nonneg (d.jump_pow_nonneg _ hy)) fun k => ?_)
  rw [jump_pow_succ]
  exact (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_tsum_ne_top hsum k)).1
    (hrate _ (d.jump_pow_nonneg k hy))

/-- The Chebotarev–Fagnola criterion in resolvent form. Let `c` be a positive, possibly
infinite, weight on the positive cone (`c ρ = tr (C^{1/2} ρ C^{1/2})` for a positive operator
`C`) such that

- the jump rate is dominated by the weight: `tr (K ρ) ≤ c (R⁰ ρ)`,
- the weight has drift at most `b < λ`: `c (K ρ) + (λ - b) c (R⁰ ρ) ≤ c ρ`,
- positive elements of finite weight are dense in the positive cone.

Then the minimal resolvent of a formally conservative perturbation preserves the trace. -/
theorem isConservative_of_lyapunov (hF : d.IsFormallyConservative) (c : E → ℝ≥0∞) {b : ℝ}
    (hb : b < d.rate)
    (hrate : ∀ x, 0 ≤ x → ENNReal.ofReal (d.tr (d.jump x)) ≤ c (d.free x))
    (hdrift : ∀ x, 0 ≤ x → c (d.jump x) + ENNReal.ofReal (d.rate - b) * c (d.free x) ≤ c x)
    (hdense : ∀ x, 0 ≤ x → x ∈ closure {y | 0 ≤ y ∧ c y ≠ ∞}) :
    d.IsConservative := by
  have ha : ENNReal.ofReal (d.rate - b) ≠ 0 := by simpa using hb
  have hclosed : IsClosed {y : E | d.rate * d.tr (d.minimalResolvent y) = d.tr y} :=
    isClosed_eq (continuous_const.mul (d.tr.continuous.comp d.minimalResolvent.continuous))
      d.tr.continuous
  refine fun x hx => closure_minimal (s := {y | 0 ≤ y ∧ c y ≠ ∞}) (fun y hy => ?_) hclosed
    (hdense x hx)
  have := tendsto_nhds_unique (d.tendsto_tr_jump_pow hF y)
    (d.tendsto_tr_jump_pow_zero_of_lyapunov c ha hrate hdrift hy.1 hy.2)
  change d.rate * d.tr (d.minimalResolvent y) = d.tr y
  linarith

/-- A bounded jump part never loses trace: if K = 𝓙 R⁰ for a bounded operator 𝓙, the minimal
resolvent of a formally conservative perturbation is conservative, however unbounded the free
part 𝓖 is. This is the Chebotarev–Fagnola criterion with the weight ‖tr‖ ‖𝓙‖ tr. -/
lemma isConservative_of_jump_eq (hF : d.IsFormallyConservative) (J : E →L[ℝ] E)
    (hJ : ∀ x, d.jump x = J (d.free x)) : d.IsConservative := by
  set M := ‖d.tr‖ * ‖J‖
  have hM : 0 ≤ M := by positivity
  have htrJ (y : E) (hy : 0 ≤ y) : d.tr (J y) ≤ M * d.tr y :=
    calc d.tr (J y) ≤ ‖d.tr‖ * ‖J y‖ := (Real.le_norm_self _).trans (d.tr.le_opNorm _)
      _ ≤ ‖d.tr‖ * (‖J‖ * d.tr y) := by
          gcongr; exact (J.le_opNorm y).trans (by gcongr; exact d.norm_le_tr y hy)
      _ = M * d.tr y := by ring
  refine d.isConservative_of_lyapunov hF (fun x => ENNReal.ofReal (M * d.tr x)) d.rate_pos
    (fun x hx => ?_) (fun x hx => ?_) fun x hx => subset_closure ⟨hx, ENNReal.ofReal_ne_top⟩
  · rw [hJ]; exact ENNReal.ofReal_le_ofReal (htrJ _ (d.free_nonneg x hx))
  · have h1 := d.dissipation x hx
    rw [sub_zero, ← ENNReal.ofReal_mul d.rate_pos.le, ← ENNReal.ofReal_add
      (mul_nonneg hM (d.tr_nonneg (d.jump_nonneg x hx)))
      (mul_nonneg d.rate_pos.le (mul_nonneg hM (d.tr_nonneg (d.free_nonneg x hx))))]
    apply ENNReal.ofReal_le_ofReal
    calc M * d.tr (d.jump x) + d.rate * (M * d.tr (d.free x))
        = M * (d.rate * d.tr (d.free x) + d.tr (d.jump x)) := by ring
      _ ≤ M * d.tr x := mul_le_mul_of_nonneg_left h1 hM

/-! ## F. The time-dependent semigroup -/

/-- A strongly continuous, uniformly bounded, trace-nonincreasing evolution on the state space,
such as a quantum dynamical semigroup acting on trace class. -/
structure Evolution where
  /-- The evolution maps. -/
  map : ℝ → E →L[ℝ] E
  continuous_map_apply : ∀ x, Continuous fun t => map t x
  /-- A uniform bound on the evolution maps. -/
  bound : ℝ
  norm_map_le : ∀ t, 0 ≤ t → ‖map t‖ ≤ bound
  tr_map_le : ∀ t, 0 ≤ t → ∀ x, 0 ≤ x → d.tr (map t x) ≤ d.tr x

namespace Evolution

variable {d} (S : d.Evolution)

/-- The Laplace transform ∫₀^∞ e^{-λ t} T_t x dt of the evolution at the rate of d. -/
@[expose] def laplace (x : E) : E := ∫ t in Ioi 0, Real.exp (-d.rate * t) • S.map t x

omit [IsOrderedAddMonoid E] [CompleteSpace E] in
lemma laplace_def (x : E) :
    S.laplace x = ∫ t in Ioi 0, Real.exp (-d.rate * t) • S.map t x := rfl

omit [IsOrderedAddMonoid E] [CompleteSpace E] in
lemma integrableOn_laplace (x : E) :
    IntegrableOn (fun t => Real.exp (-d.rate * t) • S.map t x) (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 d.rate_pos).mul_const (S.bound * ‖x‖))
    ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (S.continuous_map_apply x))).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  gcongr
  exact ((S.map t).le_opNorm x).trans (by gcongr; exact S.norm_map_le t (le_of_lt ht))

omit [IsOrderedAddMonoid E] in
/-- The trace of the Laplace transform is the Laplace transform of the trace. -/
lemma tr_laplace (x : E) :
    d.tr (S.laplace x) = ∫ t in Ioi 0, Real.exp (-d.rate * t) * d.tr (S.map t x) := by
  rw [laplace, ← d.tr.integral_comp_comm (S.integrableOn_laplace x)]
  simp only [map_smul, smul_eq_mul]

omit [IsOrderedAddMonoid E] [CompleteSpace E] in
lemma integrableOn_loss (x : E) :
    IntegrableOn (fun t => Real.exp (-d.rate * t) * (d.tr x - d.tr (S.map t x))) (Ioi 0) := by
  simp only [mul_sub]
  exact ((exp_neg_integrableOn_Ioi 0 d.rate_pos).mul_const _).sub
    (by
      have := d.tr.integrable_comp (S.integrableOn_laplace x)
      simp only [map_smul, smul_eq_mul] at this
      exact this)

omit [IsOrderedAddMonoid E] in
/-- The trace lost by the Laplace transform is the Laplace transform of the trace lost along the
evolution. -/
lemma rate_mul_tr_laplace (x : E) :
    d.rate * d.tr (S.laplace x) = d.tr x -
      d.rate * ∫ t in Ioi 0, Real.exp (-d.rate * t) * (d.tr x - d.tr (S.map t x)) := by
  have h1 : IntegrableOn (fun t => Real.exp (-d.rate * t) * d.tr x) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 d.rate_pos).mul_const _
  have h2 : IntegrableOn (fun t => Real.exp (-d.rate * t) * d.tr (S.map t x)) (Ioi 0) := by
    have := d.tr.integrable_comp (S.integrableOn_laplace x)
    simp only [map_smul, smul_eq_mul] at this
    exact this
  have hint : ∫ t in Ioi (0 : ℝ), Real.exp (-d.rate * t) = d.rate⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_neg_of_pos d.rate_pos)]
    simp
  have hsplit : ∫ t in Ioi 0, Real.exp (-d.rate * t) * (d.tr x - d.tr (S.map t x)) =
      d.tr x * d.rate⁻¹ - d.tr (S.laplace x) := by
    simp only [mul_sub]
    rw [integral_sub h1 h2, integral_mul_const, hint, S.tr_laplace, mul_comm]
  rw [hsplit]
  have : d.rate * (d.tr x * d.rate⁻¹) = d.tr x := by
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ d.rate_pos.ne', mul_one]
  linear_combination this

omit [IsOrderedAddMonoid E] in
/-- A trace-nonincreasing evolution preserves the trace exactly when its Laplace transform
does, since a continuous nonnegative loss with vanishing Laplace transform vanishes. -/
lemma conserved_iff :
    (∀ t, 0 ≤ t → ∀ x, 0 ≤ x → d.tr (S.map t x) = d.tr x) ↔
      ∀ x, 0 ≤ x → d.rate * d.tr (S.laplace x) = d.tr x := by
  refine ⟨fun h x hx => ?_, fun h t ht x hx => ?_⟩
  · rw [S.rate_mul_tr_laplace, setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
      rw [h t (le_of_lt ht) x hx, sub_self, mul_zero]]
    ring
  -- The loss g t = e^{-λ t} (tr x - tr (T_t x)) is continuous, nonnegative and integrates to 0.
  set g : ℝ → ℝ := fun t => Real.exp (-d.rate * t) * (d.tr x - d.tr (S.map t x))
  have hg : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (continuous_const.sub (d.tr.continuous.comp (S.continuous_map_apply x)))
  have hg0 : ∫ t in Ioi 0, g t = 0 := by
    have := S.rate_mul_tr_laplace x
    rw [h x hx] at this
    exact (mul_eq_zero.1 (by linarith : d.rate * ∫ t in Ioi 0, g t = 0)).resolve_left
      d.rate_pos.ne'
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g := ae_restrict_of_forall_mem measurableSet_Ioi
    fun s hs => mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (S.tr_map_le s (le_of_lt hs) x hx))
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae hnn (S.integrableOn_loss x)).1 hg0
  have heq : EqOn g 0 (Ioi 0) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioi hg.continuousOn continuousOn_const
  have heq' : EqOn g 0 (Set.Ici 0) := by
    simpa only [closure_Ioi] using heq.closure hg continuous_const
  have := heq' (show t ∈ Set.Ici 0 from ht)
  simp only [g, Pi.zero_apply, mul_eq_zero, Real.exp_ne_zero, false_or, sub_eq_zero] at this
  exact this.symm

/-- An evolution whose Laplace transform is the minimal resolvent, the minimal quantum dynamical
semigroup, preserves the trace exactly when the minimal resolvent does. -/
lemma conserved_iff_isConservative (hS : ∀ x, S.laplace x = d.minimalResolvent x) :
    (∀ t, 0 ≤ t → ∀ x, 0 ≤ x → d.tr (S.map t x) = d.tr x) ↔ d.IsConservative := by
  rw [S.conserved_iff]
  simp only [hS]
  rfl

/-- The Chebotarev–Fagnola criterion for the minimal quantum dynamical semigroup: under the
hypotheses of ResolventPerturbation.isConservative_of_lyapunov, the evolution whose Laplace
transform is the minimal resolvent preserves the trace at all times. -/
lemma conserved_of_lyapunov (hS : ∀ x, S.laplace x = d.minimalResolvent x)
    (hF : d.IsFormallyConservative) (c : E → ℝ≥0∞) {b : ℝ} (hb : b < d.rate)
    (hrate : ∀ x, 0 ≤ x → ENNReal.ofReal (d.tr (d.jump x)) ≤ c (d.free x))
    (hdrift : ∀ x, 0 ≤ x → c (d.jump x) + ENNReal.ofReal (d.rate - b) * c (d.free x) ≤ c x)
    (hdense : ∀ x, 0 ≤ x → x ∈ closure {y | 0 ≤ y ∧ c y ≠ ∞}) (t : ℝ) (ht : 0 ≤ t) (x : E)
    (hx : 0 ≤ x) : d.tr (S.map t x) = d.tr x :=
  (S.conserved_iff_isConservative hS).2
    (d.isConservative_of_lyapunov hF c hb hrate hdrift hdense) t ht x hx

end Evolution

/-! ## G. Positivity and minimality -/

omit [CompleteSpace E] in
lemma partialSum_add_le {R : E →L[ℝ] E}
    (hR : ∀ x, 0 ≤ x → d.free x + R (d.jump x) ≤ R x) (N : ℕ) {x : E} (hx : 0 ≤ x) :
    d.partialSum N x + R ((d.jump ^ N) x) ≤ R x := by
  induction N with
  | zero => simp [partialSum]
  | succ N ih =>
    rw [partialSum_succ, jump_pow_succ, add_assoc]
    exact (add_le_add le_rfl (hR _ (d.jump_pow_nonneg N hx))).trans ih

variable [OrderClosedTopology E]

lemma partialSum_le_minimalResolvent (N : ℕ) {x : E} (hx : 0 ≤ x) :
    d.partialSum N x ≤ d.minimalResolvent x :=
  ge_of_tendsto (d.tendsto_partialSum x)
    (eventually_atTop.2 ⟨N, fun _ hM => d.partialSum_mono hx hM⟩)

/-- The minimal resolvent is positive. -/
lemma minimalResolvent_nonneg {x : E} (hx : 0 ≤ x) : 0 ≤ d.minimalResolvent x :=
  (d.partialSum_nonneg 0 hx).trans (d.partialSum_le_minimalResolvent 0 hx)

/-- The minimal resolvent lies below every positive supersolution of the resolvent equation
`R ≥ R⁰ + R K`, in particular below the resolvent of every positive solution of the master
equation with the same generator. -/
lemma minimalResolvent_le {R : E →L[ℝ] E} (hR₀ : ∀ x, 0 ≤ x → 0 ≤ R x)
    (hR : ∀ x, 0 ≤ x → d.free x + R (d.jump x) ≤ R x) {x : E} (hx : 0 ≤ x) :
    d.minimalResolvent x ≤ R x :=
  le_of_tendsto' (d.tendsto_partialSum x) fun N =>
    (le_add_of_nonneg_right (hR₀ _ (d.jump_pow_nonneg N hx))).trans
      (d.partialSum_add_le hR N hx)

end ResolventPerturbation
