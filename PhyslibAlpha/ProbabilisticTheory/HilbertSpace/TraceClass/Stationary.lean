/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.TraceClass.MasterResolvent

/-!
# Stationary states of quantum Markov semigroups on the trace class

A quantum Markov semigroup on the trace class of a Hilbert space of any dimension that satisfies
a Doeblin condition has a unique stationary state, and every state converges to it exponentially
fast in trace norm.

## i. Overview

In finite dimension (`MatrixMap.exists_stationary`) a stationary state exists by compactness of
the density matrices. In infinite dimension the density operators are not compact and a stationary
state need not exist: probability can escape to infinity. The Doeblin condition replaces
compactness. It asks for a time `t₀ > 0`, a state `ω` and `δ > 0` with
`T_{t₀} ρ ≥ δ Tr(ρ) ω` for every positive `ρ`: after time `t₀`, a fixed fraction `δ` of every
state has been moved to `ω`.

- Positive, trace-preserving maps are contractions in trace norm. This uses the Jordan
  decomposition `x = x⁺ - x⁻` with `‖x‖₁ = Tr x⁺ + Tr x⁻`.
- Under the Doeblin condition `T_{t₀}` contracts trace-zero self-adjoint operators by `1 - δ`:
  if `Tr x = 0`, both `T_{t₀} x^± - δ Tr(x⁺) ω` are positive with trace `(1 - δ) ‖x‖₁ / 2`.
- The iterates `T_{t₀}ⁿ ω` form a Cauchy sequence in the closed set of states. Its limit is fixed
  by `T_{t₀}`, hence by the whole semigroup, and it attracts every state at the rate
  `(1 - δ)^⌊t / t₀⌋`.

Everything takes place in the real ordered Banach space of self-adjoint trace-class operators;
the result is then transferred to completely positive, trace-preserving semigroups on the trace
class.

## ii. Key results

- `SelfAdjointTraceClass.exists_sub_eq_norm` : the Jordan decomposition with `‖x‖₁ = Tr |x|`.
- `SelfAdjointTraceClass.norm_apply_le` : positive trace-preserving maps are trace-norm
  contractions.
- `SelfAdjointTraceClass.norm_apply_le_of_doeblin` : the Doeblin contraction of trace-zero
  operators.
- `SelfAdjointTraceClass.exists_stationary_of_doeblin` : existence of a stationary state and
  exponential convergence.
- `SelfAdjointTraceClass.stationary_unique_of_doeblin` : uniqueness of the stationary state.
- `TraceClass.exists_stationary_of_doeblin` : the same for completely positive, trace-preserving
  semigroups on the trace class.

## iii. Table of contents

- A. The Jordan decomposition
- B. Positive trace-preserving maps
- C. The Doeblin contraction
- D. Stationary states of semigroups
- E. Quantum Markov semigroups on the trace class

## iv. References

- R. Carbone, F. Fagnola, *Exponential L²-convergence of quantum Markov semigroups on B(h)*,
  Math. Notes 68, 452 (2000). https://doi.org/10.1007/BF02676724
- M. B. Ruskai, *Beyond strong subadditivity? Improved bounds on the contraction of generalized
  relative entropy*, Rev. Math. Phys. 6, 1147 (1994), §2 (trace-norm contraction coefficients).
  https://doi.org/10.1142/S0129055X94000407
-/

@[expose] public noncomputable section

namespace PhyslibAlpha.ProbabilisticTheory.TraceClass

open Filter Topology
open scoped ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace SelfAdjointTraceClass

/-! ## A. The Jordan decomposition -/

/-- Every self-adjoint trace-class operator is `x⁺ - x⁻` with `‖x‖₁ = Tr x⁺ + Tr x⁻`. -/
lemma exists_sub_eq_norm (x : SelfAdjointTraceClass H) :
    ∃ a b : SelfAdjointTraceClass H, 0 ≤ a ∧ 0 ≤ b ∧ x = a - b ∧
      ‖x‖ = realTrace a + realTrace b := by
  have hx := isSelfAdjoint_op x
  have hp := CFC.posPart_nonneg (op x)
  have hn := CFC.negPart_nonneg (op x)
  set a : SelfAdjointTraceClass H :=
    ⟨⟨(op x)⁺, isTraceClass_posPart_of_isSelfAdjoint hx x.1.2⟩, IsSelfAdjoint.of_nonneg hp⟩
  set b : SelfAdjointTraceClass H :=
    ⟨⟨(op x)⁻, isTraceClass_negPart_of_isSelfAdjoint hx x.1.2⟩, IsSelfAdjoint.of_nonneg hn⟩
  have ha : (0 : SelfAdjointTraceClass H) ≤ a := hp
  have hb : (0 : SelfAdjointTraceClass H) ≤ b := hn
  have hab : op (a + b) = CFC.abs (op x) := by
    rw [op_add]
    exact CFC.posPart_add_negPart (op x) hx
  refine ⟨a, b, ha, hb, op_injective (CFC.posPart_sub_negPart (op x) hx).symm, ?_⟩
  rw [← map_add, ← norm_eq_realTrace (add_nonneg ha hb)]
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℂ H
  change ‖x.1‖ = ‖(a + b).1‖
  rw [norm_eq_traceNorm, norm_eq_traceNorm, traceNorm_eq_of_hilbertBasis _ e,
    traceNorm_eq_of_hilbertBasis _ e]
  change ∑' i, (inner ℂ (e i) (CFC.abs (op x) (e i))).re =
    ∑' i, (inner ℂ (e i) (CFC.abs (op (a + b)) (e i))).re
  rw [hab, CFC.abs_of_nonneg (CFC.abs (op x)) (CFC.abs_nonneg _)]

lemma realTrace_nonneg {x : SelfAdjointTraceClass H} (hx : 0 ≤ x) : 0 ≤ realTrace x := by
  rw [← norm_eq_realTrace hx]
  exact norm_nonneg _

/-! ## B. Positive trace-preserving maps -/

section Map

variable {S : SelfAdjointTraceClass H →L[ℝ] SelfAdjointTraceClass H}
  (hpos : ∀ x, 0 ≤ x → 0 ≤ S x) (htr : ∀ x, realTrace (S x) = realTrace x)
include hpos htr

/-- A positive, trace-preserving map is a contraction in trace norm. -/
lemma norm_apply_le (x : SelfAdjointTraceClass H) : ‖S x‖ ≤ ‖x‖ := by
  obtain ⟨a, b, ha, hb, rfl, hn⟩ := exists_sub_eq_norm x
  rw [hn, map_sub]
  calc ‖S a - S b‖ ≤ ‖S a‖ + ‖S b‖ := norm_sub_le _ _
    _ = realTrace (S a) + realTrace (S b) := by
      rw [norm_eq_realTrace (hpos a ha), norm_eq_realTrace (hpos b hb)]
    _ = realTrace a + realTrace b := by rw [htr, htr]

/-! ## C. The Doeblin contraction -/

omit hpos in
/-- **Doeblin contraction.** If `S ρ ≥ δ Tr(ρ) ω` for every positive `ρ`, where `Tr ω = 1`, then
`S` contracts trace-zero operators by the factor `1 - δ`. -/
lemma norm_apply_le_of_doeblin {δ : ℝ} {ω : SelfAdjointTraceClass H} (hω : realTrace ω = 1)
    (hD : ∀ a, 0 ≤ a → (δ * realTrace a) • ω ≤ S a) {x : SelfAdjointTraceClass H}
    (hx : realTrace x = 0) : ‖S x‖ ≤ (1 - δ) * ‖x‖ := by
  obtain ⟨a, b, ha, hb, rfl, hn⟩ := exists_sub_eq_norm x
  have hs : realTrace a = realTrace b := by
    rw [map_sub, sub_eq_zero] at hx
    exact hx
  set c := (δ * realTrace a) • ω
  have h1 : 0 ≤ S a - c := sub_nonneg.mpr (hD a ha)
  have h2 : 0 ≤ S b - c := sub_nonneg.mpr (by simpa only [c, hs] using hD b hb)
  have he : S (a - b) = (S a - c) - (S b - c) := by
    rw [map_sub]
    abel
  rw [he, hn]
  calc ‖(S a - c) - (S b - c)‖ ≤ ‖S a - c‖ + ‖S b - c‖ := norm_sub_le _ _
    _ = realTrace (S a - c) + realTrace (S b - c) := by
      rw [norm_eq_realTrace h1, norm_eq_realTrace h2]
    _ = (1 - δ) * (realTrace a + realTrace b) := by
      simp only [c, map_sub, map_smul, htr, hω, smul_eq_mul]
      rw [hs]
      ring

omit htr in
lemma pow_nonneg_apply (n : ℕ) {x : SelfAdjointTraceClass H} (hx : 0 ≤ x) : 0 ≤ (S ^ n) x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ']
    exact hpos _ ih

omit hpos in
lemma realTrace_pow_apply (n : ℕ) (x : SelfAdjointTraceClass H) :
    realTrace ((S ^ n) x) = realTrace x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    exact (htr _).trans ih

omit hpos in
lemma norm_pow_apply_le_of_doeblin {δ : ℝ} {ω : SelfAdjointTraceClass H} (hω : realTrace ω = 1)
    (hD : ∀ a, 0 ≤ a → (δ * realTrace a) • ω ≤ S a) (hδ : δ ≤ 1) (n : ℕ)
    {x : SelfAdjointTraceClass H} (hx : realTrace x = 0) :
    ‖(S ^ n) x‖ ≤ (1 - δ) ^ n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_assoc]
    refine (norm_apply_le_of_doeblin htr hω hD (x := (S ^ n) x) ?_).trans ?_
    · rw [realTrace_pow_apply htr, hx]
    · exact mul_le_mul_of_nonneg_left ih (by linarith)

omit hpos in
/-- Two states fixed by a Doeblin map coincide. -/
lemma eq_of_doeblin {δ : ℝ} (hδ : 0 < δ) {ω : SelfAdjointTraceClass H} (hω : realTrace ω = 1)
    (hD : ∀ a, 0 ≤ a → (δ * realTrace a) • ω ≤ S a) {ρ σ : SelfAdjointTraceClass H}
    (hρ : S ρ = ρ) (hσ : S σ = σ) (htrace : realTrace σ = realTrace ρ) : σ = ρ := by
  have h := norm_apply_le_of_doeblin htr hω hD (x := σ - ρ)
    (by rw [map_sub, htrace, sub_self])
  rw [map_sub, hρ, hσ] at h
  have h0 : ‖σ - ρ‖ = 0 := by nlinarith [norm_nonneg (σ - ρ)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

end Map

/-! ## D. Stationary states of semigroups -/

section Semigroup

variable {T : ℝ → SelfAdjointTraceClass H →L[ℝ] SelfAdjointTraceClass H} (h0 : T 0 = 1)
  (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → T (s + t) = T s * T t)
  (hpos : ∀ t, 0 ≤ t → ∀ x, 0 ≤ x → 0 ≤ T t x)
  (htr : ∀ t, 0 ≤ t → ∀ x, realTrace (T t x) = realTrace x)
  {t₀ : ℝ} (ht₀ : 0 < t₀) {δ : ℝ} (hδ : 0 < δ) {ω : SelfAdjointTraceClass H} (hω0 : 0 ≤ ω)
  (hω : realTrace ω = 1) (hD : ∀ a, 0 ≤ a → (δ * realTrace a) • ω ≤ T t₀ a)
include h0 hadd hpos htr ht₀ hδ hω0 hω hD

omit hpos htr hδ hω0 hω hD in
lemma semigroup_natCast_mul (n : ℕ) : T (n * t₀) = T t₀ ^ n := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, hadd _ _ (by positivity) ht₀.le, ih, pow_succ]

/-- **Existence of a stationary state and exponential convergence.** Under the Doeblin condition
`T_{t₀} ρ ≥ δ Tr(ρ) ω`, the semigroup has a stationary state `ρ_∞`, and every state `σ` satisfies
`‖T_t σ - ρ_∞‖₁ ≤ 2 (1 - δ)^⌊t / t₀⌋`. -/
theorem exists_stationary_of_doeblin :
    ∃ ρ : SelfAdjointTraceClass H, 0 ≤ ρ ∧ realTrace ρ = 1 ∧ (∀ t, 0 ≤ t → T t ρ = ρ) ∧
      ∀ σ, 0 ≤ σ → realTrace σ = 1 → ∀ t, 0 ≤ t →
        ‖T t σ - ρ‖ ≤ 2 * (1 - δ) ^ ⌊t / t₀⌋₊ := by
  set S := T t₀
  have hSpos := hpos t₀ ht₀.le
  have hStr := htr t₀ ht₀.le
  have hδ1 : δ ≤ 1 := by
    have h := realTrace_nonneg (sub_nonneg.mpr (hD ω hω0))
    rw [map_sub, map_smul, hStr, hω, smul_eq_mul] at h
    linarith
  set u : ℕ → SelfAdjointTraceClass H := fun n => (S ^ n) ω
  have hu (n : ℕ) : dist (u n) (u (n + 1)) ≤ ‖ω - S ω‖ * (1 - δ) ^ n := by
    rw [dist_eq_norm]
    have he : u n - u (n + 1) = (S ^ n) (ω - S ω) := by
      change (S ^ n) ω - (S ^ (n + 1)) ω = _
      rw [map_sub, pow_succ]
      rfl
    rw [he, mul_comm]
    exact norm_pow_apply_le_of_doeblin hStr hω hD hδ1 n (by rw [map_sub, hStr, sub_self])
  have hcs : CauchySeq u := cauchySeq_of_le_geometric (1 - δ) ‖ω - S ω‖ (by linarith) hu
  obtain ⟨ρ, hρ⟩ := cauchySeq_tendsto_of_complete hcs
  have hρ0 : 0 ≤ ρ := ge_of_tendsto' hρ fun n => pow_nonneg_apply hSpos n hω0
  have hρ1 : realTrace ρ = 1 := by
    refine tendsto_nhds_unique ((realTrace.continuous.tendsto ρ).comp hρ) ?_
    have h (n : ℕ) : (realTrace ∘ u) n = 1 := (realTrace_pow_apply hStr n ω).trans hω
    exact tendsto_const_nhds.congr fun n => (h n).symm
  have hSρ : S ρ = ρ := by
    refine tendsto_nhds_unique ((S.continuous.tendsto ρ).comp hρ) ?_
    convert hρ.comp (tendsto_add_atTop_nat 1) using 1
    funext n
    simp only [Function.comp_apply, u, pow_succ']
    rfl
  have hstat (t : ℝ) (ht : 0 ≤ t) : T t ρ = ρ := by
    refine eq_of_doeblin hStr hδ hω hD hSρ ?_ (htr t ht ρ)
    have hc : S * T t = T t * S := by
      rw [← hadd _ _ ht₀.le ht, ← hadd _ _ ht ht₀.le, add_comm]
    calc S (T t ρ) = (S * T t) ρ := rfl
      _ = T t (S ρ) := by rw [hc]; rfl
      _ = T t ρ := by rw [hSρ]
  refine ⟨ρ, hρ0, hρ1, hstat, fun σ hσ0 hσ1 t ht => ?_⟩
  set n := ⌊t / t₀⌋₊
  have hn : (n : ℝ) * t₀ ≤ t := by
    have h := Nat.floor_le (div_nonneg ht ht₀.le)
    rwa [le_div_iff₀ ht₀] at h
  have hr : 0 ≤ t - n * t₀ := by linarith
  have hT : T t = T (t - n * t₀) * S ^ n := by
    rw [← semigroup_natCast_mul h0 hadd ht₀ n, ← hadd _ _ hr (by positivity)]
    congr 1
    ring
  have hdiff : T t σ - ρ = T (t - n * t₀) ((S ^ n) (σ - ρ)) := by
    conv_lhs => rw [← hstat t ht]
    rw [← map_sub, hT]
    rfl
  have hσρ : ‖σ - ρ‖ ≤ 2 := by
    calc ‖σ - ρ‖ ≤ ‖σ‖ + ‖ρ‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_eq_realTrace hσ0, norm_eq_realTrace hρ0, hσ1, hρ1]; norm_num
  rw [hdiff]
  calc ‖T (t - n * t₀) ((S ^ n) (σ - ρ))‖ ≤ ‖(S ^ n) (σ - ρ)‖ :=
        norm_apply_le (hpos _ hr) (htr _ hr) _
    _ ≤ (1 - δ) ^ n * ‖σ - ρ‖ :=
        norm_pow_apply_le_of_doeblin hStr hω hD hδ1 n (by rw [map_sub, hσ1, hρ1, sub_self])
    _ ≤ (1 - δ) ^ n * 2 := mul_le_mul_of_nonneg_left hσρ (pow_nonneg (by linarith) n)
    _ = 2 * (1 - δ) ^ n := mul_comm _ _

omit h0 hadd hpos hω0 in
/-- **Uniqueness of the stationary state** under the Doeblin condition. -/
theorem stationary_unique_of_doeblin {ρ σ : SelfAdjointTraceClass H} (hρ1 : realTrace ρ = 1)
    (hρ : ∀ t, 0 ≤ t → T t ρ = ρ) (hσ1 : realTrace σ = 1) (hσ : ∀ t, 0 ≤ t → T t σ = σ) :
    σ = ρ :=
  eq_of_doeblin (htr t₀ ht₀.le) hδ hω hD (hρ t₀ ht₀.le) (hσ t₀ ht₀.le) (by rw [hσ1, hρ1])

end Semigroup

end SelfAdjointTraceClass

/-! ## E. Quantum Markov semigroups on the trace class -/

open SelfAdjointTraceClass

/-- The trace of a positive trace-class operator is a nonnegative real number. -/
lemma tracePairing_one_nonneg {ρ : TraceClass H} (hρ : 0 ≤ ρ.1) : 0 ≤ tracePairing 1 ρ := by
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℂ H
  rw [tracePairing_one_eq_trace, trace_eq_of_hilbertBasis ρ.2 e]
  have hp := (ContinuousLinearMap.nonneg_iff_isPositive.mp hρ).inner_nonneg_right
  exact tsum_nonneg fun i => hp (e i)

lemma tracePairing_one_eq_of_nonneg {ρ : TraceClass H} (hρ : 0 ≤ ρ.1)
    (h : (tracePairing 1 ρ).re = 1) : tracePairing 1 ρ = 1 := by
  have h0 := Complex.nonneg_iff.mp (tracePairing_one_nonneg hρ)
  exact Complex.ext (by simpa using h) (by simpa using h0.2.symm)

/-- **Stationary states of quantum Markov semigroups.** Let `T_t` be a semigroup of completely
positive, trace-preserving maps on the trace class of a Hilbert space of any dimension. If after
some time `t₀ > 0` every state retains a fraction `δ > 0` of a fixed state `ω`,
`T_{t₀} ρ ≥ δ Tr(ρ) ω` for `ρ ≥ 0`, then there is exactly one stationary state `ρ_∞`, and
`‖T_t σ - ρ_∞‖₁ ≤ 2 (1 - δ)^⌊t / t₀⌋` for every state `σ`. -/
theorem exists_stationary_of_doeblin (T : ℝ → TraceClass H →L[ℂ] TraceClass H) (h0 : T 0 = 1)
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → T (s + t) = T s * T t)
    (hcp : ∀ t, 0 ≤ t → IsCompletelyPositive (T t))
    (htp : ∀ t, 0 ≤ t → ∀ ρ, tracePairing 1 (T t ρ) = tracePairing 1 ρ)
    {t₀ δ : ℝ} (ht₀ : 0 < t₀) (hδ : 0 < δ) (ω : TraceClass H) (hω0 : 0 ≤ ω.1)
    (hω : tracePairing 1 ω = 1)
    (hD : ∀ ρ : TraceClass H, 0 ≤ ρ.1 →
      (((δ * (tracePairing 1 ρ).re : ℝ) : ℂ) • ω).1 ≤ (T t₀ ρ).1) :
    ∃ ρ : TraceClass H, 0 ≤ ρ.1 ∧ tracePairing 1 ρ = 1 ∧ (∀ t, 0 ≤ t → T t ρ = ρ) ∧
      (∀ σ : TraceClass H, 0 ≤ σ.1 → tracePairing 1 σ = 1 → ∀ t, 0 ≤ t →
        ‖T t σ - ρ‖ ≤ 2 * (1 - δ) ^ ⌊t / t₀⌋₊) ∧
      ∀ σ : TraceClass H, 0 ≤ σ.1 → tracePairing 1 σ = 1 → (∀ t, 0 ≤ t → T t σ = σ) →
        σ = ρ := by
  have hsa (t : ℝ) (X : TraceClass H) (hX : IsSelfAdjoint X.1) : IsSelfAdjoint (T (max t 0) X).1 :=
    (hcp _ (le_max_right t 0)).isSelfAdjoint hX
  set R : ℝ → SelfAdjointTraceClass H →L[ℝ] SelfAdjointTraceClass H :=
    fun t => restrict (T (max t 0)) (hsa t)
  have hR (t : ℝ) (ht : 0 ≤ t) (x : SelfAdjointTraceClass H) :
      ((R t x : SelfAdjointTraceClass H) : TraceClass H) = T t x.1 := by
    change T (max t 0) x.1 = T t x.1
    rw [max_eq_left ht]
  have hRext (t : ℝ) (ht : 0 ≤ t) (x y : SelfAdjointTraceClass H) (h : T t x.1 = y.1) :
      R t x = y := Subtype.ext ((hR t ht x).trans h)
  have htr' (x : SelfAdjointTraceClass H) : realTrace x = (tracePairing 1 x.1).re := rfl
  have h0' : R 0 = 1 := by
    ext1 x
    exact hRext 0 le_rfl x x (by rw [h0]; rfl)
  have hadd' (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : R (s + t) = R s * R t := by
    ext1 x
    refine hRext _ (add_nonneg hs ht) _ _ ?_
    change T (s + t) x.1 = ((R s (R t x) : SelfAdjointTraceClass H) : TraceClass H)
    rw [hR s hs, hR t ht, hadd s t hs ht]
    rfl
  have hpos' (t : ℝ) (ht : 0 ≤ t) (x : SelfAdjointTraceClass H) (hx : 0 ≤ x) : 0 ≤ R t x :=
    restrict_nonneg _ (hcp _ (le_max_right t 0)) hx
  have htrR (t : ℝ) (ht : 0 ≤ t) (x : SelfAdjointTraceClass H) :
      realTrace (R t x) = realTrace x := by
    rw [htr', htr', hR t ht, htp t ht]
  set ω' : SelfAdjointTraceClass H := ⟨ω, IsSelfAdjoint.of_nonneg hω0⟩
  have hω0' : 0 ≤ ω' := hω0
  have hω' : realTrace ω' = 1 := by rw [htr']; simp [ω', hω]
  have hD' (a : SelfAdjointTraceClass H) (ha : 0 ≤ a) :
      (δ * realTrace a) • ω' ≤ R t₀ a := by
    rw [le_iff]
    change ((((δ * realTrace a : ℝ) : ℂ) • ω).1) ≤ (((R t₀ a : SelfAdjointTraceClass H) :
      TraceClass H)).1
    rw [hR t₀ ht₀.le, htr']
    exact hD a.1 ha
  obtain ⟨ρ, hρ0, hρ1, hstat, hconv⟩ :=
    SelfAdjointTraceClass.exists_stationary_of_doeblin h0' hadd' hpos' htrR ht₀ hδ hω0' hω' hD'
  refine ⟨ρ.1, hρ0, tracePairing_one_eq_of_nonneg hρ0 hρ1, fun t ht => ?_, fun σ hσ0 hσ1 t ht => ?_,
    fun σ hσ0 hσ1 hσ => ?_⟩
  · rw [← hR t ht, hstat t ht]
  · set σ' : SelfAdjointTraceClass H := ⟨σ, IsSelfAdjoint.of_nonneg hσ0⟩
    have h := hconv σ' hσ0 (by rw [htr']; simp [σ', hσ1]) t ht
    rw [← hR t ht σ']
    exact h
  · set σ' : SelfAdjointTraceClass H := ⟨σ, IsSelfAdjoint.of_nonneg hσ0⟩
    have h := stationary_unique_of_doeblin htrR ht₀ hδ hω' hD' hρ1
      (ρ := ρ) (σ := σ') hstat (by rw [htr']; simp [σ', hσ1])
      fun t ht => hRext t ht σ' σ' (hσ t ht)
    exact congrArg Subtype.val h

end PhyslibAlpha.ProbabilisticTheory.TraceClass
