/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.Mathematics.Variational.Rellich
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# Compactness of tight sequences in `H¹` and lower semicontinuity of the kinetic energy

A sequence in `H¹(E)` that is bounded and tight (its `L²` mass outside large balls is
uniformly small) has a subsequence converging in `L²`, and the kinetic energy `∫ ‖∇u‖²` is
lower semicontinuous along `L²` convergence of `H¹`-bounded sequences.

## i. Overview

Tight sequences are reduced to the local Rellich theorem of `Rellich` by the scaled cutoffs
`χ_R(x) = ψ(x / R)`, with `ψ` a smooth bump equal to one on the unit ball. Multiplying by
`χ_R` keeps the sequence bounded in `H¹` with support in the ball of radius `2R`, and the
remainder `(1 - χ_R) u` is small in `L²` uniformly in the sequence by tightness. A diagonal
argument over `R = 1, 2, …` gives one subsequence that converges for every cutoff, and the
tightness turns these into the Cauchy property in `L²`.

For the kinetic energy, Mathlib has no weak compactness theorem for Hilbert spaces, so section
E proves it: a diagonal argument makes `⟪x_k, x_j⟫` converge for all `j`, the directions of
convergence form a closed subspace containing the closed span of the sequence, the orthogonal
complement contributes zero, and the Riesz representation gives the weak limit. Applied to
the gradients in `L²(E; E)` and tested against `φ v` for smooth compactly supported `φ`, the
weak limit is a weak gradient of the `L²` limit, and its norm is at most the liminf of the
norms.

## ii. Key results

- `exists_subseq_tendsto_of_tight` : bounded tight sequences in `H¹` are precompact in `L²`.
- `exists_subseq_tendsto_inner` : bounded sequences in a real Hilbert space have weakly
  convergent subsequences.
- `HasWeakGrad.of_tendsto` : the `L²` limit of an `H¹`-bounded sequence lies in `H¹`, with
  kinetic energy at most the eventual bound of the kinetic energies.

## iii. Table of contents

- A. Diagonal subsequences
- B. Scaled cutoffs
- C. Localizing with the cutoff
- D. Compactness of tight sequences
- E. Weak sequential compactness in Hilbert spaces
- F. Closedness of the weak gradient and lower semicontinuity of the kinetic energy

## iv. References

- E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS (2001), Theorems 2.18 and 8.6.
- P.-L. Lions, *The concentration-compactness principle in the calculus of variations. The
  locally compact case. Part I*, Ann. Inst. H. Poincaré Anal. Non Linéaire 1 (1984), 109–145.
-/

@[expose] public noncomputable section

namespace ConcentrationCompactness

open MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient
open InnerProductSpace

/-! ## A. Diagonal subsequences -/

/-- The diagonal argument: if for every `n`, every sequence of indices has a further
subsequence along which `a n` converges, then a single subsequence makes every `a n`
converge. -/
lemma exists_subseq_forall_tendsto {X : Type*} [TopologicalSpace X] (a : ℕ → ℕ → X)
    (h : ∀ n (ψ : ℕ → ℕ), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ L, Tendsto (fun k => a n (ψ (σ k))) atTop (𝓝 L)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, ∃ L, Tendsto (fun k => a n (φ k)) atTop (𝓝 L) := by
  choose σ hσ L hL using h
  let Ψ : ℕ → ℕ → ℕ := fun n => Nat.rec (σ 0 id) (fun m Ψm => Ψm ∘ σ (m + 1) Ψm) n
  have hΨ0 : Ψ 0 = σ 0 id := rfl
  have hΨs : ∀ m, Ψ (m + 1) = Ψ m ∘ σ (m + 1) (Ψ m) := fun _ => rfl
  have hmono : ∀ m, StrictMono (Ψ m) := by
    intro m; induction m with
    | zero => rw [hΨ0]; exact hσ 0 id
    | succ m ih => rw [hΨs]; exact ih.comp (hσ _ _)
  -- later stages are subsequences of earlier ones
  have hsub : ∀ n m, n ≤ m → ∀ k, ∃ j ≥ k, Ψ m k = Ψ n j := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun k => ⟨k, le_rfl, rfl⟩
    | succ m _ ih =>
      intro k
      obtain ⟨j, hj, he⟩ := ih (σ (m + 1) (Ψ m) k)
      exact ⟨j, ((hσ _ _).id_le k).trans hj, by rw [hΨs]; exact he⟩
  refine ⟨fun k => Ψ k k, strictMono_nat_of_lt_succ fun k => ?_, fun n => ?_⟩
  · obtain ⟨j, hj, he⟩ := hsub k (k + 1) k.le_succ (k + 1)
    rw [he]; exact hmono k (by omega)
  · -- `Ψ n` converges; for `n = 0` use `Ψ 0 = id ∘ σ 0 id`
    obtain ⟨l, hconv⟩ : ∃ l, Tendsto (fun k => a n (Ψ n k)) atTop (𝓝 l) := by
      cases n with
      | zero => exact ⟨_, by simpa [hΨ0] using hL 0 id⟩
      | succ n => exact ⟨_, by rw [hΨs]; exact hL (n + 1) (Ψ n)⟩
    refine ⟨l, tendsto_atTop_nhds.2 fun U hU hUo => ?_⟩
    obtain ⟨N, hN⟩ := (tendsto_atTop_nhds.1 hconv) U hU hUo
    refine ⟨max n N, fun k hk => ?_⟩
    obtain ⟨j, hj, he⟩ := hsub n k (le_of_max_le_left hk) k
    show a n (Ψ k k) ∈ U
    rw [he]; exact hN j (by omega)

/-! ## B. Scaled cutoffs -/

/-- The fixed bump function equal to `1` on the unit ball and supported in the ball of
radius `2`. -/
def unitBump (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The cutoff at scale `R`: `1` on the ball of radius `R`, `0` outside the ball of radius
`2R`. -/
def cutoff (R : ℝ) (x : E) : ℝ := unitBump E (R⁻¹ • x)

omit [MeasurableSpace E] [BorelSpace E] in
lemma contDiff_cutoff (R : ℝ) : ContDiff ℝ ∞ (cutoff (E := E) R) :=
  (unitBump E).contDiff.comp (contDiff_const_smul _)

omit [MeasurableSpace E] [BorelSpace E] in
lemma cutoff_nonneg (R : ℝ) (x : E) : 0 ≤ cutoff R x := (unitBump E).nonneg

omit [MeasurableSpace E] [BorelSpace E] in
lemma cutoff_le_one (R : ℝ) (x : E) : cutoff R x ≤ 1 := (unitBump E).le_one

omit [MeasurableSpace E] [BorelSpace E] in
lemma cutoff_eq_one {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) : cutoff R x = 1 := by
  refine (unitBump E).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hR)]
  show R⁻¹ * ‖x‖ ≤ 1
  rw [inv_mul_le_iff₀ hR, mul_one]; exact hx

omit [MeasurableSpace E] [BorelSpace E] in
lemma cutoff_eq_zero {R : ℝ} (hR : 0 < R) {x : E} (hx : 2 * R ≤ ‖x‖) : cutoff R x = 0 := by
  by_contra hne
  have h' : R⁻¹ • x ∈ Function.support (unitBump E) := hne
  rw [(unitBump E).support_eq] at h'
  have : R⁻¹ • x ∈ Metric.ball (0 : E) 2 := h'
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR),
    inv_mul_lt_iff₀ hR] at this
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
lemma gradient_cutoff_eq_zero {R : ℝ} (hR : 0 < R) {x : E} (hx : 2 * R < ‖x‖) :
    ∇ (cutoff R) x = 0 := by
  have hev : cutoff (E := E) R =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact cutoff_eq_zero hR (le_of_lt hy)
  rw [← (toDual ℝ E).map_eq_zero_iff, toDual_gradient, hev.fderiv_eq]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
lemma norm_gradient_eq_norm_fderiv (f : E → ℝ) (x : E) : ‖∇ f x‖ = ‖fderiv ℝ f x‖ := by
  rw [← toDual_gradient (f := f) (x := x), LinearIsometryEquiv.norm_map]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The gradient of the cutoff at scale `R` is bounded by `L / R`. -/
lemma exists_norm_gradient_cutoff_le : ∃ L, 0 ≤ L ∧ ∀ R, 0 < R → ∀ x : E,
    ‖∇ (cutoff R) x‖ ≤ L / R := by
  have hc : Continuous (fderiv ℝ (unitBump E)) :=
    (unitBump E).contDiff.continuous_fderiv (n := 1) one_ne_zero
  obtain ⟨L, hL⟩ :=
    hc.bounded_above_of_compact_support ((unitBump E).hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨max L 0, le_max_right _ _, fun R hR x => ?_⟩
  rw [norm_gradient_eq_norm_fderiv]
  have hd : HasFDerivAt (cutoff (E := E) R)
      ((fderiv ℝ (unitBump E) (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E)) x := by
    have h1 := ((unitBump E).contDiff (n := 1)).differentiable one_ne_zero (R⁻¹ • x)
    exact h1.hasFDerivAt.comp x ((ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul R⁻¹)
  rw [hd.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
  have hid : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  calc ‖fderiv ℝ (unitBump E) (R⁻¹ • x)‖ * (R⁻¹ * ‖ContinuousLinearMap.id ℝ E‖)
      ≤ max L 0 * (R⁻¹ * 1) := by
        gcongr
        exact (hL _).trans (le_max_left _ _)
    _ = max L 0 / R := by ring

/-! ## C. Localizing with the cutoff -/

variable {u : E → ℝ} {g : E → E}

/-- Multiplying by the cutoff at scale `R` keeps `H¹`, with the product rule. -/
lemma HasWeakGrad.cutoff (h : HasWeakGrad u g) {R : ℝ} (hR : 0 < R) :
    HasWeakGrad (fun x => cutoff R x * u x) (fun x => cutoff R x • g x + u x • ∇ (cutoff R) x) := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_gradient_cutoff_le (E := E)
  refine h.mul_left (contDiff_cutoff R) (C := max 1 (L / R)) (fun x => ?_)
    fun x => (hL R hR x).trans (le_max_right _ _)
  rw [abs_of_nonneg (cutoff_nonneg R x)]; exact (cutoff_le_one R x).trans (le_max_left _ _)

/-- The squared `L²` norm of `χ_R u` is at most that of `u`. -/
lemma integral_sq_cutoff_mul_le (h : HasWeakGrad u g) (R : ℝ) :
    ∫ x, (cutoff R x * u x) ^ 2 ≤ ∫ x, u x ^ 2 := by
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    h.memLp.integrable_sq (Eventually.of_forall fun x => ?_)
  show (cutoff R x * u x) ^ 2 ≤ u x ^ 2
  rw [mul_pow]
  have h0 := cutoff_nonneg R x
  have h1 := cutoff_le_one R x
  have : cutoff R x ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (u x)]

/-- The gradient of `χ_R u` is bounded in `L²` by `2 ‖∇u‖² + 2 (L/R)² ‖u‖²`. -/
lemma integral_norm_sq_grad_cutoff_le (h : HasWeakGrad u g) {R L : ℝ} (hR : 0 < R)
    (hL : ∀ x : E, ‖∇ (cutoff R) x‖ ≤ L / R) :
    ∫ x, ‖cutoff R x • g x + u x • ∇ (cutoff R) x‖ ^ 2 ≤
      2 * (∫ x, ‖g x‖ ^ 2) + 2 * (L / R) ^ 2 * ∫ x, u x ^ 2 := by
  have k := h.cutoff hR
  have i1 := (memLp_two_iff_integrable_sq_norm k.memLp_grad.aestronglyMeasurable).1 k.memLp_grad
  have ig := (memLp_two_iff_integrable_sq_norm h.memLp_grad.aestronglyMeasurable).1 h.memLp_grad
  have iu := h.memLp.integrable_sq
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (ig.const_mul _)
    (iu.const_mul _)]
  refine integral_mono i1 ((ig.const_mul _).add (iu.const_mul _)) fun x => ?_
  have ha : ‖cutoff R x • g x‖ ≤ ‖g x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cutoff_nonneg R x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_le_one R x)
  have hb : ‖u x • ∇ (cutoff R) x‖ ≤ |u x| * (L / R) := by
    rw [norm_smul, Real.norm_eq_abs]; gcongr; exact hL x
  have htri := norm_add_le (cutoff R x • g x) (u x • ∇ (cutoff R) x)
  have hsq : ‖cutoff R x • g x + u x • ∇ (cutoff R) x‖ ^ 2 ≤
      (‖g x‖ + |u x| * (L / R)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (htri.trans (add_le_add ha hb)) 2
  have : (‖g x‖ + |u x| * (L / R)) ^ 2 ≤ 2 * ‖g x‖ ^ 2 + 2 * (L / R) ^ 2 * u x ^ 2 := by
    nlinarith [sq_nonneg (‖g x‖ - |u x| * (L / R)), sq_abs (u x)]
  linarith

/-! ## D. Compactness of tight sequences -/

/-- The `L²` norm of `(1 - χ_R) u` is controlled by the mass of `u` outside the ball of
radius `R`. -/
lemma integral_sq_one_sub_cutoff_mul_le (h : HasWeakGrad u g) {R : ℝ} (hR : 0 < R) :
    ∫ x, ((1 - cutoff R x) * u x) ^ 2 ≤ ∫ x in {x : E | R < ‖x‖}, u x ^ 2 := by
  have hm : MeasurableSet {x : E | R < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  rw [← integral_indicator hm]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((integrable_indicator_iff hm).2 h.memLp.integrable_sq.integrableOn)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : R < ‖x‖
  · show ((1 - cutoff R x) * u x) ^ 2 ≤ _
    rw [Set.indicator_of_mem (show x ∈ {x : E | R < ‖x‖} from hx), mul_pow]
    have h0 := cutoff_nonneg R x
    have h1 := cutoff_le_one R x
    have : (1 - cutoff R x) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (u x)]
  · show ((1 - cutoff R x) * u x) ^ 2 ≤ _
    rw [Set.indicator_of_notMem (show x ∉ {x : E | R < ‖x‖} from hx),
      cutoff_eq_one hR (not_lt.1 hx)]
    simp

/-- **Compactness of tight sequences in `H¹`.** A sequence bounded in `H¹` whose mass outside
large balls is uniformly small has a subsequence converging in `L²`. -/
theorem exists_subseq_tendsto_of_tight {u : ℕ → E → ℝ} {g : ℕ → E → E}
    (h : ∀ k, HasWeakGrad (u k) (g k)) {C : ℝ}
    (hbu : ∀ k, ∫ x, u k x ^ 2 ≤ C) (hbg : ∀ k, ∫ x, ‖g k x‖ ^ 2 ≤ C)
    (htight : ∀ ε > 0, ∃ R, ∀ k, ∫ x in {x : E | R < ‖x‖}, u k x ^ 2 ≤ ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Lp ℝ 2 (volume : Measure E),
      Tendsto (fun k => (h (φ k)).memLp.toLp (u (φ k))) atTop (𝓝 v) := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_gradient_cutoff_le (E := E)
  have hC : 0 ≤ C := (integral_nonneg fun x => sq_nonneg (u 0 x)).trans (hbu 0)
  have hpos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  -- the localized sequences
  have hc : ∀ (n : ℕ) k, HasWeakGrad (fun x => cutoff ((n : ℝ) + 1) x * u k x)
      (fun x => cutoff ((n : ℝ) + 1) x • g k x + u k x • ∇ (cutoff ((n : ℝ) + 1)) x) :=
    fun n k => (h k).cutoff (hpos n)
  let a : ℕ → ℕ → Lp ℝ 2 (volume : Measure E) := fun n k => (hc n k).memLp.toLp _
  have hdiag : ∀ n (ψ : ℕ → ℕ), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ v, Tendsto (fun k => a n (ψ (σ k))) atTop (𝓝 v) := by
    intro n ψ
    have hLn : L / ((n : ℝ) + 1) ≤ L := div_le_self hL0 (by linarith [hpos n])
    obtain ⟨σ, hσ, v, hv⟩ := exists_subseq_tendsto_of_hasWeakGrad (fun k => hc n (ψ k))
      (R := 2 * ((n : ℝ) + 1)) (C := 2 * C + 2 * L ^ 2 * C)
      (fun k x hx => by simp [cutoff_eq_zero (hpos n) hx.le])
      (fun k x hx => by simp [cutoff_eq_zero (hpos n) hx.le, gradient_cutoff_eq_zero (hpos n) hx])
      (fun k => (integral_sq_cutoff_mul_le (h (ψ k)) _).trans
        ((hbu _).trans (by nlinarith [sq_nonneg L])))
      (fun k => (integral_norm_sq_grad_cutoff_le (h (ψ k)) (hpos n) (hL _ (hpos n))).trans (by
        have h1 : (L / ((n : ℝ) + 1)) ^ 2 ≤ L ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hL0 (hpos n).le) hLn 2
        have h2 : 0 ≤ ∫ x, u (ψ k) x ^ 2 := integral_nonneg fun x => sq_nonneg (u (ψ k) x)
        have h3 := hbu (ψ k)
        have h4 := hbg (ψ k)
        nlinarith))
    exact ⟨σ, hσ, v, hv⟩
  obtain ⟨φ, hφ, hconv⟩ := exists_subseq_forall_tendsto a hdiag
  refine ⟨φ, hφ, cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)⟩
  obtain ⟨R, hR⟩ := htight ((ε / 4) ^ 2) (by positivity)
  set n := ⌈R⌉₊
  have hRn : R ≤ (n : ℝ) + 1 := (Nat.le_ceil R).trans (by linarith)
  obtain ⟨v, hv⟩ := hconv n
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hv.cauchySeq (ε / 4) (by positivity)
  -- the remainder outside the ball
  have hrest : ∀ k, MemLp (fun x => (1 - cutoff ((n : ℝ) + 1) x) * u k x) 2 := fun k =>
    ((h k).memLp.sub (hc n k).memLp).congr_norm
      ((continuous_const.sub (contDiff_cutoff _).continuous).aestronglyMeasurable.mul
        (h k).memLp.aestronglyMeasurable)
      (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring_nf)
  have hsplit : ∀ k, (h k).memLp.toLp (u k) = a n k + (hrest k).toLp _ := fun k => by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)
  have hsmall : ∀ k, ‖(hrest k).toLp (fun x => (1 - cutoff ((n : ℝ) + 1) x) * u k x)‖ ≤ ε / 4 :=
    fun k => by
      have hsq : ‖(hrest k).toLp (fun x => (1 - cutoff ((n : ℝ) + 1) x) * u k x)‖ ^ 2 ≤
          (ε / 4) ^ 2 := by
        rw [Lp.norm_sq_eq_integral_real]
        calc ∫ x, ((hrest k).toLp (fun x => (1 - cutoff ((n : ℝ) + 1) x) * u k x) : E → ℝ) x ^ 2
            = ∫ x, ((1 - cutoff ((n : ℝ) + 1) x) * u k x) ^ 2 :=
              integral_congr_ae ((hrest k).coeFn_toLp.mono fun x hx => by simp only [hx])
          _ ≤ ∫ x in {x : E | (n : ℝ) + 1 < ‖x‖}, u k x ^ 2 :=
              integral_sq_one_sub_cutoff_mul_le (h k) (hpos n)
          _ ≤ ∫ x in {x : E | R < ‖x‖}, u k x ^ 2 :=
              setIntegral_mono_set (h k).memLp.integrable_sq.integrableOn
                (Eventually.of_forall fun _ => sq_nonneg _)
                (Eventually.of_forall fun x hx => lt_of_le_of_lt hRn hx)
          _ ≤ (ε / 4) ^ 2 := hR k
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  refine ⟨N, fun m hm k hk => ?_⟩
  rw [hsplit, hsplit, dist_eq_norm]
  have hmk := hN m hm k hk
  rw [dist_eq_norm] at hmk
  calc ‖a n (φ m) + (hrest (φ m)).toLp _ - (a n (φ k) + (hrest (φ k)).toLp _)‖
      = ‖(a n (φ m) - a n (φ k)) + ((hrest (φ m)).toLp _ - (hrest (φ k)).toLp _)‖ := by
        congr 1; abel
    _ ≤ ‖a n (φ m) - a n (φ k)‖ + (‖(hrest (φ m)).toLp _‖ + ‖(hrest (φ k)).toLp _‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ < ε / 4 + (ε / 4 + ε / 4) := by
        have := hsmall (φ m); have := hsmall (φ k)
        exact add_lt_add_of_lt_of_le hmk (add_le_add (hsmall _) (hsmall _))
    _ < ε := by linarith

/-! ## E. Weak sequential compactness in Hilbert spaces -/

section Weak

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A bounded sequence in a real Hilbert space has a weakly convergent subsequence, and the
weak limit is no longer than any eventual bound on the norms. -/
theorem exists_subseq_tendsto_inner {x : ℕ → H} {B : ℝ} (hB : ∀ k, ‖x k‖ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : H,
      ∀ z, Tendsto (fun k => ⟪x (φ k), z⟫) atTop (𝓝 ⟪y, z⟫) := by
  -- a diagonal subsequence along which `⟪x k, x j⟫` converges for every `j`
  have hbd : ∀ j k, ‖⟪x k, x j⟫‖ ≤ B * B := fun j k =>
    (norm_inner_le_norm _ _).trans (mul_le_mul (hB k) (hB j) (norm_nonneg _)
      ((norm_nonneg _).trans (hB 0)))
  obtain ⟨φ, hφ, hdiag⟩ := exists_subseq_forall_tendsto (fun j k => ⟪x k, x j⟫) fun j ψ => by
    obtain ⟨l, -, σ, hσ, hl⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall
      (x := (0 : ℝ)) (r := B * B)) (x := fun k => ⟪x (ψ k), x j⟫)
      fun k => by simpa using hbd j (ψ k)
    exact ⟨σ, hσ, l, hl⟩
  -- the directions in which the inner products converge form a closed subspace
  let S : Submodule ℝ H :=
    { carrier := {z | ∃ l, Tendsto (fun k => ⟪x (φ k), z⟫) atTop (𝓝 l)}
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by simpa [inner_add_right] using ha.add hb⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c _ ⟨a, ha⟩ => ⟨c * a, by
        simpa [real_inner_smul_right] using ha.const_mul c⟩ }
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hSc : IsClosed (S : Set H) := by
    refine isClosed_of_closure_subset fun z hz => ?_
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.1 hz (ε / (4 * (B + 1))) (by positivity)
    obtain ⟨l, hl⟩ := hw
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hl.cauchySeq (ε / 2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hmn := hN m hm n hn
    rw [Real.dist_eq] at hmn ⊢
    have e : ∀ k, |⟪x (φ k), z⟫ - ⟪x (φ k), w⟫| ≤ B * (ε / (4 * (B + 1))) := fun k => by
      rw [← inner_sub_right]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (hB _) ?_ (norm_nonneg _) hB0)
      rw [← dist_eq_norm]; exact hzw.le
    have hBε : B * (ε / (4 * (B + 1))) ≤ ε / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have := e m; have := e n
    calc |⟪x (φ m), z⟫ - ⟪x (φ n), z⟫|
        ≤ |⟪x (φ m), z⟫ - ⟪x (φ m), w⟫| + |⟪x (φ m), w⟫ - ⟪x (φ n), w⟫| +
          |⟪x (φ n), w⟫ - ⟪x (φ n), z⟫| :=
            (abs_sub_le _ (⟪x (φ n), w⟫) _).trans (add_le_add_left (abs_sub_le _ _ _) _)
      _ < ε := by rw [abs_sub_comm (⟪x (φ n), w⟫)]; linarith
  set K := (Submodule.span ℝ (Set.range x)).topologicalClosure
  have hKS : K ≤ S := Submodule.topologicalClosure_minimal _
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => hdiag j)) hSc
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hall : ∀ z, z ∈ S := fun z => by
    have h1 : K.starProjection z ∈ S := hKS (K.starProjection_apply_mem z)
    have h2 : z - K.starProjection z ∈ S := ⟨0, by
      have hx : ∀ k, x k ∈ K := fun k =>
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
      have hz := K.sub_starProjection_mem_orthogonal z
      have h0 : ∀ k, ⟪x (φ k), z - K.starProjection z⟫ = 0 := fun k =>
        (Submodule.mem_orthogonal K _).1 hz (x (φ k)) (hx _)
      simp_rw [h0]
      exact tendsto_const_nhds⟩
    simpa using S.add_mem h1 h2
  -- the limit functional and its Riesz representative
  choose ℓ hℓ using hall
  let Λ : H →ₗ[ℝ] ℝ :=
    { toFun := ℓ
      map_add' := fun a b => tendsto_nhds_unique (hℓ (a + b))
        (by simpa [inner_add_right] using (hℓ a).add (hℓ b))
      map_smul' := fun c a => tendsto_nhds_unique (hℓ (c • a))
        (by simpa [real_inner_smul_right] using (hℓ a).const_mul c) }
  have hΛ : ∀ z, ‖Λ z‖ ≤ B * ‖z‖ := fun z =>
    le_of_tendsto' ((continuous_norm.tendsto _).comp (hℓ z)) fun k =>
      (norm_inner_le_norm _ _).trans (by gcongr; exact hB _)
  refine ⟨φ, hφ, (InnerProductSpace.toDual ℝ H).symm (Λ.mkContinuous B hΛ), fun z => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact hℓ z

omit [CompleteSpace H] in
/-- The weak limit has norm at most any eventual bound of the sequence. -/
lemma norm_le_of_tendsto_inner {x : ℕ → H} {y : H} {C : ℝ}
    (hxy : ∀ z, Tendsto (fun k => ⟪x k, z⟫) atTop (𝓝 ⟪y, z⟫))
    (hC : ∀ᶠ k in atTop, ‖x k‖ ≤ C) : ‖y‖ ≤ C := by
  have h := hxy y
  rw [real_inner_self_eq_norm_sq] at h
  have hle : ‖y‖ ^ 2 ≤ C * ‖y‖ := le_of_tendsto h (hC.mono fun k hk =>
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _)))
  rcases (norm_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0]; exact (norm_nonneg _).trans (hC.exists.choose_spec)
  · nlinarith

end Weak

/-! ## F. Closedness of the weak gradient and lower semicontinuity of the kinetic energy -/

/-- The squared `L²` norm of a vector-valued function is the integral of its squared
pointwise norm. -/
lemma Lp.norm_sq_eq_integral_vec (f : Lp E 2 (volume : Measure E)) :
    ‖f‖ ^ 2 = ∫ x, ‖(f : E → E) x‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℝ, MeasureTheory.L2.inner_def]
  simp

lemma norm_toLp_sq {f : E → E} (hf : MemLp f 2) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [Lp.norm_sq_eq_integral_vec]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx => by simp only [hx])

lemma inner_toLp_real {f a : E → ℝ} (hf : MemLp f 2) (ha : MemLp a 2) :
    ⟪hf.toLp f, ha.toLp a⟫ = ∫ x, f x * a x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ((hf.coeFn_toLp.and ha.coeFn_toLp).mono fun x hx => ?_)
  dsimp only; rw [hx.1, hx.2]; simp [mul_comm]

lemma inner_toLp_vec {f a : E → E} (hf : MemLp f 2) (ha : MemLp a 2) :
    ⟪hf.toLp f, ha.toLp a⟫ = ∫ x, ⟪f x, a x⟫ := by
  rw [MeasureTheory.L2.inner_def]
  exact integral_congr_ae ((hf.coeFn_toLp.and ha.coeFn_toLp).mono fun x hx => by
    dsimp only; rw [hx.1, hx.2])

/-- **Closedness of `H¹` under `L²` convergence.** If `u k → w` in `L²` while the weak
gradients stay bounded in `L²`, then `w` has a weak gradient, and its kinetic energy is at
most any eventual bound of the kinetic energies of `u k`. -/
theorem HasWeakGrad.of_tendsto {u : ℕ → E → ℝ} {g : ℕ → E → E}
    (h : ∀ k, HasWeakGrad (u k) (g k)) {w : Lp ℝ 2 (volume : Measure E)}
    (hw : Tendsto (fun k => (h k).memLp.toLp (u k)) atTop (𝓝 w)) {B C : ℝ}
    (hB : ∀ k, ∫ x, ‖g k x‖ ^ 2 ≤ B) (hC : ∀ᶠ k in atTop, ∫ x, ‖g k x‖ ^ 2 ≤ C) :
    ∃ G : E → E, HasWeakGrad (w : E → ℝ) G ∧ ∫ x, ‖G x‖ ^ 2 ≤ C := by
  set Gk : ℕ → Lp E 2 (volume : Measure E) := fun k => (h k).memLp_grad.toLp (g k)
  have hGk : ∀ k, ‖Gk k‖ ^ 2 = ∫ x, ‖g k x‖ ^ 2 := fun k => norm_toLp_sq _
  have hnorm : ∀ {D : ℝ} k, ∫ x, ‖g k x‖ ^ 2 ≤ D → ‖Gk k‖ ≤ Real.sqrt D := fun k hk =>
    Real.le_sqrt_of_sq_le ((hGk k).le.trans hk)
  obtain ⟨φ, hφ, y, hy⟩ := exists_subseq_tendsto_inner (x := Gk) (fun k => hnorm k (hB k))
  have hwφ := hw.comp hφ.tendsto_atTop
  refine ⟨y, ⟨Lp.memLp w, Lp.memLp y, fun ψ hψ hψc v => ?_⟩, ?_⟩
  · have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
    have hdψ : Continuous fun x => fderiv ℝ ψ x v :=
      (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdψc : HasCompactSupport fun x => fderiv ℝ ψ x v :=
      (hψc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] ℝ => L v) (by simp)
    have ha : MemLp (fun x => fderiv ℝ ψ x v) 2 := hdψ.memLp_of_hasCompactSupport hdψc
    have hb : MemLp (fun x => ψ x • v) 2 :=
      (hψ.continuous.smul continuous_const).memLp_of_hasCompactSupport
        (hψc.smul_right (f' := fun _ => v))
    -- both sides of the weak derivative identity are inner products in `L²`
    have hl : Tendsto (fun k => ∫ x, u (φ k) x * fderiv ℝ ψ x v) atTop
        (𝓝 ⟪w, ha.toLp _⟫) := by
      have := (hwφ.inner (𝕜 := ℝ) (tendsto_const_nhds (x := ha.toLp _)))
      refine this.congr fun k => ?_
      exact inner_toLp_real (h (φ k)).memLp ha
    have hr : Tendsto (fun k => -∫ x, ⟪g (φ k) x, v⟫ * ψ x) atTop
        (𝓝 (-⟪y, hb.toLp _⟫)) := by
      refine (hy (hb.toLp _)).neg.congr fun k => ?_
      simp only [Gk, inner_toLp_vec, inner_smul_right, mul_comm]
    have heq := tendsto_nhds_unique hl
      (hr.congr fun k => ((h (φ k)).integral_eq ψ hψ hψc v).symm)
    have e1 : ⟪w, ha.toLp _⟫ = ∫ x, (w : E → ℝ) x * fderiv ℝ ψ x v := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae (ha.coeFn_toLp.mono fun x hx => ?_)
      dsimp only; rw [hx]; simp [mul_comm]
    have e2 : ⟪y, hb.toLp _⟫ = ∫ x, ⟪(y : E → E) x, v⟫ * ψ x := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae (hb.coeFn_toLp.mono fun x hx => ?_)
      dsimp only; rw [hx]; simp [inner_smul_right, mul_comm]
    rw [← e1, heq, e2]
  · have hC0 : 0 ≤ C := by
      obtain ⟨k, hk⟩ := hC.exists
      exact (integral_nonneg fun _ => sq_nonneg _).trans hk
    have hyC : ‖y‖ ≤ Real.sqrt C := norm_le_of_tendsto_inner hy
      ((hφ.tendsto_atTop.eventually hC).mono fun k hk => hnorm _ hk)
    rw [← Lp.norm_sq_eq_integral_vec]
    calc ‖y‖ ^ 2 ≤ Real.sqrt C ^ 2 := by gcongr
      _ = C := Real.sq_sqrt hC0

end ConcentrationCompactness
