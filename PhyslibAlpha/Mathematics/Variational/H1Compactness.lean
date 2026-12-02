/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.Mathematics.Variational.Rellich

/-!
# Compactness of tight sequences in `H¹`

-/

@[expose] public noncomputable section

namespace ConcentrationCompactness

open MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient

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
lemma norm_gradient_eq_norm_fderiv (f : E → ℝ) (x : E) : ‖∇ f x‖ = ‖fderiv ℝ f x‖ := by
  rw [← toDual_gradient (f := f) (x := x), LinearIsometryEquiv.norm_map]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The gradient of the cutoff at scale `R` is bounded by `L / R`. -/
lemma exists_norm_gradient_cutoff_le : ∃ L, 0 ≤ L ∧ ∀ R, 0 < R → ∀ x : E,
    ‖∇ (cutoff R) x‖ ≤ L / R := by
  have hc : Continuous (fderiv ℝ (unitBump E)) :=
    (unitBump E).contDiff.continuous_fderiv (n := 1) one_ne_zero
  obtain ⟨L, hL⟩ := hc.bounded_above_of_compact_support ((unitBump E).hasCompactSupport.fderiv (𝕜 := ℝ))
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

end ConcentrationCompactness
