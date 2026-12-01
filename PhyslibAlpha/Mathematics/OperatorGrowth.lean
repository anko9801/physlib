/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Topology.Baire.Lemmas

/-!
# Growth of iterated bounded operators

## i. Overview

The Gelfand radius controls the growth of individual orbits even when a spectral boundary
point has no eigenvector. Operator norms can be compared after a bounded change of coordinates.

## ii. Key results

- `residual_limsup_root_norm_pow_apply` identifies the upper growth factor on a residual set.

## iii. Table of contents

- A. Comparison of norms
- B. Growth of orbits
- C. Growth on a residual set

## iv. References

None.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-! ## A. Comparison of norms -/

/-- A bounded change of coordinates distorts the operator norm by at most its condition number. -/
lemma norm_le_of_intertwining_equiv (e : E ≃L[𝕜] F) (A : E →L[𝕜] E) (B : F →L[𝕜] F)
    (h : ∀ x, B (e x) = e (A x)) :
    ‖B‖ ≤ (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖) * ‖A‖ := by
  have he : B = (e.toContinuousLinearMap.comp A).comp e.symm.toContinuousLinearMap := by
    ext x
    simpa using h (e.symm x)
  calc
    ‖B‖ ≤ ‖e.toContinuousLinearMap.comp A‖ * ‖e.symm.toContinuousLinearMap‖ := by
      rw [he]; exact opNorm_comp_le _ _
    _ ≤ (‖e.toContinuousLinearMap‖ * ‖A‖) * ‖e.symm.toContinuousLinearMap‖ := by
      gcongr; exact opNorm_comp_le _ _
    _ = _ := by ring

/-- Repeating an operator on two copies with the product norm preserves its norm. -/
lemma norm_prodMap_self (A : E →L[𝕜] F) : ‖A.prodMap A‖ = ‖A‖ := by
  apply le_antisymm
  · apply opNorm_le_bound _ (norm_nonneg _)
    intro v
    change ‖(A v.1, A v.2)‖ ≤ _
    rw [Prod.norm_mk]
    exact max_le ((A.le_opNorm _).trans (by gcongr; exact norm_fst_le v))
      ((A.le_opNorm _).trans (by gcongr; exact norm_snd_le v))
  · apply opNorm_le_bound _ (norm_nonneg _)
    intro x
    simpa using (A.prodMap A).le_opNorm (x, 0)

/-- Extending scalars preserves the Gelfand radius when two copies of the original
evolution give real or base-field coordinates for the extension. -/
lemma gelfandRadius_eq_of_diagonal {L : Type*} [NontriviallyNormedField L] [NormedAlgebra 𝕜 L]
    [NormedSpace L F] [IsScalarTower 𝕜 L F] (e : (E × E) ≃L[𝕜] F)
    (D : E →L[𝕜] E) (S : F →L[L] F) (hs : ∀ v : E × E, S (e v) = e (D v.1, D v.2)) :
    gelfandRadius S = gelfandRadius D := by
  let A (n : ℕ) := (D ^ n).prodMap (D ^ n)
  let B (n : ℕ) := (S ^ n).restrictScalars 𝕜
  have h n (v : E × E) : B n (e v) = e (A n v) := by
    change (S ^ n) (e v) = e ((D ^ n) v.1, (D ^ n) v.2)
    induction n with
    | zero => rfl
    | succ n ih => simp only [pow_succ', mul_apply_eq_comp, ih, hs]
  have hA n : ‖A n‖ = ‖D ^ n‖ := norm_prodMap_self _
  have hB n : ‖B n‖ = ‖S ^ n‖ := norm_restrictScalars _
  apply le_antisymm
  · apply gelfandRadius_le_of_norm_pow_le
      (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖)
    intro n
    rw [← hA, ← hB]
    exact norm_le_of_intertwining_equiv e _ _ (h n)
  · apply gelfandRadius_le_of_norm_pow_le
      (‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖)
    intro n
    rw [← hA, ← hB]
    apply norm_le_of_intertwining_equiv e.symm
    intro v
    apply e.injective
    simpa using (h n (e.symm v)).symm

/-! ## B. Growth of orbits -/

/-- Below the Gelfand radius one fixed initial vector exceeds every constant multiple
of the proposed geometric bound. -/
lemma exists_orbit_exceeds_geometric {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (A : V →L[ℝ] V) {q : ℝ} (hq : 0 < q) (h : q < gelfandRadius A) :
    ∃ x : V, ∀ C : ℝ, ∃ n : ℕ, C * q ^ n < ‖(A ^ n) x‖ := by
  by_contra! hB
  let T (n : ℕ) := (q ^ n)⁻¹ • (A ^ n)
  have hb (x : V) : ∃ C, ∀ n, ‖T n x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hB x
    refine ⟨C, fun n => ?_⟩
    simpa [T, norm_smul, abs_of_pos hq, ← div_eq_inv_mul] using
      (div_le_iff₀ (pow_pos hq n)).mpr (hC n)
  obtain ⟨C, hC⟩ := banach_steinhaus hb
  apply h.not_ge (gelfandRadius_le_of_bound hq.le (C := C) fun n => ?_)
  apply (div_le_iff₀ (pow_pos hq n)).mp
  simpa [T, norm_smul, Real.norm_eq_abs, abs_of_pos hq, div_eq_inv_mul] using hC n

/-- A strict spectral growth threshold is characterized by a single orbit beating a
strictly larger geometric rate. -/
lemma lt_gelfandRadius_iff_orbit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (A : V →L[ℝ] V) {r : ℝ} (hr : 0 ≤ r) :
    r < gelfandRadius A ↔ ∃ q > r, ∃ x : V, ∀ C : ℝ, ∃ n : ℕ, C * q ^ n < ‖(A ^ n) x‖ := by
  constructor
  · intro h
    obtain ⟨q, hrq, hq⟩ := exists_between h
    exact ⟨q, hrq, A.exists_orbit_exceeds_geometric (hr.trans_lt hrq) hq⟩
  · rintro ⟨q, hq, x, hx⟩
    by_contra! h
    obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A (h.trans_lt hq)
    obtain ⟨n, hn⟩ := hx (C * ‖x‖)
    apply hn.not_ge
    calc
      ‖(A ^ n) x‖ ≤ ‖A ^ n‖ * ‖x‖ := (A ^ n).le_opNorm _
      _ ≤ (C * q ^ n) * ‖x‖ := by gcongr; exact hC n
      _ = _ := by ring

/-! ## C. Growth on a residual set -/

open Filter Set
open scoped Topology

/-- If a family of operators has an unbounded orbit, unboundedness holds on a residual
set of initial vectors. The parameter set of the family can be uncountable. -/
lemma residual_unbounded_orbit {ι V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : ι → V →L[ℝ] W)
    (v : V) (hv : ∀ C : ℝ, ∃ i, C < ‖T i v‖) :
    ∀ᶠ x in residual V, ∀ C : ℝ, ∃ i, C < ‖T i x‖ := by
  suffices h : ∀ᶠ x in residual V, ∀ m : ℕ, ∃ i, (m : ℝ) < ‖T i x‖ by
    filter_upwards [h] with x hx C
    obtain ⟨m, hm⟩ := exists_nat_gt C
    obtain ⟨i, hi⟩ := hx m
    exact ⟨i, hm.trans hi⟩
  apply eventually_countable_forall.mpr
  intro m
  apply residual_of_dense_open
  · change IsOpen {x : V | ∃ i, (m : ℝ) < ‖T i x‖}
    rw [Set.ofPred_exists]
    exact isOpen_iUnion fun i => isOpen_lt continuous_const (T i).continuous.norm
  · apply Metric.dense_iff.mpr
    intro x ε hε
    by_cases hx : ∃ i, (m : ℝ) < ‖T i x‖
    · exact ⟨x, Metric.mem_ball_self hε, hx⟩
    push Not at hx
    let c := ε / (‖v‖ + 1)
    have hc : 0 < c := div_pos hε (by positivity)
    have hcε : c * (‖v‖ + 1) = ε := div_mul_cancel₀ _ (by positivity)
    have hd : x + c • v ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hc]
      nlinarith
    refine ⟨x + c • v, hd, ?_⟩
    obtain ⟨i, hi⟩ := hv (2 * m / c)
    refine ⟨i, ?_⟩
    have h₁ : ‖c • T i v‖ ≤ ‖T i (x + c • v)‖ + ‖T i x‖ := by
      simpa using norm_sub_le (T i (x + c • v)) (T i x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc] at h₁
    have h₂ := (div_lt_iff₀ hc).mp hi
    linarith [hx i, mul_comm c ‖T i v‖]

/-- A residual set of initial vectors simultaneously exceeds every positive geometric rate
strictly below the Gelfand radius. -/
lemma residual_orbit_growth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (A : V →L[ℝ] V) :
    ∀ᶠ x in residual V, ∀ q : ℝ, 0 < q → q < gelfandRadius A →
      ∀ C : ℝ, ∃ n : ℕ, C * q ^ n < ‖(A ^ n) x‖ := by
  let Q := {s : ℚ // 0 < (s : ℝ) ∧ (s : ℝ) < gelfandRadius A}
  have hs (s : Q) : ∀ᶠ x in residual V, ∀ C : ℝ, ∃ n : ℕ, C * (s.val : ℝ) ^ n < ‖(A ^ n) x‖ := by
    let q : ℝ := s.val
    have hq : 0 < q := s.property.1
    let T (n : ℕ) := (q ^ n)⁻¹ • (A ^ n)
    have he (C : ℝ) (x : V) (n : ℕ) : C < ‖T n x‖ ↔ C * q ^ n < ‖(A ^ n) x‖ := by
      simpa [T, norm_smul, abs_of_pos hq, div_eq_inv_mul] using
        (lt_div_iff₀ (a := C) (b := ‖(A ^ n) x‖) (pow_pos hq n))
    obtain ⟨v, hv⟩ := A.exists_orbit_exceeds_geometric hq s.property.2
    have hu := residual_unbounded_orbit T v (fun C => (exists_congr (he C v)).mpr (hv C))
    exact hu.mono fun x hx C => (exists_congr (he C x)).mp (hx C)
  filter_upwards [eventually_countable_forall.mpr hs] with x hx q hq hqR C
  obtain ⟨s, hqs, hsR⟩ := exists_rat_btwn hqR
  obtain ⟨n, hn⟩ := hx ⟨s, hq.trans hqs, hsR⟩ (max C 0)
  refine ⟨n, lt_of_le_of_lt ?_ hn⟩
  exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hq.le hqs.le n)
    (pow_nonneg hq.le n) (le_max_right _ _)

/-- On a residual set of initial vectors the upper exponential growth factor of a single
orbit is exactly the Gelfand radius, including when this radius is zero. -/
lemma residual_limsup_root_norm_pow_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (A : V →L[ℝ] V) :
    ∀ᶠ x in residual V, limsup (fun n : ℕ => ‖(A ^ n) x‖ ^ (n : ℝ)⁻¹) atTop = gelfandRadius A := by
  filter_upwards [A.residual_orbit_growth] with x hx
  let u (n : ℕ) := ‖(A ^ n) x‖ ^ (n : ℝ)⁻¹
  let M := max ‖x‖ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let b (n : ℕ) := ‖A ^ n‖ ^ (n : ℝ)⁻¹ * M ^ (n : ℝ)⁻¹
  have hb : Tendsto b atTop (𝓝 (gelfandRadius A)) := by
    simpa [b] using (tendsto_gelfandRadius A).mul
      (((Real.continuous_const_rpow hM.ne').tendsto' 0 1 (Real.rpow_zero M)).comp
        tendsto_inv_atTop_nhds_zero_nat)
  have hub (n : ℕ) : u n ≤ b n := by
    dsimp only [u, b]
    rw [← Real.mul_rpow (norm_nonneg _) hM.le]
    apply Real.rpow_le_rpow (norm_nonneg _) _ (by positivity)
    exact ((A ^ n).le_opNorm x).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
  have hu₀ (n : ℕ) : 0 ≤ u n := Real.rpow_nonneg (norm_nonneg _) _
  have hu : atTop.IsBoundedUnder (· ≤ ·) u := by
    apply isBoundedUnder_of_eventually_le (a := gelfandRadius A + 1)
    filter_upwards [hb.eventually_le_const (lt_add_one (gelfandRadius A))] with n hn
    exact (hub n).trans hn
  have hl : 0 ≤ limsup u atTop :=
    le_limsup_of_le hu fun k hk => let ⟨n, hn⟩ := hk.exists; (hu₀ n).trans hn
  apply le_antisymm
  · exact (limsup_le_limsup (Eventually.of_forall hub)
      (isCoboundedUnder_le_of_le atTop hu₀) hb.isBoundedUnder_le).trans_eq hb.limsup_eq
  · by_contra! h
    obtain ⟨q, hlq, hq⟩ := exists_between h
    have hq₀ := hl.trans_lt hlq
    have hev : ∀ᶠ n : ℕ in atTop, ‖(A ^ n) x‖ / q ^ n ≤ 1 := by
      filter_upwards [eventually_lt_of_limsup_lt hlq hu, eventually_ne_atTop 0] with n hn hn₀
      rw [div_le_one (pow_pos hq₀ n), ← Real.rpow_natCast]
      exact (Real.rpow_inv_le_iff_of_pos (norm_nonneg _) hq₀.le (by positivity)).mp hn.le
    obtain ⟨C, hC⟩ := (isBoundedUnder_of_eventually_le hev).bddAbove_range
    obtain ⟨n, hn⟩ := hx q hq₀ hq C
    exact hn.not_ge ((div_le_iff₀ (pow_pos hq₀ n)).mp (hC ⟨n, rfl⟩))

end ContinuousLinearMap
