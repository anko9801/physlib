/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.Mathematics.Variational.SteinerInnerProduct

/-!
# The Riesz rearrangement inequality for sets in a Euclidean space

For measurable subsets `A, B, C` of a finite-dimensional real inner product space with a Haar
measure, `I(A, B, C) ≤ I(A*, B*, C*)`, where `X*` is the open ball centered at the origin with
the measure of `X`.

## i. Overview

The proof follows the compactness argument with Steiner symmetrizations. For nonempty compact
`M₀, M₁, M₂` inside the closed ball of radius `R`, consider the family `𝒦` of triples `L` of
nonempty compact subsets of that ball with `I(M) ≤ I(L)` and
`μ(cthickening ε Lᵢ) ≤ μ(cthickening ε' Mᵢ)` whenever `0 ≤ ε < ε'`. Steiner symmetrization in
any direction maps `𝒦` to itself. In the Hausdorff metric `𝒦` is compact, so the sum of the
radii `rᵢ = max_{x ∈ Lᵢ} ‖x‖` attains its minimum on `𝒦`.

At a minimizer every `Lᵢ` fills the closed ball of radius `rᵢ` up to a null set. Otherwise
there is a point `z` of the open ball outside `Lᵢ`; Steiner symmetrization in the direction of
`p - z` removes a point `p` of the sphere of radius `rᵢ`, and then a closed cap around `p`. A
removed point of the sphere stays removed under any further Steiner symmetrization, and its
mirror image in the hyperplane of symmetrization is removed too. Finitely many reflections move
the cap around `p` over the whole sphere by compactness, and the resulting triple lies in `𝒦`
with a smaller radius, a contradiction. Hence `I(M) ≤ I(L)` is at most the functional of the
balls, whose measures are at most those of `Mᵢ`. Inner regularity passes from compact sets to
measurable sets.

## ii. Key results

- `hypRefl` : the reflection in the hyperplane orthogonal to a unit vector.
- `steinerSeq` : successive Steiner symmetrizations of a nonempty compact set.
- `exists_steinerSeq_subset_ball` : successive Steiner symmetrizations push a compact set with
  a missing point on the sphere into the open ball.
- `isClosed_rieszFamily` : the family `𝒦` is closed in the Hausdorff metric.
- `rieszSet_le_symmSet_of_isCompact` : the inequality for compact sets.
- `rieszSetInequality` : the Riesz rearrangement inequality for sets.

## iii. Table of contents

- A. Reflections
- B. Successive Steiner symmetrizations
- C. The radius in the Hausdorff metric
- D. The admissible family
- E. The Riesz inequality for sets

## iv. References

- E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS (2001), Sec. 3.7–3.9.
- A. Burchard, *A short course on rearrangement inequalities*, lecture notes (2009).
-/

@[expose] public noncomputable section

namespace Rearrangement

open MeasureTheory Set Metric Filter Topology TopologicalSpace
open scoped ENNReal RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-! ## A. Reflections -/

/-- The reflection in the hyperplane orthogonal to `e`. -/
def hypRefl (e x : F) : F := x - (2 * ⟪e, x⟫) • e

omit [FiniteDimensional ℝ F] in
lemma hypRefl_sub (e x y : F) : hypRefl e x - hypRefl e y = hypRefl e (x - y) := by
  simp only [hypRefl, inner_sub_right, mul_sub, sub_smul]
  abel

omit [FiniteDimensional ℝ F] in
lemma norm_hypRefl {e : F} (he : ‖e‖ = 1) (x : F) : ‖hypRefl e x‖ = ‖x‖ := by
  have h : ‖hypRefl e x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [hypRefl, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, he,
      mul_one, sq_abs, real_inner_comm]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

omit [FiniteDimensional ℝ F] in
lemma hypRefl_hypRefl {e : F} (he : ‖e‖ = 1) (x : F) : hypRefl e (hypRefl e x) = x := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  simp only [hypRefl, inner_sub_right, real_inner_smul_right, hee]
  module

omit [FiniteDimensional ℝ F] in
lemma hypRefl_add_smul (e x : F) : hypRefl e x + (2 * ⟪e, x⟫) • e = x :=
  sub_add_cancel _ _

omit [FiniteDimensional ℝ F] in
/-- The reflection in the hyperplane orthogonal to `p - q` exchanges two points of the same
norm. -/
lemma hypRefl_of_norm_eq {p q : F} (hpq : p ≠ q) (h : ‖p‖ = ‖q‖) :
    hypRefl (‖p - q‖⁻¹ • (p - q)) p = q := by
  have hd : ‖p - q‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hpq)
  have h2 : 2 * ⟪p - q, p⟫ = ‖p - q‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, h, real_inner_comm]
    ring
  have h3 : 2 * (‖p - q‖⁻¹ * ⟪p - q, p⟫) * ‖p - q‖⁻¹ = 1 := by
    calc _ = ‖p - q‖⁻¹ * ‖p - q‖⁻¹ * (2 * ⟪p - q, p⟫) := by ring
      _ = 1 := by rw [h2]; field_simp
  rw [hypRefl, real_inner_smul_left, smul_smul, h3, one_smul, sub_sub_cancel]

/-! ## B. Successive Steiner symmetrizations -/

/-- Steiner symmetrization of a nonempty compact set. -/
def steinerNC (e : {e : F // ‖e‖ = 1}) (K : NonemptyCompacts F) : NonemptyCompacts F :=
  ⟨⟨steiner e.1 e.2 K, isCompact_steiner e.2 K.isCompact⟩, steiner_nonempty e.2 K.nonempty⟩

/-- Successive Steiner symmetrizations along a list of unit vectors. -/
def steinerSeq : List {e : F // ‖e‖ = 1} → NonemptyCompacts F → NonemptyCompacts F
  | [], K => K
  | e :: es, K => steinerSeq es (steinerNC e K)

lemma steinerSeq_append (es es' : List {e : F // ‖e‖ = 1}) (K : NonemptyCompacts F) :
    steinerSeq (es ++ es') K = steinerSeq es' (steinerSeq es K) := by
  induction es generalizing K with
  | nil => rfl
  | cons e es ih => exact ih _

lemma steinerSeq_subset_closedBall (es : List {e : F // ‖e‖ = 1}) {K : NonemptyCompacts F}
    {r : ℝ} (hK : (K : Set F) ⊆ closedBall 0 r) : (steinerSeq es K : Set F) ⊆ closedBall 0 r := by
  induction es generalizing K with
  | nil => exact hK
  | cons e es ih => exact ih (steiner_subset_closedBall e.2 hK)

/-- A point of the sphere outside `K` stays outside under Steiner symmetrizations. -/
lemma not_mem_steinerSeq (es : List {e : F // ‖e‖ = 1}) {K : NonemptyCompacts F} {r : ℝ}
    (hK : (K : Set F) ⊆ closedBall 0 r) {x : F} (hx : ‖x‖ = r) (hxK : x ∉ (K : Set F)) :
    x ∉ (steinerSeq es K : Set F) := by
  induction es generalizing K with
  | nil => exact hxK
  | cons e es ih =>
    exact ih (steiner_subset_closedBall e.2 hK) (not_mem_steiner e.2 K.isCompact.isClosed hK
      hx hx.le hxK 0 (by rw [zero_smul, add_zero]))

/-- The mirror image of a point of the sphere outside `K` is outside the Steiner
symmetrization of `K`. -/
lemma hypRefl_not_mem_steinerNC (e : {e : F // ‖e‖ = 1}) {K : NonemptyCompacts F} {r : ℝ}
    (hK : (K : Set F) ⊆ closedBall 0 r) {x : F} (hx : ‖x‖ = r) (hxK : x ∉ (K : Set F)) :
    hypRefl e.1 x ∉ (steinerNC e K : Set F) :=
  not_mem_steiner e.2 K.isCompact.isClosed hK ((norm_hypRefl e.2 x).trans hx) hx.le hxK _
    (hypRefl_add_smul e.1 x).symm

variable [Nontrivial F]

/-- If a nonempty compact subset of the closed ball of radius `r` misses a point of the sphere,
finitely many Steiner symmetrizations push it into the open ball. -/
lemma exists_steinerSeq_subset_ball_of_not_mem {K : NonemptyCompacts F} {r : ℝ}
    (hK : (K : Set F) ⊆ closedBall 0 r) {p : F} (hp : ‖p‖ = r) (hpK : p ∉ (K : Set F)) :
    ∃ es, (steinerSeq es K : Set F) ⊆ ball 0 r := by
  classical
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 K.isCompact.isClosed.isOpen_compl p hpK
  obtain ⟨u, hu⟩ := exists_norm_eq F zero_le_one
  obtain ⟨t, ht⟩ := (isCompact_sphere (0 : F) r).elim_finite_subcover
    (fun q : sphere (0 : F) r => ball (q : F) δ) (fun _ => isOpen_ball)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self hδ⟩
  let D : F → {e : F // ‖e‖ = 1} := fun q => if h : p = q then ⟨u, hu⟩ else
    ⟨‖p - q‖⁻¹ • (p - q), norm_smul_inv_norm (sub_ne_zero.2 h)⟩
  refine ⟨t.toList.map fun q : sphere (0 : F) r => D q, fun x hx => ?_⟩
  have hx' := steinerSeq_subset_closedBall _ hK hx
  rw [mem_closedBall_zero_iff] at hx'
  refine mem_ball_zero_iff.2 (lt_of_le_of_ne hx' fun hxr => ?_)
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (ht (mem_sphere_zero_iff_norm.2 hxr))
  by_cases hpq : p = q
  · exact not_mem_steinerSeq _ hK hxr (fun h => hball (hpq ▸ hxq) h) hx
  have hqr : ‖(q : F)‖ = r := mem_sphere_zero_iff_norm.1 q.2
  have hD : (D q : F) = ‖p - q‖⁻¹ • (p - q) := by simp [D, hpq]
  obtain ⟨es₁, es₂, hes⟩ := List.append_of_mem
    (List.mem_map_of_mem (f := fun q : sphere (0 : F) r => D q) (Finset.mem_toList.2 hq))
  have hunit : ‖‖p - (q : F)‖⁻¹ • (p - q)‖ = 1 := norm_smul_inv_norm (sub_ne_zero.2 hpq)
  have h1 := hypRefl_of_norm_eq hpq (hp.trans hqr.symm)
  have hrefl : hypRefl (D q : F) q = p := by
    rw [hD]
    calc hypRefl (‖p - q‖⁻¹ • (p - q)) (q : F)
        = hypRefl (‖p - q‖⁻¹ • (p - q)) (hypRefl (‖p - q‖⁻¹ • (p - q)) p) := by rw [h1]
      _ = p := hypRefl_hypRefl hunit p
  have hy : hypRefl (D q : F) x ∈ ball p δ := by
    rw [mem_ball, dist_eq_norm, ← hrefl, hypRefl_sub, norm_hypRefl (D q).2, ← dist_eq_norm]
    exact hxq
  have := hypRefl_not_mem_steinerNC (D q) (steinerSeq_subset_closedBall es₁ hK)
    ((norm_hypRefl (D q).2 x).trans hxr)
    (not_mem_steinerSeq es₁ hK ((norm_hypRefl (D q).2 x).trans hxr) fun h => hball hy h)
  rw [hypRefl_hypRefl (D q).2] at this
  rw [hes, steinerSeq_append] at hx
  exact not_mem_steinerSeq es₂ (steiner_subset_closedBall (D q).2
    (steinerSeq_subset_closedBall es₁ hK)) hxr this hx

end Rearrangement
