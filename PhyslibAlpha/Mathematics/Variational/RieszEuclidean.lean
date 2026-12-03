/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.Mathematics.Variational.SteinerInnerProduct
public import Mathlib.Topology.MetricSpace.Closeds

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

section Measure

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- If a nonempty compact subset of the closed ball of radius `r` has smaller measure than the
ball, finitely many Steiner symmetrizations push it into the open ball. -/
lemma exists_steinerSeq_subset_ball {K : NonemptyCompacts F} {r : ℝ}
    (hK : (K : Set F) ⊆ closedBall 0 r) (hμ : μ K < μ (closedBall 0 r)) :
    ∃ es, (steinerSeq es K : Set F) ⊆ ball 0 r := by
  obtain ⟨z, hz, hzK⟩ : ∃ z ∈ ball (0 : F) r, z ∉ (K : Set F) := by
    by_contra! h
    rw [Measure.addHaar_closedBall_eq_addHaar_ball] at hμ
    exact not_le.2 hμ (measure_mono h)
  have hzr := mem_ball_zero_iff.1 hz
  obtain ⟨p, hp⟩ := exists_norm_eq F ((norm_nonneg z).trans hzr.le)
  have hpz : p - z ≠ 0 := sub_ne_zero.2 fun h => hzr.ne (h ▸ hp)
  let e : {e : F // ‖e‖ = 1} := ⟨‖p - z‖⁻¹ • (p - z), norm_smul_inv_norm hpz⟩
  have hp' : p ∉ (steinerNC e K : Set F) := by
    refine not_mem_steiner e.2 K.isCompact.isClosed hK hp hzr.le hzK (-‖p - z‖) ?_
    simp only [e, smul_smul, neg_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hpz), neg_smul,
      one_smul]
    abel
  obtain ⟨es, hes⟩ :=
    exists_steinerSeq_subset_ball_of_not_mem (steiner_subset_closedBall e.2 hK) hp hp'
  exact ⟨e :: es, hes⟩

end Measure

/-! ## C. The radius in the Hausdorff metric -/

/-- The origin as a nonempty compact set. -/
def zeroNC : NonemptyCompacts F := ⟨⟨{0}, isCompact_singleton⟩, singleton_nonempty 0⟩

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] in
lemma hausdorffEDist_ne_top_nonemptyCompacts (K K' : NonemptyCompacts F) :
    hausdorffEDist (K : Set F) K' ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded K.nonempty K'.nonempty K.isCompact.isBounded
    K'.isCompact.isBounded

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] in
/-- A nonempty compact set lies in the closed ball whose radius is its distance to `{0}`. -/
lemma subset_closedBall_dist_zeroNC (K : NonemptyCompacts F) :
    (K : Set F) ⊆ closedBall 0 (dist K zeroNC) := fun x hx => by
  rw [mem_closedBall_zero_iff, TopologicalSpace.NonemptyCompacts.dist_eq, ← dist_zero_right,
    ← infDist_singleton]
  exact infDist_le_hausdorffDist_of_mem hx (hausdorffEDist_ne_top_nonemptyCompacts K zeroNC)

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] in
lemma dist_zeroNC_le {K : NonemptyCompacts F} {s : ℝ} (hs : 0 ≤ s)
    (h : (K : Set F) ⊆ closedBall 0 s) : dist K zeroNC ≤ s := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  refine hausdorffDist_le_of_mem_dist hs (fun x hx => ⟨0, rfl, ?_⟩) fun x hx => ?_
  · rw [dist_zero_right]
    exact mem_closedBall_zero_iff.1 (h hx)
  · obtain ⟨y, hy⟩ := K.nonempty
    refine ⟨y, hy, ?_⟩
    rw [mem_singleton_iff.1 hx, dist_comm, dist_zero_right]
    exact mem_closedBall_zero_iff.1 (h hy)

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] in
lemma dist_zeroNC_lt {K : NonemptyCompacts F} {s : ℝ} (h : (K : Set F) ⊆ ball 0 s) :
    dist K zeroNC < s := by
  obtain ⟨x, hx, hmax⟩ := K.isCompact.exists_isMaxOn K.nonempty continuous_norm.continuousOn
  exact (dist_zeroNC_le (norm_nonneg x) fun y hy => mem_closedBall_zero_iff.2 (hmax hy)).trans_lt
    (mem_ball_zero_iff.1 (h hx))

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] in
lemma subset_cthickening_of_dist_lt {K K' : NonemptyCompacts F} {δ : ℝ} (h : dist K K' < δ) :
    (K : Set F) ⊆ cthickening δ K' := fun x hx =>
  thickening_subset_cthickening _ _ <| (mem_thickening_iff_infDist_lt K'.nonempty).2 <|
    (infDist_le_hausdorffDist_of_mem hx (hausdorffEDist_ne_top_nonemptyCompacts K K')).trans_lt
      (by rwa [← TopologicalSpace.NonemptyCompacts.dist_eq])

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] in
lemma norm_le_of_mem_cthickening {K : NonemptyCompacts F} {R δ : ℝ}
    (hK : (K : Set F) ⊆ closedBall 0 R) (hδ : 0 ≤ δ) {x : F} (hx : x ∈ cthickening δ (K : Set F)) :
    ‖x‖ ≤ R + δ := by
  rw [K.isCompact.cthickening_eq_biUnion_closedBall hδ] at hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx
  have h1 := mem_closedBall_zero_iff.1 (hK hy)
  have h2 := norm_sub_norm_le x y
  rw [← dist_eq_norm] at h2
  linarith [mem_closedBall.1 hxy]

/-! ## D. The admissible family -/

section Family

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- The triples of nonempty compact subsets of the closed ball of radius `R` whose Riesz
functional is at least that of `M` and whose closed thickenings are not larger than slightly
larger thickenings of `M`. -/
def rieszFamily (R : ℝ) (M : Fin 3 → NonemptyCompacts F) : Set (Fin 3 → NonemptyCompacts F) :=
  {L | (∀ i, (L i : Set F) ⊆ closedBall 0 R) ∧
    rieszSet μ (M 0) (M 1) (M 2) ≤ rieszSet μ (L 0) (L 1) (L 2) ∧
    ∀ i (ε ε' : ℝ), 0 ≤ ε → ε < ε' →
      μ (cthickening ε (L i : Set F)) ≤ μ (cthickening ε' (M i : Set F))}

omit [Nontrivial F] in
/-- Steiner symmetrization maps the admissible family to itself. -/
lemma steinerNC_mem_rieszFamily (e : {e : F // ‖e‖ = 1}) {R : ℝ}
    {M L : Fin 3 → NonemptyCompacts F} (hL : L ∈ rieszFamily μ R M) :
    (fun i => steinerNC e (L i)) ∈ rieszFamily μ R M := by
  refine ⟨fun i => steiner_subset_closedBall e.2 (hL.1 i),
    hL.2.1.trans (rieszSet_le_steiner μ e.2 (L 0).isCompact (L 1).isCompact (L 2).isCompact),
    fun i ε ε' hε hεε' => ?_⟩
  calc μ (cthickening ε (steiner e.1 e.2 (L i)))
      ≤ μ (steiner e.1 e.2 (cthickening ε (L i))) :=
        measure_mono (cthickening_steiner_subset e.2 (L i).isCompact hε)
    _ = μ (cthickening ε (L i)) := measure_steiner μ e.2 (L i).isCompact.cthickening
    _ ≤ _ := hL.2.2 i ε ε' hε hεε'

omit [Nontrivial F] in
lemma steinerSeq_mem_rieszFamily (es : List {e : F // ‖e‖ = 1}) {R : ℝ}
    {M L : Fin 3 → NonemptyCompacts F} (hL : L ∈ rieszFamily μ R M) :
    (fun i => steinerSeq es (L i)) ∈ rieszFamily μ R M := by
  induction es generalizing L with
  | nil => exact hL
  | cons e es ih => exact ih (steinerNC_mem_rieszFamily μ e hL)

omit [Nontrivial F] in
/-- The part of the closed `δ`-thickening of a compact set outside the set has small measure
for small `δ`. -/
lemma tendsto_measure_cthickening_sdiff {K : Set F} (hK : IsCompact K) :
    Tendsto (fun δ => μ (cthickening δ K \ K)) (𝓝 0) (𝓝 0) := by
  have h := ENNReal.Tendsto.sub (tendsto_measure_cthickening_of_isCompact (μ := μ) hK)
    tendsto_const_nhds (Or.inr (hK.measure_lt_top (μ := μ)).ne)
  rw [tsub_self] at h
  exact h.congr fun δ => (measure_sdiff (self_subset_cthickening K)
    hK.measurableSet.nullMeasurableSet hK.measure_lt_top.ne).symm

omit [Nontrivial F] in
/-- The error term of the perturbation bound for closed thickenings tends to `0`. -/
lemma tendsto_rieszSet_error {A B C : Set F} (hA : IsCompact A) (hB : IsCompact B)
    (hC : IsCompact C) :
    Tendsto (fun δ => μ (cthickening δ A \ A) * μ C +
      μ (cthickening δ A) * (μ (cthickening δ B \ B) + μ (cthickening δ C \ C))) (𝓝 0) (𝓝 0) := by
  have hBC : Tendsto (fun δ => μ (cthickening δ B \ B) + μ (cthickening δ C \ C)) (𝓝 0)
      (𝓝 0) := by
    simpa using (tendsto_measure_cthickening_sdiff μ hB).add
      (tendsto_measure_cthickening_sdiff μ hC)
  have h := (ENNReal.Tendsto.mul_const (tendsto_measure_cthickening_sdiff μ hA)
    (Or.inr (hC.measure_lt_top (μ := μ)).ne)).add (ENNReal.Tendsto.mul
      (tendsto_measure_cthickening_of_isCompact hA) (Or.inr ENNReal.zero_ne_top) hBC
      (Or.inr (hA.measure_lt_top (μ := μ)).ne))
  simpa using h

omit [Nontrivial F] in
/-- The Riesz functional is upper semicontinuous along closed thickenings of compact sets. -/
lemma rieszSet_le_of_forall_cthickening {A B C : Set F} (hA : IsCompact A) (hB : IsCompact B)
    (hC : IsCompact C) {a : ℝ≥0∞}
    (h : ∀ δ, 0 < δ → a ≤ rieszSet μ (cthickening δ A) (cthickening δ B) (cthickening δ C)) :
    a ≤ rieszSet μ A B C := by
  have ht := (tendsto_const_nhds (x := rieszSet μ A B C)).add
    ((tendsto_rieszSet_error μ hA hB hC).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  rw [add_zero] at ht
  refine ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun δ hδ => (h δ hδ).trans ?_)
  rw [← add_assoc]
  exact rieszSet_le_add_of_subset (μ := μ) (C := C) (C' := cthickening δ C)
    (B' := cthickening δ B) (self_subset_cthickening A) hB.measurableSet
    (isClosed_cthickening.measurableSet)

omit [Nontrivial F] in
/-- The admissible family is closed in the Hausdorff metric. -/
lemma isClosed_rieszFamily (R : ℝ) (M : Fin 3 → NonemptyCompacts F) :
    IsClosed (rieszFamily μ R M) := by
  refine isClosed_of_closure_subset fun L hL => ?_
  have key : ∀ δ > 0, ∃ L' ∈ rieszFamily μ R M, ∀ i,
      (L i : Set F) ⊆ cthickening δ (L' i) ∧ (L' i : Set F) ⊆ cthickening δ (L i) := by
    intro δ hδ
    obtain ⟨L', hL', hd⟩ := Metric.mem_closure_iff.1 hL δ hδ
    refine ⟨L', hL', fun i => ⟨subset_cthickening_of_dist_lt ((dist_pi_lt_iff hδ).1 hd i),
      subset_cthickening_of_dist_lt ?_⟩⟩
    rw [dist_comm]
    exact (dist_pi_lt_iff hδ).1 hd i
  refine ⟨fun i x hx => ?_, ?_, fun i ε ε' hε hεε' => ?_⟩
  · refine mem_closedBall_zero_iff.2 (le_of_forall_pos_le_add fun δ hδ => ?_)
    obtain ⟨L', hL', hsub⟩ := key δ hδ
    exact norm_le_of_mem_cthickening (hL'.1 i) hδ.le ((hsub i).1 hx)
  · refine rieszSet_le_of_forall_cthickening μ (L 0).isCompact (L 1).isCompact (L 2).isCompact
      fun δ hδ => ?_
    obtain ⟨L', hL', hsub⟩ := key δ hδ
    exact hL'.2.1.trans (rieszSet_mono (hsub 0).2 (hsub 1).2 (hsub 2).2)
  · have hδ : 0 < (ε' - ε) / 2 := by linarith
    obtain ⟨L', hL', hsub⟩ := key ((ε' - ε) / 2) hδ
    have h1 : cthickening ε (L i : Set F) ⊆ cthickening (ε + (ε' - ε) / 2) (L' i : Set F) :=
      (cthickening_subset_of_subset ε (hsub i).1).trans
        (cthickening_cthickening_subset hε hδ.le (L' i : Set F))
    exact (measure_mono h1).trans (hL'.2.2 i _ _ (by linarith) (by linarith))

omit [Nontrivial F] in
/-- The members of the admissible family have at most the measure of `M`. -/
lemma measure_le_of_mem_rieszFamily {R : ℝ} {M L : Fin 3 → NonemptyCompacts F}
    (hL : L ∈ rieszFamily μ R M) (i : Fin 3) : μ (L i : Set F) ≤ μ (M i : Set F) :=
  ge_of_tendsto ((tendsto_measure_cthickening_of_isCompact (M i).isCompact).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))) (eventually_nhdsWithin_of_forall fun ε hε =>
      (measure_mono (self_subset_cthickening _)).trans (hL.2.2 i 0 ε le_rfl hε))

/-- At a minimizer of the total radius over the admissible family, every set fills its ball up to
a null set. -/
lemma measure_closedBall_le_of_isMinOn {R : ℝ} {M L : Fin 3 → NonemptyCompacts F}
    (hL : L ∈ rieszFamily μ R M)
    (hmin : IsMinOn (fun L : Fin 3 → NonemptyCompacts F => ∑ i, dist (L i) zeroNC)
      (rieszFamily μ R M) L) (i : Fin 3) :
    μ (closedBall 0 (dist (L i) zeroNC)) ≤ μ (L i : Set F) := by
  by_contra! hlt
  obtain ⟨es, hes⟩ := exists_steinerSeq_subset_ball μ (subset_closedBall_dist_zeroNC (L i)) hlt
  refine not_lt.2 (hmin (steinerSeq_mem_rieszFamily μ es hL))
    (Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, dist_zeroNC_lt hes⟩)
  exact dist_zeroNC_le dist_nonneg
    (steinerSeq_subset_closedBall es (subset_closedBall_dist_zeroNC (L j)))

end Family

/-! ## E. The Riesz inequality for sets -/

section Final

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- Balls centered at the origin have strictly increasing measure. -/
lemma measure_ball_lt_measure_ball {s r : ℝ} (hs : 0 ≤ s) (h : s < r) :
    μ (ball (0 : F) s) < μ (ball 0 r) := by
  rw [Measure.addHaar_ball μ 0 hs, Measure.addHaar_ball μ 0 (hs.trans h.le), mul_comm,
    mul_comm (ENNReal.ofReal _)]
  exact ENNReal.mul_lt_mul_right (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
    ((ENNReal.ofReal_lt_ofReal_iff (pow_pos (hs.trans_lt h) _)).2
      (pow_lt_pow_left₀ h hs Module.finrank_pos.ne'))

/-- A closed ball of at most the measure of `A` lies in the rearrangement of `A` up to a null
set. -/
lemma closedBall_ae_le_symmSet {A : Set F} {r : ℝ} (h : μ (closedBall 0 r) ≤ μ A) :
    closedBall (0 : F) r ≤ᵐ[μ] symmSet μ A := by
  refine ae_subset.2 (measure_mono_null (fun x hx => ?_) (Measure.addHaar_sphere μ 0 r))
  obtain ⟨hx1, hx2⟩ := hx
  rw [mem_sphere_zero_iff_norm]
  refine le_antisymm (mem_closedBall_zero_iff.1 hx1) (not_lt.1 fun hlt => hx2 ?_)
  exact (measure_ball_lt_measure_ball μ (norm_nonneg x) hlt).trans_le
    ((measure_mono ball_subset_closedBall).trans h)

/-- The Riesz rearrangement inequality for nonempty compact sets. -/
lemma rieszSet_le_symmSet_of_nonemptyCompacts (M : Fin 3 → NonemptyCompacts F) :
    rieszSet μ (M 0) (M 1) (M 2) ≤
      rieszSet μ (symmSet μ (M 0)) (symmSet μ (M 1)) (symmSet μ (M 2)) := by
  set R := ∑ i, dist (M i) zeroNC
  have hR : ∀ i, (M i : Set F) ⊆ closedBall 0 R := fun i =>
    (subset_closedBall_dist_zeroNC (M i)).trans (closedBall_subset_closedBall
      (Finset.single_le_sum (fun j _ => dist_nonneg) (Finset.mem_univ i)))
  have hM : M ∈ rieszFamily μ R M :=
    ⟨hR, le_rfl, fun i ε ε' _ h => measure_mono (cthickening_mono h.le _)⟩
  have hcpt : IsCompact (rieszFamily μ R M) :=
    (isCompact_univ_pi fun _ => NonemptyCompacts.isCompact_subsets_of_isCompact
      (isCompact_closedBall (0 : F) R)).of_isClosed_subset (isClosed_rieszFamily μ R M)
      fun L hL i _ => hL.1 i
  obtain ⟨L, hL, hmin⟩ := hcpt.exists_isMinOn ⟨M, hM⟩
    (f := fun L : Fin 3 → NonemptyCompacts F => ∑ i, dist (L i) zeroNC)
    (continuous_finsetSum _ fun i _ => (continuous_apply i).dist continuous_const).continuousOn
  have hb : ∀ i, closedBall (0 : F) (dist (L i) zeroNC) ≤ᵐ[μ] symmSet μ (M i) := fun i =>
    closedBall_ae_le_symmSet μ ((measure_closedBall_le_of_isMinOn μ hL hmin i).trans
      (measure_le_of_mem_rieszFamily μ hL i))
  calc rieszSet μ (M 0) (M 1) (M 2) ≤ rieszSet μ (L 0) (L 1) (L 2) := hL.2.1
    _ ≤ rieszSet μ (closedBall 0 (dist (L 0) zeroNC)) (closedBall 0 (dist (L 1) zeroNC))
        (closedBall 0 (dist (L 2) zeroNC)) :=
      rieszSet_mono (subset_closedBall_dist_zeroNC _) (subset_closedBall_dist_zeroNC _)
        (subset_closedBall_dist_zeroNC _)
    _ ≤ _ := rieszSet_mono_ae (hb 0) (hb 1) (hb 2)

/-- The Riesz rearrangement inequality for compact sets. -/
lemma rieszSet_le_symmSet_of_isCompact {A B C : Set F} (hA : IsCompact A) (hB : IsCompact B)
    (hC : IsCompact C) :
    rieszSet μ A B C ≤ rieszSet μ (symmSet μ A) (symmSet μ B) (symmSet μ C) := by
  rcases A.eq_empty_or_nonempty with rfl | hA'
  · exact (rieszSet_le_mul_right _ B C).trans (by simp)
  rcases B.eq_empty_or_nonempty with rfl | hB'
  · exact (rieszSet_le_mul_left A MeasurableSet.empty C).trans (by simp)
  rcases C.eq_empty_or_nonempty with rfl | hC'
  · exact (rieszSet_le_mul_right A B _).trans (by simp)
  exact rieszSet_le_symmSet_of_nonemptyCompacts μ
    ![⟨⟨A, hA⟩, hA'⟩, ⟨⟨B, hB⟩, hB'⟩, ⟨⟨C, hC⟩, hC'⟩]

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] in
/-- A compact subset `K` of a set `X` of finite measure with `μ X < μ K + δ` leaves out a set of
measure at most `δ`. -/
lemma measure_sdiff_le_of_lt_add {X K : Set F} {δ : ℝ≥0∞} (hKX : K ⊆ X) (hK : IsCompact K)
    (h : μ X < μ K + δ) : μ (X \ K) ≤ δ := by
  rw [measure_sdiff hKX hK.measurableSet.nullMeasurableSet hK.measure_lt_top.ne,
    tsub_le_iff_left]
  exact h.le

/-- **The Riesz rearrangement inequality for sets.** For measurable subsets `A, B, C` of a
finite-dimensional real inner product space with a Haar measure,
`∫_A μ {y ∈ C | x - y ∈ B} dx ≤ ∫_{A*} μ {y ∈ C* | x - y ∈ B*} dx`, where `X*` is the ball
centered at the origin with the measure of `X`. -/
theorem rieszSetInequality : RieszSetInequality μ := by
  intro A B C hA hB hC
  by_cases hinf : μ A = ⊤ ∨ μ B = ⊤ ∨ μ C = ⊤
  · exact rieszSet_le_symmSet_of_measure_eq_top hB hC hinf
  simp only [not_or] at hinf
  obtain ⟨hA', hB', hC'⟩ := hinf
  refine le_of_forall_le_add_mul (M := μ C + 2 * μ A)
    (ENNReal.add_ne_top.2 ⟨hC', ENNReal.mul_ne_top (by simp) hA'⟩) fun δ hδ _ => ?_
  obtain ⟨KA, hKA, hKAc, hKAμ⟩ := hA.exists_isCompact_lt_add hA' hδ.ne'
  obtain ⟨KB, hKB, hKBc, hKBμ⟩ := hB.exists_isCompact_lt_add hB' hδ.ne'
  obtain ⟨KC, hKC, hKCc, hKCμ⟩ := hC.exists_isCompact_lt_add hC' hδ.ne'
  calc rieszSet μ A B C
      ≤ rieszSet μ KA KB KC + μ (A \ KA) * μ KC + μ A * (μ (B \ KB) + μ (C \ KC)) :=
        rieszSet_le_add_of_subset hKA hKBc.measurableSet hB
    _ ≤ rieszSet μ (symmSet μ A) (symmSet μ B) (symmSet μ C) + δ * μ C + μ A * (δ + δ) := by
        gcongr ?_ + ?_ * ?_ + _ * (?_ + ?_)
        · exact (rieszSet_le_symmSet_of_isCompact μ hKAc hKBc hKCc).trans
            (rieszSet_mono (symmSet_mono (measure_mono hKA)) (symmSet_mono (measure_mono hKB))
              (symmSet_mono (measure_mono hKC)))
        · exact measure_sdiff_le_of_lt_add μ hKA hKAc hKAμ
        · exact measure_mono hKC
        · exact measure_sdiff_le_of_lt_add μ hKB hKBc hKBμ
        · exact measure_sdiff_le_of_lt_add μ hKC hKCc hKCμ
    _ = _ := by ring

/-- **The Riesz rearrangement inequality.** For nonnegative measurable functions `f, g, h` on a
finite-dimensional real inner product space whose superlevel sets have finite measure,
`∫∫ f(x) g(x - y) h(y) dx dy ≤ ∫∫ f*(x) g*(x - y) h*(y) dx dy`, where `f*` is the symmetric
decreasing rearrangement of `f`. -/
theorem riesz_le_symmRearrange_of_innerProductSpace {f g h : F → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hh : 0 ≤ h) (hfm : Measurable f) (hgm : Measurable g) (hhm : Measurable h) {a b c : ℝ}
    (ha : distribution μ f a ≠ ⊤) (hb : distribution μ g b ≠ ⊤) (hc : distribution μ h c ≠ ⊤) :
    riesz μ f g h ≤ riesz μ (symmRearrange μ f) (symmRearrange μ g) (symmRearrange μ h) :=
  riesz_le_symmRearrange (rieszSetInequality μ) hf hg hh hfm hgm hhm ha hb hc

end Final

end Rearrangement
