/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.NoncommRing

/-!
# Pickl's estimate for the mean-field counting functional

The growth of the condensate depletion is bounded by itself plus `1/N`.

## i. Overview

Let `P` project the first particle onto the condensate orbital and `pⱼ` project particle `j`
onto the same orbital, for `M = N - 1` other particles `j`. The interaction of the first
particle with particle `j` is a bounded self-adjoint `Vⱼ`, and `m` is the Hartree mean-field
potential of the first particle. The single algebraic input from physics is
`pⱼ Vⱼ pⱼ = m pⱼ`: projecting the partner onto the condensate replaces the pair interaction
by the mean field.

The depletion of a state `Ψ` is `α = ‖(1 - P) Ψ‖²`. Its time derivative is controlled by
`⟨Ψ, P (m - Vⱼ) (1 - P) Ψ⟩`. Inserting `1 = pⱼ + (1 - pⱼ)` on both sides of the
interaction splits this into three terms. Two contain at least two depleted factors and are
bounded by `v α`. The remaining term `⟨Ψ, P pⱼ Vⱼ (1 - pⱼ) (1 - P) Ψ⟩` has only one
depleted factor on each side. Averaging it over the `M` partners and applying the
Cauchy–Schwarz inequality to the sum gives `M v² + M² v² α`, since two different partners
contribute only through their depletions. The result is Pickl's bound
`|⟨Ψ, P (m - Vⱼ) (1 - P) Ψ⟩| ≤ 5 v (α + 1/M)`.

All statements are in an arbitrary complex Hilbert space. The exchange symmetry of a bosonic
state enters only as the hypotheses that every partner has the same depletion and gives the
same value of the functional.

## ii. Key results

- `MeanFieldEstimate.mul_sub_mul_eq` is the operator decomposition by partner projections.
- `MeanFieldEstimate.norm_sum_sq_le` is the Cauchy–Schwarz bound for the one-depletion terms.
- `MeanFieldEstimate.norm_inner_le` is Pickl's estimate.

## iii. Table of contents

- A. Projections in a Hilbert space
- B. The mean-field data
- C. Terms with two depleted factors
- D. The term with one depleted factor
- E. Pickl's estimate

## iv. References

- P. Pickl, *A simple derivation of mean field limits for quantum systems*,
  Lett. Math. Phys. 97, 151–164 (2011), https://doi.org/10.1007/s11005-011-0470-4.
- M. Knowles and P. Pickl, *Mean-field dynamics: singular potentials and rate of
  convergence*, Commun. Math. Phys. 298, 101–138 (2010),
  https://doi.org/10.1007/s00220-010-1010-2.
-/

@[expose] public noncomputable section

namespace ColdAtoms.MeanFieldEstimate

open scoped InnerProductSpace
open Finset ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-!
## A. Projections in a Hilbert space
-/

lemma inner_map_left {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (x y : E) :
    ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ :=
  hA.isSymmetric x y

lemma norm_apply_le {p : E →L[ℂ] E} (hp : IsStarProjection p) (x : E) : ‖p x‖ ≤ ‖x‖ :=
  (p.le_opNorm x).trans <| by
    simpa using mul_le_mul_of_nonneg_right (IsStarProjection.norm_le p hp) (norm_nonneg x)

omit [CompleteSpace E] in
lemma norm_apply_le_of_norm_le {A : E →L[ℂ] E} {v : ℝ} (hA : ‖A‖ ≤ v) (x : E) :
    ‖A x‖ ≤ v * ‖x‖ :=
  (A.le_opNorm x).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg x))

omit [CompleteSpace E] in
lemma commute_apply {A B : E →L[ℂ] E} (h : Commute A B) (x : E) : A (B x) = B (A x) := by
  change (A * B) x = (B * A) x
  rw [h.eq]

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] in
lemma _root_.Commute.one_sub_left' {R : Type*} [Ring R] {a b : R} (h : Commute a b) :
    Commute (1 - a) b :=
  (Commute.one_left b).sub_left h

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] in
lemma _root_.Commute.one_sub_right' {R : Type*} [Ring R] {a b : R} (h : Commute a b) :
    Commute a (1 - b) :=
  (Commute.one_right a).sub_right h

/-!
## B. The mean-field data
-/

/-- The hypotheses of Pickl's estimate. `P` and `p j` project the first particle and its
partners on the condensate orbital, `V j` is the bounded interaction of the first particle
with partner `j`, and `m` is the mean field felt by the first particle. -/
structure Data {κ : Type*} (P : E →L[ℂ] E) (p V : κ → E →L[ℂ] E) (m : E →L[ℂ] E) (v : ℝ) :
    Prop where
  /-- The condensate projection of the first particle. -/
  proj : IsStarProjection P
  /-- The condensate projection of each partner. -/
  proj_partner : ∀ j, IsStarProjection (p j)
  /-- Projections of different particles commute. -/
  comm : ∀ j, Commute P (p j)
  /-- Projections of partners commute. -/
  comm_partner : ∀ j k, Commute (p j) (p k)
  /-- Each pair interaction is self-adjoint. -/
  selfAdjoint : ∀ j, IsSelfAdjoint (V j)
  /-- Each pair interaction is bounded by `v`. -/
  norm_le : ∀ j, ‖V j‖ ≤ v
  /-- The interaction with partner `j` does not act on the other partners. -/
  comm_interaction : ∀ j k, j ≠ k → Commute (V j) (p k)
  /-- The mean field is self-adjoint. -/
  selfAdjoint_meanField : IsSelfAdjoint m
  /-- The mean field is bounded by `v`. -/
  norm_meanField_le : ‖m‖ ≤ v
  /-- The mean field acts on the first particle only. -/
  comm_meanField : ∀ j, Commute m (p j)
  /-- Projecting the partner on the condensate turns the pair interaction into the
  mean field. -/
  meanField : ∀ j, p j * V j * p j = m * p j

/-- The decomposition of `P (m - V) (1 - P)` along `1 = p + (1 - p)`, valid in any ring when
`p V p = m p` and `m` commutes with the idempotent `p`. -/
lemma mul_sub_mul_eq {R : Type*} [Ring R] (P p m V : R) (hp : IsIdempotentElem p)
    (hm : Commute m p) (hpVp : p * V * p = m * p) :
    P * (m - V) * (1 - P) = P * (1 - p) * (m - V) * (1 - p) * (1 - P)
      - P * p * V * (1 - p) * (1 - P) - P * (1 - p) * V * p * (1 - P) := by
  have h1 : p * (m - V) * p = 0 := by
    rw [mul_sub, sub_mul, hpVp, ← hm.eq, mul_assoc, hp.eq, sub_self]
  have h2 : p * m * (1 - p) = 0 := by
    rw [← hm.eq, mul_assoc, mul_sub, mul_one, hp.eq, sub_self, mul_zero]
  have h3 : (1 - p) * m * p = 0 := by
    rw [mul_assoc, hm.eq, ← mul_assoc, sub_mul, one_mul, hp.eq, sub_self, zero_mul]
  calc P * (m - V) * (1 - P)
      = P * (p * (m - V) * p) * (1 - P) + P * (p * m * (1 - p)) * (1 - P)
        + P * ((1 - p) * m * p) * (1 - P) + P * (1 - p) * (m - V) * (1 - p) * (1 - P)
        - P * p * V * (1 - p) * (1 - P) - P * (1 - p) * V * p * (1 - P) := by noncomm_ring
    _ = _ := by rw [h1, h2, h3]; noncomm_ring

namespace Data

variable {κ : Type*} {P m : E →L[ℂ] E} {p V : κ → E →L[ℂ] E} {v : ℝ}
  (hD : Data P p V m v)
include hD

lemma nonneg : 0 ≤ v := (norm_nonneg _).trans hD.norm_meanField_le

lemma commute_one_sub (j : κ) : Commute (1 - P) (1 - p j) :=
  ((hD.comm j).one_sub_left').one_sub_right'

/-!
## C. Terms with two depleted factors
-/

/-- The term `P (1 - pⱼ) Vⱼ pⱼ (1 - P)` is bounded by the two depletions. -/
lemma norm_inner_depleted_partner_le (Ψ : E) (j : κ) :
    ‖⟪Ψ, (P * (1 - p j) * V j * p j * (1 - P)) Ψ⟫_ℂ‖
      ≤ v * (‖(1 - p j) Ψ‖ * ‖(1 - P) Ψ‖) := by
  have hq := (hD.proj_partner j).one_sub
  have e : ⟪Ψ, (P * (1 - p j) * V j * p j * (1 - P)) Ψ⟫_ℂ =
      ⟪P ((1 - p j) Ψ), V j (p j ((1 - P) Ψ))⟫_ℂ := by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [← inner_map_left hD.proj.isSelfAdjoint, ← inner_map_left hq.isSelfAdjoint,
      commute_apply ((hD.comm j).one_sub_right')]
  rw [e]
  refine (norm_inner_le_norm _ _).trans ?_
  have h1 := norm_apply_le hD.proj ((1 - p j) Ψ)
  have h2 := norm_apply_le_of_norm_le (hD.norm_le j) (p j ((1 - P) Ψ))
  have h3 := norm_apply_le (hD.proj_partner j) ((1 - P) Ψ)
  have hv := hD.nonneg
  calc ‖P ((1 - p j) Ψ)‖ * ‖V j (p j ((1 - P) Ψ))‖
      ≤ ‖(1 - p j) Ψ‖ * (v * ‖(1 - P) Ψ‖) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left h3 hv)
    _ = _ := by ring

/-- The term `P (1 - pⱼ) (m - Vⱼ) (1 - pⱼ) (1 - P)` is bounded by the two depletions. -/
lemma norm_inner_depleted_both_le (Ψ : E) (j : κ) :
    ‖⟪Ψ, (P * (1 - p j) * (m - V j) * (1 - p j) * (1 - P)) Ψ⟫_ℂ‖
      ≤ 2 * v * (‖(1 - p j) Ψ‖ * ‖(1 - P) Ψ‖) := by
  have hq := (hD.proj_partner j).one_sub
  have e : ⟪Ψ, (P * (1 - p j) * (m - V j) * (1 - p j) * (1 - P)) Ψ⟫_ℂ =
      ⟪P ((1 - p j) Ψ), (m - V j) ((1 - p j) ((1 - P) Ψ))⟫_ℂ := by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [← inner_map_left hD.proj.isSelfAdjoint, ← inner_map_left hq.isSelfAdjoint,
      commute_apply ((hD.comm j).one_sub_right')]
  rw [e]
  refine (norm_inner_le_norm _ _).trans ?_
  have hmV : ‖m - V j‖ ≤ 2 * v := by
    linarith [norm_sub_le m (V j), hD.norm_meanField_le, hD.norm_le j]
  have h1 := norm_apply_le hD.proj ((1 - p j) Ψ)
  have h2 := norm_apply_le_of_norm_le hmV ((1 - p j) ((1 - P) Ψ))
  have h3 := norm_apply_le hq ((1 - P) Ψ)
  have hv := hD.nonneg
  calc ‖P ((1 - p j) Ψ)‖ * ‖(m - V j) ((1 - p j) ((1 - P) Ψ))‖
      ≤ ‖(1 - p j) Ψ‖ * (2 * v * ‖(1 - P) Ψ‖) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left h3 (by linarith))
    _ = _ := by ring

/-!
## D. The term with one depleted factor
-/

/-- The vector `(1 - pⱼ) Vⱼ pⱼ P Ψ`, in which only partner `j` is depleted. -/
def scattered (p V : κ → E →L[ℂ] E) (P : E →L[ℂ] E) (Ψ : E) (j : κ) : E :=
  (1 - p j) (V j (p j (P Ψ)))

omit hD in
lemma inner_scattered (Ψ : E) (j : κ) (hq : IsStarProjection (1 - p j))
    (hp : IsStarProjection (p j)) (hP : IsStarProjection P) (hV : IsSelfAdjoint (V j)) :
    ⟪Ψ, (P * p j * V j * (1 - p j) * (1 - P)) Ψ⟫_ℂ = ⟪scattered p V P Ψ j, (1 - P) Ψ⟫_ℂ := by
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, scattered]
  rw [← inner_map_left hP.isSelfAdjoint, ← inner_map_left hp.isSelfAdjoint,
    ← inner_map_left hV, ← inner_map_left hq.isSelfAdjoint]

lemma norm_scattered_le (Ψ : E) (j : κ) : ‖scattered p V P Ψ j‖ ≤ v * ‖Ψ‖ := by
  have h1 := norm_apply_le (hD.proj_partner j).one_sub (V j (p j (P Ψ)))
  have h2 := norm_apply_le_of_norm_le (hD.norm_le j) (p j (P Ψ))
  have h3 := norm_apply_le (hD.proj_partner j) (P Ψ)
  have h4 := norm_apply_le hD.proj Ψ
  have hv := hD.nonneg
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (h3.trans h4) hv))

/-- Moving the depletion of partner `k` through the scattering of partner `j ≠ k`. -/
lemma scattered_comm (Ψ : E) {j k : κ} (hjk : j ≠ k) :
    (1 - p k) (V j (p j (P Ψ))) = V j (p j (P ((1 - p k) Ψ))) := by
  have c2 : Commute (1 - p k) (V j) := ((hD.comm_interaction j k hjk).symm).one_sub_left'
  have c3 : Commute (1 - p k) (p j) := (hD.comm_partner k j).one_sub_left'
  have c4 : Commute (1 - p k) P := ((hD.comm k).symm).one_sub_left'
  rw [commute_apply c2, commute_apply c3, commute_apply c4]

/-- Two different partners interfere only through their depletions. -/
lemma norm_inner_scattered_le (Ψ : E) {j k : κ} (hjk : j ≠ k) :
    ‖⟪scattered p V P Ψ j, scattered p V P Ψ k⟫_ℂ‖
      ≤ v ^ 2 * (‖(1 - p k) Ψ‖ * ‖(1 - p j) Ψ‖) := by
  have hqj := (hD.proj_partner j).one_sub
  have hqk := (hD.proj_partner k).one_sub
  have e : ⟪scattered p V P Ψ j, scattered p V P Ψ k⟫_ℂ =
      ⟪V j (p j (P ((1 - p k) Ψ))), V k (p k (P ((1 - p j) Ψ)))⟫_ℂ := by
    have c1 : Commute (1 - p k) (1 - p j) :=
      ((hD.comm_partner k j).one_sub_left').one_sub_right'
    simp only [scattered]
    rw [← inner_map_left hqk.isSelfAdjoint, commute_apply c1, inner_map_left hqj.isSelfAdjoint,
      hD.scattered_comm Ψ hjk, hD.scattered_comm Ψ (Ne.symm hjk)]
  rw [e]
  refine (norm_inner_le_norm _ _).trans ?_
  have hv := hD.nonneg
  have bound : ∀ (i l : κ), ‖V i (p i (P ((1 - p l) Ψ)))‖ ≤ v * ‖(1 - p l) Ψ‖ := fun i l =>
    (norm_apply_le_of_norm_le (hD.norm_le i) _).trans (mul_le_mul_of_nonneg_left
      ((norm_apply_le (hD.proj_partner i) _).trans (norm_apply_le hD.proj _)) hv)
  calc ‖V j (p j (P ((1 - p k) Ψ)))‖ * ‖V k (p k (P ((1 - p j) Ψ)))‖
      ≤ (v * ‖(1 - p k) Ψ‖) * (v * ‖(1 - p j) Ψ‖) := by
        gcongr
        · exact bound j k
        · exact bound k j
    _ = _ := by ring

/-- Cauchy–Schwarz for the sum over partners: `M` diagonal terms and `M²` interference terms
weighted by the depletion. -/
lemma norm_sum_sq_le [Fintype κ] [DecidableEq κ] (Ψ : E) {a : ℝ}
    (ha : ∀ j, ‖(1 - p j) Ψ‖ = a) :
    ‖∑ j, scattered p V P Ψ j‖ ^ 2 ≤
      Fintype.card κ * (v * ‖Ψ‖) ^ 2 + (Fintype.card κ : ℝ) ^ 2 * (v ^ 2 * a ^ 2) := by
  set X := scattered p V P Ψ
  have hdiag : ∀ j, ‖⟪X j, X j⟫_ℂ‖ ≤ (v * ‖Ψ‖) ^ 2 := fun j => by
    refine (norm_inner_le_norm _ _).trans ?_
    have := hD.norm_scattered_le Ψ j
    rw [← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hrow : ∀ j, ∑ k, ‖⟪X j, X k⟫_ℂ‖ ≤
      (v * ‖Ψ‖) ^ 2 + Fintype.card κ * (v ^ 2 * a ^ 2) := fun j => by
    rw [← add_sum_erase _ _ (mem_univ j)]
    gcongr
    · exact hdiag j
    · calc ∑ k ∈ univ.erase j, ‖⟪X j, X k⟫_ℂ‖
          ≤ ∑ k ∈ univ.erase j, v ^ 2 * a ^ 2 := sum_le_sum fun k hk => by
            have := hD.norm_inner_scattered_le Ψ (Ne.symm (ne_of_mem_erase hk))
            rwa [ha, ha, ← sq] at this
        _ ≤ ∑ _k : κ, v ^ 2 * a ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
        _ = _ := by simp
  calc ‖∑ j, X j‖ ^ 2 = (⟪∑ j, X j, ∑ k, X k⟫_ℂ).re := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl
    _ ≤ ‖⟪∑ j, X j, ∑ k, X k⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ∑ j, ∑ k, ‖⟪X j, X k⟫_ℂ‖ := by
        rw [sum_inner]
        simp only [inner_sum]
        exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ _j : κ, ((v * ‖Ψ‖) ^ 2 + Fintype.card κ * (v ^ 2 * a ^ 2)) := sum_le_sum fun j _ =>
        hrow j
    _ = _ := by simp; ring

/-!
## E. Pickl's estimate
-/

/-- The one-depletion terms summed over the partners. -/
lemma norm_sum_inner_le [Fintype κ] [DecidableEq κ] (Ψ : E) (hΨ : ‖Ψ‖ = 1) {a : ℝ}
    (ha : ∀ j, ‖(1 - p j) Ψ‖ = a) (haP : ‖(1 - P) Ψ‖ = a) :
    ‖∑ j, ⟪Ψ, (P * p j * V j * (1 - p j) * (1 - P)) Ψ⟫_ℂ‖ ≤
      2 * v * (Fintype.card κ * a ^ 2 + 1) := by
  have hv := hD.nonneg
  have ha0 : 0 ≤ a := haP ▸ norm_nonneg _
  rw [sum_congr rfl fun j _ => inner_scattered Ψ j (hD.proj_partner j).one_sub
    (hD.proj_partner j) hD.proj (hD.selfAdjoint j), ← sum_inner]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [haP]
  have hs := hD.norm_sum_sq_le Ψ ha
  rw [hΨ, mul_one] at hs
  set M : ℝ := (Fintype.card κ : ℝ)
  set s := ‖∑ j, scattered p V P Ψ j‖
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hsq : (s * a) ^ 2 ≤ (2 * v * (M * a ^ 2 + 1)) ^ 2 := by
    rw [mul_pow]
    calc s ^ 2 * a ^ 2 ≤ (M * v ^ 2 + M ^ 2 * (v ^ 2 * a ^ 2)) * a ^ 2 := by
          gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (M * a ^ 2), sq_nonneg v, mul_nonneg hM (sq_nonneg a),
          mul_nonneg (sq_nonneg v) (mul_nonneg hM (sq_nonneg a))]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq

/-- **Pickl's estimate.** If every partner has the same depletion `a` as the first particle,
and the functional `⟨Ψ, P (m - Vⱼ) (1 - P) Ψ⟩` does not depend on the partner, then it is
bounded by `5 v (a² + 1/M)`. -/
lemma norm_inner_le [Fintype κ] [DecidableEq κ] [Nonempty κ] (Ψ : E) (hΨ : ‖Ψ‖ = 1)
    (ha : ∀ j, ‖(1 - p j) Ψ‖ = ‖(1 - P) Ψ‖)
    (hf : ∀ j k, ⟪Ψ, (P * (m - V j) * (1 - P)) Ψ⟫_ℂ = ⟪Ψ, (P * (m - V k) * (1 - P)) Ψ⟫_ℂ)
    (j₀ : κ) :
    ‖⟪Ψ, (P * (m - V j₀) * (1 - P)) Ψ⟫_ℂ‖ ≤
      5 * v * (‖(1 - P) Ψ‖ ^ 2 + 1 / Fintype.card κ) := by
  set a := ‖(1 - P) Ψ‖
  set M : ℝ := (Fintype.card κ : ℝ)
  have hM : 0 < M := Nat.cast_pos.2 Fintype.card_pos
  have hv := hD.nonneg
  set f : κ → ℂ := fun j => ⟪Ψ, (P * (m - V j) * (1 - P)) Ψ⟫_ℂ
  have hsum : (M : ℂ) * f j₀ = ∑ j, f j := by
    rw [sum_congr rfl fun j _ => (hf j j₀ : f j = f j₀), sum_const, card_univ, nsmul_eq_mul,
      Complex.ofReal_natCast]
  have hsplit : ∀ j, f j = ⟪Ψ, (P * (1 - p j) * (m - V j) * (1 - p j) * (1 - P)) Ψ⟫_ℂ
      - ⟪Ψ, (P * p j * V j * (1 - p j) * (1 - P)) Ψ⟫_ℂ
      - ⟪Ψ, (P * (1 - p j) * V j * p j * (1 - P)) Ψ⟫_ℂ := fun j => by
    simp only [f]
    rw [mul_sub_mul_eq P (p j) m (V j) (hD.proj_partner j).isIdempotentElem
      (hD.comm_meanField j) (hD.meanField j)]
    simp only [sub_apply, inner_sub_right]
  have hbound : ‖∑ j, f j‖ ≤ M * (2 * v * a ^ 2) + 2 * v * (M * a ^ 2 + 1) + M * (v * a ^ 2) := by
    rw [sum_congr rfl fun j _ => hsplit j, sum_sub_distrib, sum_sub_distrib]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum fun j _ => hD.norm_inner_depleted_both_le Ψ j).trans_eq ?_
      simp only [ha, sum_const, card_univ, nsmul_eq_mul, M]; ring
    · exact hD.norm_sum_inner_le Ψ hΨ ha rfl
    · refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum fun j _ => hD.norm_inner_depleted_partner_le Ψ j).trans_eq ?_
      simp only [ha, sum_const, card_univ, nsmul_eq_mul, M]; ring
  have hf₀ : ‖f j₀‖ = ‖∑ j, f j‖ / M := by
    rw [← hsum, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM.le]; field_simp
  change ‖f j₀‖ ≤ _
  rw [hf₀, div_le_iff₀ hM]
  calc ‖∑ j, f j‖ ≤ _ := hbound
    _ ≤ 5 * v * (a ^ 2 + 1 / M) * M := by
      rw [mul_assoc (5 * v), add_mul, div_mul_cancel₀ _ hM.ne']
      nlinarith [mul_nonneg hv (mul_nonneg hM.le (sq_nonneg a))]

end Data

end ColdAtoms.MeanFieldEstimate
