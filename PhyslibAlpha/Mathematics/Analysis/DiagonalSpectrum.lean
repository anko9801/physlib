/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.Mathematics.Analysis.FredholmSequence
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Spectrum on the closed span of a Riesz sequence

## i. Overview

An orthonormal family embedded by a bounded linear map that is bounded below is a Riesz
sequence. An operator diagonal on such a sequence has spectrum on its closed span equal
to the closure of its diagonal values, even if the ambient space is only a Banach space.

## ii. Key results

- `spectrum_part` computes the spectrum on the closed span of the eigenvectors.
- `essential_part` identifies its Fredholm essential spectrum under high-level recurrence.

## iii. Table of contents

- A. The invariant closed span
- B. Resolvent estimate

## iv. References

- Mathlib, `Orthonormal.inner_sum`.
-/

@[expose] public noncomputable section

namespace DiagonalSpectrum

open Set Submodule Filter
open scoped Topology InnerProductSpace ComplexConjugate NNReal

variable {𝕜 H E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-! ## A. The invariant closed span -/

/-- Closed linear span of an indexed family. -/
def space (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E] (a : ι → E) : Submodule 𝕜 E :=
  (span 𝕜 (range a)).topologicalClosure

variable (a : ι → E)

instance [CompleteSpace E] : CompleteSpace (space 𝕜 a) :=
  (span 𝕜 (range a)).isClosed_topologicalClosure.completeSpace_coe

/-- A generator as an element of its closed span. -/
def generator (i : ι) : space 𝕜 a :=
  ⟨a i, (span 𝕜 _).le_topologicalClosure (subset_span (mem_range_self i))⟩

lemma generators_dense : Dense (span 𝕜 (range (generator (𝕜 := 𝕜) a)) : Set (space 𝕜 a)) := by
  intro x
  rw [closure_subtype]
  change (x : E) ∈ closure ((space 𝕜 a).subtype '' _)
  rw [← Submodule.map_coe, Submodule.map_span, ← range_comp]
  exact x.property

variable (D : E →L[𝕜] E) {value : ι → 𝕜} (he : ∀ i, D (a i) = value i • a i)

include he in
lemma invariant : ∀ x ∈ space 𝕜 a, D x ∈ space 𝕜 a := by
  apply closure_minimal _ ((span 𝕜 (range a)).isClosed_topologicalClosure.preimage D.continuous)
  change span 𝕜 (range a) ≤ (space 𝕜 a).comap D.toLinearMap
  apply span_le.mpr
  rintro _ ⟨i, rfl⟩
  change D (a i) ∈ space 𝕜 a
  rw [he]
  exact (space 𝕜 a).smul_mem _ (generator (𝕜 := 𝕜) a i).property

/-- The bounded operator induced on the closed span of its prescribed eigenvectors. -/
def part (he : ∀ i, D (a i) = value i • a i) : space 𝕜 a →L[𝕜] space 𝕜 a :=
  D.restrict (invariant a D he)

lemma part_generator (i : ι) :
    part a D he (generator a i) = value i • generator a i := Subtype.ext (he i)

/-! ## B. Resolvent estimate -/

variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma norm_sum_sq {u : ι → H} (ho : Orthonormal 𝕜 u) (s : Finset ι) (c : ι → 𝕜) :
    ‖∑ i ∈ s, c i • u i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), ho.inner_sum]
  simp [RCLike.conj_mul]

private lemma lower_sum {u : ι → H} (ho : Orthonormal 𝕜 u) (s : Finset ι) (c v : ι → 𝕜)
    {δ : ℝ} (hδ : 0 < δ) (hv : ∀ i, δ ≤ ‖v i‖) :
    δ * ‖∑ i ∈ s, c i • u i‖ ≤ ‖∑ i ∈ s, (v i * c i) • u i‖ := by
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow, norm_sum_sq ho, norm_sum_sq ho, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [norm_mul, mul_pow]
    gcongr
    exact hv i

/-- On the closed span of a bounded-below image of an orthonormal family, the spectrum
of a bounded diagonal operator is exactly the closure of its eigenvalue set. -/
lemma spectrum_part [CompleteSpace E] {u : ι → H} (ho : Orthonormal 𝕜 u)
    (J : H →L[𝕜] E) {L : ℝ≥0} (hJ : ∀ x, ‖x‖ ≤ L * ‖J x‖)
    (D : E →L[𝕜] E) (value : ι → 𝕜) (he : ∀ i, D (J (u i)) = value i • J (u i)) :
    spectrum 𝕜 (part (J ∘ u) D he) = closure (range value) := by
  classical
  let a := J ∘ u
  let V := space 𝕜 a
  let g := generator (𝕜 := 𝕜) a
  let B := part a D he
  have hg (i : ι) : B (g i) = value i • g i := part_generator a D he i
  have hn (i : ι) : g i ≠ 0 := by
    intro hh
    have heq : J (u i) = 0 := congrArg Subtype.val hh
    exact (not_le_of_gt zero_lt_one) (by simpa [heq, ho.norm_eq_one i] using hJ (u i))
  apply le_antisymm
  · intro z hspec
    by_contra hz
    rw [Metric.mem_closure_iff] at hz
    push Not at hz
    obtain ⟨δ, hδ, hfar⟩ := hz
    have hd (i : ι) : δ ≤ ‖z - value i‖ := by
      simpa [dist_eq_norm] using hfar (value i) (mem_range_self i)
    let T := algebraMap 𝕜 (V →L[𝕜] V) z - B
    have ht (i : ι) : T (g i) = (z - value i) • g i := by
      change z • g i - B (g i) = _
      rw [hg, sub_smul]
    have hgSum (s : Finset ι) (c : ι → 𝕜) :
        ‖∑ i ∈ s, c i • g i‖ = ‖J (∑ i ∈ s, c i • u i)‖ := by
      rw [map_sum]
      simp only [map_smul]
      change ‖((∑ i ∈ s, c i • g i : V) : E)‖ = _
      simp [g, generator, a]
    have hbound : ∀ x : V, δ * ‖x‖ ≤ (‖J‖ * L) * ‖T x‖ := by
      intro x
      have hclosed : IsClosed {w : V | δ * ‖w‖ ≤ (‖J‖ * L) * ‖T w‖} :=
        isClosed_le (by fun_prop) (by fun_prop)
      apply closure_minimal _ hclosed (generators_dense a x)
      intro w hw
      obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
      change δ * ‖∑ i ∈ c.support, c i • g i‖ ≤ (‖J‖ * L) * ‖T (∑ i ∈ c.support, c i • g i)‖
      let t (i : ι) := (z - value i) * c i
      have hTsum : T (∑ i ∈ c.support, c i • g i) = ∑ i ∈ c.support, t i • g i := by
        simp only [map_sum, map_smul, ht, smul_smul, t, mul_comm]
      rw [hTsum, hgSum, hgSum]
      calc
        _ ≤ δ * (‖J‖ * ‖∑ i ∈ c.support, c i • u i‖) :=
          mul_le_mul_of_nonneg_left (J.le_opNorm _) hδ.le
        _ = ‖J‖ * (δ * ‖∑ i ∈ c.support, c i • u i‖) := mul_left_comm ..
        _ ≤ ‖J‖ * ‖∑ i ∈ c.support, t i • u i‖ :=
          mul_le_mul_of_nonneg_left (lower_sum ho _ _ _ hδ hd) (norm_nonneg _)
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hJ _) (norm_nonneg _)
    let K : ℝ≥0 := ⟨‖J‖ * L / δ, by positivity⟩
    have hanti := T.antilipschitz_of_bound (K := K) (fun x => by
      change ‖x‖ ≤ ‖J‖ * L / δ * ‖T x‖
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm ‖x‖]
      exact hbound x)
    have hc : IsClosed (T.range : Set V) := hanti.isClosed_range T.uniformContinuous
    have hsurj : Function.Surjective T := by
      intro x
      apply closure_minimal _ hc (generators_dense a x)
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      have hne : z - value i ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hd i))
      exact ⟨(z - value i)⁻¹ • g i, by simp [ht, smul_smul, hne, g]⟩
    exact (spectrum.mem_iff.mp hspec) (ContinuousLinearMap.isUnit_iff_bijective.mpr
      ⟨hanti.injective, hsurj⟩)
  · apply closure_minimal _ (spectrum.isClosed _)
    rintro _ ⟨i, rfl⟩
    rw [spectrum.mem_iff, ContinuousLinearMap.isUnit_iff_bijective]
    intro h
    apply hn i
    apply h.injective
    change value i • g i - B (g i) = _
    simp [hg]

private lemma separated_image {u : ι → H} (ho : Orthonormal 𝕜 u) (J : H →L[𝕜] E)
    {L : ℝ≥0} (hJ : ∀ x, ‖x‖ ≤ L * ‖J x‖) {i j : ι} (hij : i ≠ j) :
    ((L : ℝ) + 1)⁻¹ ≤ dist (J (u i)) (J (u j)) := by
  classical
  have hL : 0 < (L : ℝ) + 1 := by positivity
  have h := norm_sub_sq (𝕜 := 𝕜) (u i) (u j)
  simp [ho.norm_eq_one, orthonormal_iff_ite.mp ho, hij] at h
  have hone : 1 ≤ ‖u i - u j‖ := by nlinarith [norm_nonneg (u i - u j)]
  rw [dist_eq_norm, ← map_sub, inv_le_iff_one_le_mul₀ hL]
  exact (hone.trans (hJ _)).trans (by nlinarith [norm_nonneg (J (u i - u j))])

/-- High-level clusters of a bounded-below image of an orthonormal eigenfamily are
Fredholm essential in the entire ambient space, also after any compact perturbation. -/
lemma not_isFredholm_of_cluster [ProperSpace 𝕜] {u : ι → H} (ho : Orthonormal 𝕜 u)
    (J : H →L[𝕜] E) {L : ℝ≥0} (hJ : ∀ x, ‖x‖ ≤ L * ‖J x‖)
    (D : E →L[𝕜] E) (value : ι → 𝕜) (he : ∀ i, D (J (u i)) = value i • J (u i))
    (height : ι → ℝ) {z : 𝕜} (hz : MapClusterPt z (comap height atTop) value)
    (K : E →L[𝕜] E) (hK : IsCompactOperator K) :
    ¬ (algebraMap 𝕜 _ z - (D + K)).IsFredholm := by
  classical
  have hL : 0 < (L : ℝ) + 1 := by positivity
  refine FredholmSequence.not_isFredholm_shift_of_cluster D (J ∘ u) value height
    (C := ‖J‖) (δ := ((L : ℝ) + 1)⁻¹) ?_ (inv_pos.mpr hL) ?_ he hz K hK
  · intro i
    simpa [ho.norm_eq_one] using J.le_opNorm (u i)
  · exact fun _ _ hij => separated_image ho J hJ hij

/-- If every spectral value is approached at arbitrarily high levels, every point in the
spectrum of the part is Fredholm essential. -/
lemma essential_part [ProperSpace 𝕜] [CompleteSpace E] {u : ι → H} (ho : Orthonormal 𝕜 u)
    (J : H →L[𝕜] E) {L : ℝ≥0} (hJ : ∀ x, ‖x‖ ≤ L * ‖J x‖)
    (D : E →L[𝕜] E) (value : ι → 𝕜) (he : ∀ i, D (J (u i)) = value i • J (u i))
    (height : ι → ℝ) (hr : ∀ z ∈ closure (range value), MapClusterPt z (comap height atTop) value)
    (z : 𝕜) :
    let B := part (J ∘ u) D he
    ¬ (algebraMap 𝕜 _ z - B).IsFredholm ↔ z ∈ closure (range value) := by
  classical
  intro B
  constructor
  · intro hbad
    by_contra hout
    rw [← spectrum_part ho J hJ D value he, spectrum.mem_iff, not_not] at hout
    obtain ⟨v, hv⟩ := hout
    apply hbad
    change ((algebraMap 𝕜 _ z) - part (J ∘ u) D he).IsFredholm
    rw [← hv]
    exact (ContinuousLinearEquiv.unitsEquiv _ _ v).isFredholm
  · intro hz
    let a := J ∘ u
    let g := generator (𝕜 := 𝕜) a
    have hL : 0 < (L : ℝ) + 1 := by positivity
    rw [show B = B + 0 by simp]
    refine FredholmSequence.not_isFredholm_shift_of_cluster B g value height
      (C := ‖J‖) (δ := ((L : ℝ) + 1)⁻¹) ?_ (inv_pos.mpr hL) ?_ (part_generator a D he)
      (hr z hz) 0 isCompactOperator_zero
    · intro i
      change ‖J (u i)‖ ≤ ‖J‖
      simpa [ho.norm_eq_one] using J.le_opNorm (u i)
    · exact fun _ _ hij => separated_image ho J hJ hij

end DiagonalSpectrum
