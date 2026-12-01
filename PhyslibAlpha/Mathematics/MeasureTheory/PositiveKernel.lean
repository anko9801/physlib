/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.Mathematics.TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrals of positive semidefinite kernels

An entrywise integral of positive semidefinite complex kernels is positive semidefinite.

## i. Overview

Entrywise integrability suffices even when the index set is uncountable. Each quadratic
form testing positivity involves a finite family of indices.

## ii. Key results

- `Matrix.PosSemidef.integral_kernel` preserves positivity under measure mixtures.
- `Matrix.PosSemidef.kernel_congruence` gives the kernel of finite linear combinations
  of feature vectors.

## iii. Table of contents

- A. Integration of kernels
- B. Linear combinations of evaluation vectors

## iv. References

None.
-/

public section

open MeasureTheory
open scoped ComplexOrder ComplexConjugate

/-! ## A. Integration of kernels -/

/-- Entrywise integration preserves positive semidefiniteness on arbitrary index sets. -/
lemma Matrix.PosSemidef.integral_kernel {Z I : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {K : Z → Matrix I I ℂ} (hi : ∀ i j, Integrable (fun z => K z i j) μ)
    (hp : ∀ᵐ z ∂μ, (K z).PosSemidef) :
    Matrix.PosSemidef (fun i j => ∫ z, K z i j ∂μ) := by
  classical
  refine ⟨Matrix.IsHermitian.ext fun _ _ => ?_, fun x => ?_⟩
  · change conj (∫ z, _ ∂μ) = _
    rw [← integral_conj]
    exact integral_congr_ae (hp.mono fun z hz => hz.isHermitian.apply _ _)
  · let f := fun (i j : I) z => star (x i) * K z i j * x j
    have hf (i j : I) : Integrable (f i j) μ :=
      ((hi _ _).const_mul _).mul_const _
    have h := integral_nonneg_of_ae (hp.mono fun z hz => hz.2 x)
    change 0 ≤ ∫ z, ∑ i ∈ x.support, ∑ j ∈ x.support, f i j z ∂μ at h
    simpa only [Finsupp.sum, integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hf i j)), integral_finsetSum _ (fun j _ => hf _ j),
      f, integral_mul_const, integral_const_mul] using h

/-! ## B. Linear combinations of evaluation vectors -/

/-- Applying a finite linear combination of evaluation vectors at each index preserves
positive semidefiniteness, with no finiteness assumption on the kernel index sets. -/
lemma Matrix.PosSemidef.kernel_congruence {I J D : Type*} [Fintype D] {K : Matrix J J ℂ}
    (hK : K.PosSemidef) (v : I → D → J) (c : I → D → ℂ) :
    Matrix.PosSemidef (fun i j => ∑ a, ∑ b, star (c i a) * c j b * K (v i a) (v j b)) := by
  let w := fun i => ∑ a, c i a • hK.kolmogorovFeature (v i a)
  have he : Matrix.gram ℂ w = fun i j => ∑ a, ∑ b, star (c i a) * c j b * K (v i a) (v j b) := by
    ext i j
    simp only [Matrix.gram_apply, w, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      hK.inner_kolmogorovFeature, RCLike.star_def, mul_assoc]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, mul_left_comm]
  exact he ▸ Matrix.posSemidef_gram ℂ w
