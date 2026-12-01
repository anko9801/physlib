/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Resolvent of an operator with finite matrix blocks

## i. Overview

For a Hilbert basis with a finite component index, a continuous family of matrices
over a compact parameter space defines a bounded operator. Inverting its matrices
pointwise outside their spectra gives an inverse on the full space of amplitudes.

## ii. Key results

- `spectrum_subset` bounds the spectrum by the spectra of all parameter matrices.

## iii. Table of contents

- A. Matrix multipliers
- B. Resolvent

## iv. References

- Mathlib, `lp.mapCLM` and `continuousAt_matrix_inv`.
-/

@[expose] public noncomputable section

namespace HilbertBlockSpectrum

open Set Matrix
open scoped Topology ENNReal

variable {ι σ H A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype σ] [DecidableEq σ] [TopologicalSpace A] [CompactSpace A]

/-! ## A. Matrix multipliers -/

variable (b : HilbertBasis ι ℂ H) (t : ι → A)

/-- A scalar continuous multiplier represented in a Hilbert basis. -/
def scalarMap (c : C(A, ℂ)) : H →L[ℂ] H :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    lp.mapCLM 2 (fun n => c (t n) • ContinuousLinearMap.id ℂ ℂ) (norm_nonneg c)
      (fun n => (norm_smul_le ..).trans (by simpa using c.norm_coe_le_norm (t n))) ∘L
      b.repr.toContinuousLinearEquiv.toContinuousLinearMap

private lemma scalarMap_coeff (c : C(A, ℂ)) (x : H) (n : ι) :
    b.repr (scalarMap b t c x) n = c (t n) * b.repr x n := by
  simp [scalarMap]

/-- Matrix of continuous scalar multipliers acting in the given Hilbert basis. -/
def operator (B : C(A, Matrix σ σ ℂ)) : (σ → H) →L[ℂ] (σ → H) :=
  ContinuousLinearMap.pi fun i => ∑ j, (scalarMap b t
    ⟨fun a => B a i j, by fun_prop⟩).comp (ContinuousLinearMap.proj j)

omit [DecidableEq σ] in
lemma coeff_operator (B : C(A, Matrix σ σ ℂ)) (x : σ → H) (n : ι) :
    (fun i => b.repr (operator b t B x i) n) = B (t n) *ᵥ fun j => b.repr (x j) n := by
  funext i
  let read := (lp.evalCLM ℂ (fun _ : ι => ℂ) 2 n).comp
    b.repr.toContinuousLinearEquiv.toContinuousLinearMap
  change read ((∑ j, (scalarMap b t ⟨fun a => B a i j, by fun_prop⟩).comp
    (ContinuousLinearMap.proj j) : (σ → H) →L[ℂ] H) x) = _
  rw [sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact scalarMap_coeff b t _ (x j) n

omit [Fintype σ] [DecidableEq σ] in
private lemma coeff_ext {x y : σ → H}
    (h : ∀ n i, b.repr (x i) n = b.repr (y i) n) : x = y := by
  funext i
  apply b.repr.injective
  exact lp.ext (funext fun n => h n i)

omit [DecidableEq σ] in
/-- The operator acts by a single matrix on each basis level, for arbitrary coefficients. -/
lemma operator_basis (B : C(A, Matrix σ σ ℂ)) (m : ι) (v : σ → ℂ) :
    operator b t B (fun i => v i • b m) = fun i => (B (t m) *ᵥ v) i • b m := by
  classical
  apply coeff_ext b
  intro n i
  rw [congrFun (coeff_operator b t B _ n) i]
  by_cases hm : m = n
  · subst n
    simp [map_smul, b.repr_self]
  · simp [map_smul, b.repr_self, lp.single_apply, Ne.symm hm, mulVec, dotProduct]

/-! ## B. Resolvent -/

/-- Outside the union of the block spectra the full operator has a bounded inverse shift. -/
lemma spectrum_subset [CompleteSpace H] (B : C(A, Matrix σ σ ℂ)) {z : ℂ}
    (hz : z ∈ spectrum ℂ (operator b t B)) : ∃ a : A, z ∈ spectrum ℂ (B a) := by
  classical
  by_contra! h
  let M : C(A, Matrix σ σ ℂ) := ⟨fun a => algebraMap ℂ _ z - B a, by fun_prop⟩
  have hdet (a : A) : IsUnit (M a).det := (M a).isUnit_iff_isUnit_det.mp
    (not_not.mp fun hbad => h a (spectrum.mem_iff.mpr hbad))
  let N : C(A, Matrix σ σ ℂ) := ⟨fun a => (M a)⁻¹, continuous_iff_continuousAt.mpr fun a =>
    (continuousAt_matrix_inv (M a) (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp (hdet a)))).comp M.continuous.continuousAt⟩
  let T := algebraMap ℂ ((σ → H) →L[ℂ] (σ → H)) z - operator b t B
  have ht (x : σ → H) (n : ι) :
      (fun i => b.repr (T x i) n) = M (t n) *ᵥ fun j => b.repr (x j) n := by
    rw [show M (t n) = algebraMap ℂ _ z - B (t n) from rfl, sub_mulVec,
      Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, ← coeff_operator b t]
    funext i
    change b.repr (z • x i - operator b t B x i) n = _
    simp
    rfl
  have hleft : Function.LeftInverse (operator b t N) T := by
    intro x
    apply coeff_ext b
    intro n i
    rw [congrFun (coeff_operator b t N _ n) i, ht, mulVec_mulVec]
    simp [N, nonsing_inv_mul _ (hdet _)]
  have hright : Function.RightInverse (operator b t N) T := by
    intro x
    apply coeff_ext b
    intro n i
    rw [congrFun (ht _ n) i, coeff_operator, mulVec_mulVec]
    simp [N, mul_nonsing_inv _ (hdet _)]
  exact (spectrum.mem_iff.mp hz) (ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hleft.injective, hright.surjective⟩)

end HilbertBlockSpectrum
