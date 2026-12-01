/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Tactic.FunProp

/-!
# Matrix expectations on Hilbert-space valued components

## i. Overview

A finite complex matrix acts on the component index of a Hilbert-space valued vector.
The real expectation is phase invariant and locally Lipschitz for the component supremum norm.

## ii. Key results

- `abs_realExpectation_sub_le` bounds a finite perturbation.
- `hasDerivAt_realExpectation` identifies the response to a differentiable perturbation.

## iii. Table of contents

- A. Matrix expectation and its variation

## iv. References

None.
-/

@[expose] public noncomputable section

namespace Matrix

/-! ## A. Matrix expectation and its variation -/

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Quadratic expectation of a component matrix on a finite family of Hilbert-space vectors. -/
def realExpectation
    (J : Matrix ι ι ℂ) (u : ι → H) : ℝ :=
  (∑ i, inner ℂ (u i) (∑ j, J i j • u j)).re

lemma continuous_realExpectation
    (J : Matrix ι ι ℂ) : Continuous (realExpectation (H := H) J) := by
  unfold realExpectation
  fun_prop

lemma realExpectation_unit_smul
    (J : Matrix ι ι ℂ) (u : ι → H) {z : ℂ} (hz : ‖z‖ = 1) :
    realExpectation J (z • u) = realExpectation J u := by
  unfold realExpectation
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_comm (J i _) z, ← Finset.smul_sum, inner_smul_left,
    inner_smul_right, ← mul_assoc]
  rw [mul_comm z, Complex.conj_mul', hz]
  simp

/-- Particle-norm perturbation bound for a matrix observable, using the component supremum
norm. The entry norm sum also applies to matrices without a symmetry hypothesis. -/
lemma abs_realExpectation_sub_le
    (J : Matrix ι ι ℂ) (u v : ι → H) :
    |realExpectation J u - realExpectation J v| ≤
      (∑ i, ∑ j, ‖J i j‖) * ((‖u‖ + ‖v‖) * ‖u - v‖) := by
  have h (i j : ι) : ‖inner ℂ (u i) (u j) - inner ℂ (v i) (v j)‖ ≤
      (‖u‖ + ‖v‖) * ‖u - v‖ := by
    have he : inner ℂ (u i) (u j) - inner ℂ (v i) (v j) =
        inner ℂ (u i) ((u - v) j) + inner ℂ ((u - v) i) (v j) := by
      simp only [Pi.sub_apply, inner_sub_left, inner_sub_right]
      abel
    rw [he, add_mul, mul_comm ‖v‖]
    exact (norm_add_le ..).trans (add_le_add
      ((norm_inner_le_norm ..).trans (mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm (u - v) j)
        (norm_nonneg _) (norm_nonneg _)))
      ((norm_inner_le_norm ..).trans (mul_le_mul (norm_le_pi_norm (u - v) i) (norm_le_pi_norm v j)
        (norm_nonneg _) (norm_nonneg _))))
  let D := fun i j => inner ℂ (u i) (u j) - inner ℂ (v i) (v j)
  have he : realExpectation J u - realExpectation J v = (∑ i, ∑ j, J i j * D i j).re := by
    simp only [realExpectation, inner_sum, inner_smul_right, D, mul_sub, Finset.sum_sub_distrib,
      Complex.sub_re]
  rw [he, Finset.sum_mul]
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul ..).trans_le
    (mul_le_mul_of_nonneg_left (h i j) (norm_nonneg _)))

/-- The first variation in a real parameter, including both slots of the inner product. -/
def expectationVariation (J : Matrix ι ι ℂ) (u w : ι → H) : ℝ :=
  (∑ i, (inner ℂ (u i) (∑ j, J i j • w j) + inner ℂ (w i) (∑ j, J i j • u j))).re

lemma hasDerivAt_realExpectation (J : Matrix ι ι ℂ) {u : ℝ → ι → H} {w : ι → H} {r : ℝ}
    (hu : HasDerivAt u w r) :
    HasDerivAt (fun s => realExpectation J (u s)) (expectationVariation J (u r) w) r := by
  have hj (i : ι) := hasDerivAt_pi.mp hu i
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (HasDerivAt.fun_sum fun i _ =>
    (hj i).inner ℂ (HasDerivAt.fun_sum fun j _ => (hj j).const_smul (J i j)))

end Matrix
