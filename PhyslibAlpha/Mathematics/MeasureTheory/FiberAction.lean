/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Pointwise action of bounded operators on Hilbert-valued L²

The action of an operator on the values of a square-integrable function respects adjoints.

## i. Overview

The map is a unital star algebra homomorphism. It transports operator identities to the
space of square-integrable wave functions over any measure.

## ii. Key results

- `MeasureTheory.L2.fiberAction` bundles pointwise composition as a star homomorphism.

## iii. Table of contents

- A. The pointwise action

## iv. References

None.
-/

public noncomputable section

namespace MeasureTheory.L2

open scoped InnerProductSpace

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] (μ : Measure X)

/-! ## A. The pointwise action -/

/-- The unital star representation on square-integrable functions induced by acting on values. -/
def fiberAction : (E →L[ℂ] E) →⋆ₐ[ℂ] (Lp E 2 μ →L[ℂ] Lp E 2 μ) where
  toFun A := A.compLpL 2 μ
  map_one' := by
    ext1 v
    exact Lp.ext ((ContinuousLinearMap.coeFn_compLpL (1 : E →L[ℂ] E) v).mono fun _ h => h)
  map_mul' A B := by
    ext1 v
    apply Lp.ext
    filter_upwards [(A * B).coeFn_compLpL (p := 2) v, A.coeFn_compLpL (B.compLpL 2 μ v),
      B.coeFn_compLpL (p := 2) v] with x h₁ h₂ h₃
    exact h₁.trans ((congrArg A h₃.symm).trans h₂.symm)
  map_zero' := by
    ext1 v
    exact Lp.ext ((ContinuousLinearMap.coeFn_compLpL (0 : E →L[ℂ] E) v).trans
      (Lp.coeFn_zero E 2 μ).symm)
  map_add' := ContinuousLinearMap.add_compLpL
  commutes' c := by
    ext1 v
    apply Lp.ext
    filter_upwards [(algebraMap ℂ (E →L[ℂ] E) c).coeFn_compLpL (p := 2) v, Lp.coeFn_smul c v]
      with x hx hs
    exact hx.trans hs.symm
  map_star' A := by
    ext1 v
    apply ext_inner_right ℂ
    intro w
    change inner ℂ ((star A).compLpL 2 μ v) w = inner ℂ ((A.compLpL 2 μ).adjoint v) w
    rw [ContinuousLinearMap.adjoint_inner_left, inner_def, inner_def]
    apply integral_congr_ae
    filter_upwards [(star A).coeFn_compLpL (p := 2) v, A.coeFn_compLpL (p := 2) w] with x hv hw
    rw [hv, hw]
    exact A.adjoint_inner_left _ _

lemma fiberAction_apply_ae (A : E →L[ℂ] E) (v : Lp E 2 μ) :
    ⇑(fiberAction μ A v) =ᵐ[μ] fun x => A (v x) := A.coeFn_compLpL v

end MeasureTheory.L2
