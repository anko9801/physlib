/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The squared norm of Hilbert-valued L²

The squared norm of a square-integrable function is the integral of its squared pointwise norm.

## i. Overview

The identity follows from writing the squared norm as the real part of the `L²` inner product.

## ii. Key results

- `MeasureTheory.L2.norm_sq_eq_integral` : `‖v‖² = ∫ ‖v x‖² dμ`.

## iii. Table of contents

- A. The squared norm as an integral

## iv. References

None.
-/

public section

namespace MeasureTheory.L2

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {μ : Measure X}

/-! ## A. The squared norm as an integral -/

/-- The squared `L²` norm is the integral of the squared pointwise norm. -/
lemma norm_sq_eq_integral (v : Lp E 2 μ) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_def]
  rw [← integral_re (integrable_inner (𝕜 := ℂ) v v)]
  exact integral_congr_ae (ae_of_all _ fun x =>
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (v x)).symm)

end MeasureTheory.L2
