/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The convexity argument of Glassey

A positive quantity whose second derivative is bounded by a negative constant can only exist for
a finite time.

## i. Overview

For the focusing nonlinear Schrödinger equation the variance `V(t) = ∫ |x|² |u(t, x)|² dx`
satisfies the virial identity `V'' = 16 E - (nonnegative terms)`, so `V'' ≤ 2c` with `c = 8E`.
When the energy `E` is negative, `V` lies below the downward parabola
`V(0) + V'(0) t + c t²`, which becomes negative in finite time. Since `V > 0` for a nonzero
solution, the solution cannot exist beyond that time. This file proves the calculus part of that
argument, with an explicit bound on the lifespan.

## ii. Key results

- `GlasseyBlowup.le_parabola` : `V(t) ≤ V(0) + V'(0) t + c t²`.
- `GlasseyBlowup.lifespan_le` : the lifespan is at most `(|V'(0)| + √(-c V(0))) / (-c)`.

## iii. Table of contents

- A. Monotonicity on `[0, T)`
- B. The blow-up bound

## iv. References

* R. T. Glassey, *On the blowing up of solutions to the Cauchy problem for nonlinear
  Schrödinger equations*, J. Math. Phys. 18 (1977), 1794–1797.
* T. Cazenave, *Semilinear Schrödinger Equations*, AMS (2003), Theorem 6.5.4.
-/

@[expose] public section

namespace GlasseyBlowup

open Set

/-! ## A. Monotonicity on `[0, T)` -/

/-- A function with nonpositive derivative on `[0, T)` stays below its value at `0`. -/
lemma le_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {T : ℝ}
    (hf : ∀ t ∈ Ico 0 T, HasDerivAt f (f' t) t) (h : ∀ t ∈ Ico 0 T, f' t ≤ 0) :
    ∀ t ∈ Ico 0 T, f t ≤ f 0 := by
  intro t ht
  have hanti : AntitoneOn f (Ico 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 T)
      (fun s hs => (hf s hs).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ico]
      exact fun s hs => (hf s (Ioo_subset_Ico_self hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro s hs
      rw [(hf s (Ioo_subset_Ico_self hs)).deriv]
      exact h s (Ioo_subset_Ico_self hs)
  exact hanti ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht ht.1

/-! ## B. The blow-up bound -/

variable {V V' W : ℝ → ℝ} {T c : ℝ}

/-- If `V'' ≤ 2c` on `[0, T)`, then `V` lies below the parabola `V(0) + V'(0) t + c t²`. -/
lemma le_parabola (hV : ∀ t ∈ Ico 0 T, HasDerivAt V (V' t) t)
    (hV' : ∀ t ∈ Ico 0 T, HasDerivAt V' (W t) t) (hW : ∀ t ∈ Ico 0 T, W t ≤ 2 * c) :
    ∀ t ∈ Ico 0 T, V t ≤ V 0 + V' 0 * t + c * t ^ 2 := by
  have h1 : ∀ t ∈ Ico 0 T, V' t - 2 * c * t ≤ V' 0 := by
    have := le_of_hasDerivAt_nonpos (f := fun t => V' t - 2 * c * t)
      (fun t ht => (hV' t ht).sub ((hasDerivAt_id t).const_mul (2 * c)))
      (fun t ht => by simpa using hW t ht)
    simpa using this
  have h2 := le_of_hasDerivAt_nonpos (f := fun t => V t - V' 0 * t - c * t ^ 2)
    (fun t ht => ((hV t ht).sub ((hasDerivAt_id t).const_mul (V' 0))).sub
      ((hasDerivAt_pow 2 t).const_mul c))
    (fun t ht => by have := h1 t ht; simp; nlinarith)
  intro t ht
  have := h2 t ht
  simp at this
  linarith

/-- **Glassey's blow-up bound.** If `V > 0` and `V'' ≤ 2c < 0` on `[0, T)`, then
`T ≤ (|V'(0)| + √(-c V(0))) / (-c)`. -/
theorem lifespan_le (hc : c < 0) (hV : ∀ t ∈ Ico 0 T, HasDerivAt V (V' t) t)
    (hV' : ∀ t ∈ Ico 0 T, HasDerivAt V' (W t) t) (hW : ∀ t ∈ Ico 0 T, W t ≤ 2 * c)
    (hpos : ∀ t ∈ Ico 0 T, 0 < V t) :
    T ≤ (|V' 0| + Real.sqrt (-c * V 0)) / (-c) := by
  by_contra hT
  push Not at hT
  set s := Real.sqrt (-c * V 0)
  set t₁ := (|V' 0| + s) / (-c)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht₁0 : 0 ≤ t₁ := div_nonneg (add_nonneg (abs_nonneg _) hs0) (neg_nonneg.2 hc.le)
  have ht₁ : t₁ ∈ Ico 0 T := ⟨ht₁0, hT⟩
  have hV0 : 0 ≤ V 0 := (hpos 0 ⟨le_rfl, ht₁0.trans_lt hT⟩).le
  have hss : s ^ 2 = -c * V 0 := Real.sq_sqrt (mul_nonneg (neg_nonneg.2 hc.le) hV0)
  have hct : -c * t₁ = |V' 0| + s := by
    simp only [t₁]
    rw [mul_div_cancel₀ _ (neg_ne_zero.2 hc.ne)]
  have hb : V' 0 ≤ |V' 0| := le_abs_self _
  have hpar := le_parabola hV hV' hW t₁ ht₁
  have hposV := hpos t₁ ht₁
  -- `t₁ (c t₁ + V'(0)) + V(0) ≤ -t₁ s + V(0) ≤ 0`.
  have h1 : c * t₁ ^ 2 + V' 0 * t₁ ≤ -(t₁ * s) := by nlinarith
  have h2 : V 0 ≤ t₁ * s := by
    have : -c * (t₁ * s) = (|V' 0| + s) * s := by rw [← hct]; ring
    nlinarith [abs_nonneg (V' 0)]
  linarith

end GlasseyBlowup
