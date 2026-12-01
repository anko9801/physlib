/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Birman–Schwinger comparison of variational dimensions

Negative directions of a factored energy form correspond to directions above one on channel space.

## i. Overview

Consider a shifted kinetic form domain in coordinates where its positive part is the squared
Hilbert norm and the attractive interaction is the squared norm of a bounded map `A`.
The competing forms are on two possibly different Hilbert spaces. The comparison works
even when the perturbation is noncompact, as for pair potentials with a free spectator.

## ii. Key results

- `negative_iff_channel` compares strict trial subspaces of every finite dimension.

## iii. Table of contents

- A. Trial spaces

## iv. References

- A. V. Sobolev, *The Efimov effect. Discrete spectrum asymptotics*, Comm. Math.
  Phys. 156 (1993), 101–126.
-/

@[expose] public noncomputable section

namespace BirmanSchwinger

open scoped InnerProductSpace

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-! ## A. Trial spaces -/

/-- Existence of an `n`-dimensional subspace on which a form is strictly negative. -/
def HasNegativeSpace {E : Type*} [AddCommGroup E] [Module ℂ E] (q : E → ℝ) (n : ℕ) : Prop :=
  ∃ f : (Fin n → ℂ) →ₗ[ℂ] E, Function.Injective f ∧ ∀ u ≠ 0, q (f u) < 0

private lemma adjoint_expands (A : H →L[ℂ] G) {x : H} (h : ‖x‖ < ‖A x‖) :
    ‖A x‖ < ‖A.adjoint (A x)‖ := by
  have hx : 0 < ‖x‖ := by
    by_contra! hn
    rw [norm_eq_zero.mp (le_antisymm hn (norm_nonneg x)), map_zero] at h
    simp at h
  have hi := norm_inner_le_norm (𝕜 := ℂ) x (A.adjoint (A x))
  rw [A.adjoint_inner_right, inner_self_eq_norm_sq_to_K, norm_pow] at hi
  change ‖((‖A x‖ : ℝ) : ℂ)‖ ^ 2 ≤ _ at hi
  rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at hi
  by_contra! hn
  nlinarith [mul_le_mul_of_nonneg_left hn hx.le,
    mul_pos (sub_pos.mpr h) (lt_trans hx h)]

private lemma negative_adjoint (A : H →L[ℂ] G) {n : ℕ}
    (h : HasNegativeSpace (fun x => ‖x‖ ^ 2 - ‖A x‖ ^ 2) n) :
    HasNegativeSpace (fun y => ‖y‖ ^ 2 - ‖A.adjoint y‖ ^ 2) n := by
  obtain ⟨f, hf, he⟩ := h
  have hex {u} (hu : u ≠ 0) : ‖f u‖ < ‖A (f u)‖ := by
    have h₀ := he u hu
    exact lt_of_not_ge fun hn => (not_lt_of_ge (sub_nonneg.mpr
      (pow_le_pow_left₀ (norm_nonneg _) hn 2))) h₀
  refine ⟨A.toLinearMap.comp f, ?_, fun u hu => sub_neg.mpr ?_⟩
  · apply (LinearMap.ker_eq_bot.mp ?_)
    rw [LinearMap.ker_eq_bot']
    intro u hu
    by_contra hn
    have h₀ := hex hn
    change A (f u) = 0 at hu
    simp [hu, not_lt_of_ge (norm_nonneg (f u))] at h₀
  · exact pow_lt_pow_left₀ (adjoint_expands A (hex hu)) (norm_nonneg _) (by decide)

/-- Variational Birman–Schwinger principle for the factored shifted quadratic form.
Every strict negative trial dimension is exactly a strict dimension above one of `A A†`. -/
lemma negative_iff_channel (A : H →L[ℂ] G) (n : ℕ) :
    HasNegativeSpace (fun x => ‖x‖ ^ 2 - ‖A x‖ ^ 2) n ↔
      HasNegativeSpace (fun y => ‖y‖ ^ 2 - (inner ℂ y (A (A.adjoint y))).re) n := by
  have he (y : G) : (inner ℂ y (A (A.adjoint y))).re = ‖A.adjoint y‖ ^ 2 := by
    rw [← A.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    norm_cast
  simp_rw [he]
  exact ⟨negative_adjoint A, fun h => by simpa using negative_adjoint A.adjoint h⟩

/-- If a form-domain chart identifies the weak null space with the fixed points of
`A† A`, its map by `A` identifies that space linearly with the fixed points of `A A†`. -/
def weakSpaceEquiv {X : Type*} [AddCommGroup X] [Module ℂ X] (e : H ≃ₗ[ℂ] X)
    (A : H →L[ℂ] G) (K : Submodule ℂ X)
    (hK : ∀ f, e f ∈ K ↔ A.adjoint (A f) = f) :
    K ≃ₗ[ℂ] Module.End.eigenspace (A ∘L A.adjoint).toLinearMap 1 := by
  have hleft (u : K) : A.adjoint (A (e.symm u.val)) = e.symm u.val :=
    (hK _).mp (by simpa only [e.apply_symm_apply] using u.property)
  have hright (y : Module.End.eigenspace (A ∘L A.adjoint).toLinearMap 1) :
      A (A.adjoint y.val) = y.val := by
    simpa only [Module.End.mem_eigenspace_iff, one_smul, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply] using y.property
  let S := Module.End.eigenspace (A ∘L A.adjoint).toLinearMap 1
  let L := A.toLinearMap.comp (e.symm.toLinearMap.comp K.subtype)
  let forward : K →ₗ[ℂ] S := L.codRestrict S fun u => by
    apply Module.End.mem_eigenspace_iff.mpr
    rw [one_smul]
    change A (A.adjoint (A (e.symm u.val))) = A (e.symm u.val)
    exact congrArg A (hleft u)
  let back (y : S) : K := ⟨e (A.adjoint y.val),
    (hK _).mpr (congrArg A.adjoint (hright y))⟩
  exact
    { forward with
      invFun := back
      left_inv := fun u => Subtype.ext ((congrArg e (hleft u)).trans (e.apply_symm_apply u.val))
      right_inv := fun y => Subtype.ext ((congrArg A (e.symm_apply_apply _)).trans (hright y)) }

end BirmanSchwinger
