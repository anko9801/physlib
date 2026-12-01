/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.StarOrder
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
- B. Normalization of stable channels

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

/-- A linear change of coordinates preserves all finite negative trial dimensions. -/
lemma negative_iff_of_equiv {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
    [Module ℂ Y] (e : X ≃ₗ[ℂ] Y) {q : X → ℝ} {r : Y → ℝ} (h : ∀ x, r (e x) = q x) (n : ℕ) :
    HasNegativeSpace q n ↔ HasNegativeSpace r n := by
  constructor
  · rintro ⟨f, hf, hq⟩
    exact ⟨e.toLinearMap.comp f, e.injective.comp hf, fun u hu => (h (f u)).trans_lt (hq u hu)⟩
  · rintro ⟨f, hf, hr⟩
    refine ⟨e.symm.toLinearMap.comp f, e.symm.injective.comp hf, fun u hu => ?_⟩
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← h, e.apply_symm_apply] using hr u hu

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

/-! ## B. Normalization of stable channels -/

/-- The positive square root of the single-channel gap, in units where the threshold is one. -/
def gapRoot (F : H →L[ℂ] H) : H →L[ℂ] H := CFC.sqrt (1 - F * F.adjoint)

/-- Subtracting a contractive channel block from the identity gives a positive gap. -/
lemma gap_nonneg (F : H →L[ℂ] H) (hF : ‖F‖ < 1) :
    0 ≤ 1 - F * F.adjoint := by
  apply sub_nonneg.mpr
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (mul_star_self_nonneg F)).mp
  refine (norm_mul_le ..).trans ?_
  rw [norm_star]
  nlinarith [mul_nonneg (sub_nonneg.mpr hF.le) (add_nonneg (norm_nonneg F) zero_le_one)]

/-- Normalizing a strictly contractive channel absorbs its entire diagonal form into the norm. -/
lemma gapRoot_norm_sq (F : H →L[ℂ] H) (hF : ‖F‖ < 1) (x : H) :
    ‖gapRoot F x‖ ^ 2 = ‖x‖ ^ 2 - ‖F.adjoint x‖ ^ 2 := by
  let S := gapRoot F
  have hs : S.adjoint = S := (CFC.sqrt_nonneg _).star_eq
  have hsq : S * S = 1 - F * F.adjoint := CFC.sqrt_mul_sqrt_self _ (gap_nonneg F hF)
  have h : inner ℂ (S x) (S x) = inner ℂ x (x - F (F.adjoint x)) := by
    rw [← S.adjoint_inner_right, hs]
    exact congrArg (inner ℂ x) (DFunLike.congr_fun hsq x)
  rw [inner_sub_right, ← F.adjoint_inner_left] at h
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

/-- At a strict contraction the diagonal gap has a bounded inverse. -/
lemma gap_isUnit (F : H →L[ℂ] H) (hF : ‖F‖ < 1) : IsUnit (1 - F * F.adjoint) := by
  apply (Units.oneSub (F * F.adjoint) ?_).isUnit
  apply (norm_mul_le ..).trans_lt
  rw [ContinuousLinearMap.adjoint.norm_map]
  nlinarith [mul_pos (sub_pos.mpr hF) (add_pos_of_nonneg_of_pos (norm_nonneg F) zero_lt_one)]

/-- A strict contraction gives an invertible change of channel coordinates via the gap root. -/
def gapChart (F : H →L[ℂ] H) (hF : ‖F‖ < 1) : H ≃ₗ[ℂ] H := by
  let S := gapRoot F
  have hu : IsUnit S := by
    apply (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
    rw [sq, show S * S = 1 - F * F.adjoint from CFC.sqrt_mul_sqrt_self _ (gap_nonneg F hF)]
    exact gap_isUnit F hF
  exact LinearEquiv.ofBijective S.toLinearMap
    (ContinuousLinearMap.isHomeomorph_of_isUnit hu).bijective

/-- In the normalized coordinates the diagonal channel form is exactly the Hilbert norm. -/
lemma gapChart_norm_sq (F : H →L[ℂ] H) (hF : ‖F‖ < 1) (x : H) :
    ‖gapChart F hF x‖ ^ 2 = ‖x‖ ^ 2 - ‖F.adjoint x‖ ^ 2 :=
  gapRoot_norm_sq F hF x

/-- Removing the diagonal blocks of a finite family of strictly contractive channels
preserves its variational counts after normalization by the positive gap roots. -/
lemma negative_iff_offDiagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → H →L[ℂ] H)
    (hF : ∀ i, ‖F i‖ < 1) (B : PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H))
    (hB : ∀ y i, B y i = ∑ j, F i ((F j).adjoint (y j))) (n : ℕ) :
    let S := fun i => gapChart (F i) (hF i)
    HasNegativeSpace (fun y => ‖y‖ ^ 2 - (inner ℂ y (B y)).re) n ↔
      HasNegativeSpace (fun y : PiLp 2 (fun _ : ι => H) => ‖y‖ ^ 2 -
        ∑ i, (inner ℂ ((S i).symm (y i)) (∑ j ∈ Finset.univ.erase i,
          F i ((F j).adjoint ((S j).symm (y j))))).re) n := by
  intro S
  let e := WithLp.linearEquiv 2 ℂ (ι → H)
  let U := e.trans ((LinearEquiv.piCongrRight S).trans e.symm)
  have hu (y : PiLp 2 (fun _ : ι => H)) (i : ι) : U y i = S i (y i) := rfl
  apply negative_iff_of_equiv U
  intro y
  have split (i) : (inner ℂ (y i) (B y i)).re =
      (inner ℂ (y i) (∑ j ∈ Finset.univ.erase i, F i ((F j).adjoint (y j)))).re +
        ‖(F i).adjoint (y i)‖ ^ 2 := by
    rw [hB, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), inner_add_right, Complex.add_re,
      ← (F i).adjoint_inner_left]
    exact congrArg (_ + ·) (inner_self_eq_norm_sq (𝕜 := ℂ) _)
  simp only [PiLp.norm_sq_eq_of_L2, hu, LinearEquiv.symm_apply_apply, PiLp.inner_apply,
    Complex.re_sum, split, Finset.sum_add_distrib]
  simp_rw [show ∀ i, ‖S i (y i)‖ ^ 2 = ‖y i‖ ^ 2 - ‖(F i).adjoint (y i)‖ ^ 2 from
    fun i => gapChart_norm_sq _ _ _]
  rw [Finset.sum_sub_distrib]
  ring

end BirmanSchwinger
