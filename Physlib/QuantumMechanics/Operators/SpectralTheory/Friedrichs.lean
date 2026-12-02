/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import Physlib.QuantumMechanics.Operators.SpectralTheory.ClosedForm
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# The Friedrichs extension

A densely defined symmetric operator that is bounded below has a self-adjoint extension with the
same lower bound.

## i. Overview

Let `A` be densely defined and symmetric with `m ‖x‖² ≤ re ⟪x, A x⟫`. Its form `⟪x, A y⟫` on the
domain of `A` is semibounded. Complete the domain of `A` in the energy inner product to a Hilbert
space `Ê`. The inclusion into `H` extends to a contraction `ι : Ê → H`, and the energy inner
product of `ξ ∈ Ê` with `x ∈ dom A` is `⟪ι ξ, (A + 1 - m) x⟫`. Hence `ι` is injective: the form is
closable. On the range of `ι` the closed form `⟪ι⁻¹ u, ι⁻¹ v⟫ₑ - (1 - m) ⟪u, v⟫` is represented by
a self-adjoint operator `A_F`, which extends `A`. This is the Friedrichs extension.

## ii. Key results

- `LinearPMap.Friedrichs.injective_extension` : the closability of the form of `A`.
- `LinearPMap.Friedrichs.form_isClosed` : the closure of the form is closed.
- `LinearPMap.Friedrichs.isSelfAdjoint` and `LinearPMap.Friedrichs.le_extension` :
  **the Friedrichs extension** is a self-adjoint extension of `A`.

## iii. Table of contents

- A. The form of a semibounded operator
- B. The energy completion
- C. The Friedrichs extension

## iv. References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis,
  Self-Adjointness*, Theorem X.23.
* T. Kato, *Perturbation Theory for Linear Operators*, Theorem VI.2.11.
-/

@[expose] public noncomputable section

open Complex UniformSpace
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace LinearPMap

namespace Friedrichs

variable {A : H →ₗ.[ℂ] H} (hA : A.IsSymmetric) {m : ℝ}
  (hm : ∀ x : A.domain, m * ‖(x : H)‖ ^ 2 ≤ re ⟪(x : H), A x⟫_ℂ)

/-! ## A. The form of a semibounded operator -/

/-- The form `⟪x, A y⟫` on the domain of a semibounded symmetric operator. -/
@[reducible] def form : SemiboundedForm H where
  domain := A.domain
  form := (innerₛₗ ℂ).compl₂ A.toFun |>.comp A.domain.subtype
  conj_symm x y := by
    change conj ⟪(y : H), A x⟫_ℂ = ⟪(x : H), A y⟫_ℂ
    rw [inner_conj_symm]
    exact hA x y
  bound := m
  bound_le := hm

omit [CompleteSpace H] in
include hA hm in
lemma form_apply (x y : A.domain) : (form hA hm).form x y = ⟪(x : H), A y⟫_ℂ := rfl

/-! ## B. The energy completion -/

/-- The inclusion of the energy space of the form into `H`, a contraction. -/
def incl : (form hA hm).FormDomain →L[ℂ] H :=
  (A.domain.subtype.comp (form hA hm).toDomain.toLinearMap).mkContinuous 1 fun x => by
    rw [one_mul]; exact (form hA hm).norm_le_norm_formDomain x

/-- The extension of the inclusion to the energy completion. -/
def extension : Completion (form hA hm).FormDomain →L[ℂ] H := (incl hA hm).fromCompletion

lemma extension_coe (x : (form hA hm).FormDomain) :
    extension hA hm (x : Completion (form hA hm).FormDomain) =
      (((form hA hm).toDomain x : A.domain) : H) :=
  (incl hA hm).fromCompletion_apply_coe x

/-- The extension is a contraction. -/
lemma norm_extension_le (ξ : Completion (form hA hm).FormDomain) :
    ‖extension hA hm ξ‖ ≤ ‖ξ‖ := by
  induction ξ using Completion.induction_on with
  | hp => exact isClosed_le (extension hA hm).continuous.norm continuous_norm
  | ih x =>
    rw [extension_coe, Completion.norm_coe]
    exact (form hA hm).norm_le_norm_formDomain x

/-- The energy inner product of `ξ` with `x ∈ dom A` is `⟪ι ξ, (A + 1 - m) x⟫`. -/
lemma inner_coe_eq (ξ : Completion (form hA hm).FormDomain) (x : A.domain) :
    ⟪ξ, (((form hA hm).toDomain.symm x : (form hA hm).FormDomain) :
        Completion (form hA hm).FormDomain)⟫_ℂ =
      ⟪extension hA hm ξ, A x + ((1 - m : ℝ) : ℂ) • (x : H)⟫_ℂ := by
  induction ξ using Completion.induction_on with
  | hp =>
    exact isClosed_eq (continuous_id.inner continuous_const)
      ((extension hA hm).continuous.inner continuous_const)
  | ih y =>
    rw [Completion.inner_coe, extension_coe, (form hA hm).inner_formDomain,
      LinearEquiv.apply_symm_apply, inner_add_right, inner_smul_right]
    rfl

/-- **Closability.** The extension of the inclusion to the energy completion is injective. -/
lemma injective_extension :
    Function.Injective (extension hA hm) := by
  refine (injective_iff_map_eq_zero (extension hA hm)).mpr fun ξ hξ => ?_
  have h0 : ∀ x : (form hA hm).FormDomain,
      ⟪ξ, (x : Completion (form hA hm).FormDomain)⟫_ℂ = 0 := fun x => by
    have := inner_coe_eq hA hm ξ ((form hA hm).toDomain x)
    rw [LinearEquiv.symm_apply_apply] at this
    rw [this]
    change ⟪extension hA hm ξ, _⟫_ℂ = 0
    rw [hξ, inner_zero_left]
  have hall : ∀ η : Completion (form hA hm).FormDomain, ⟪ξ, η⟫_ℂ = 0 := fun η => by
    induction η using Completion.induction_on with
    | hp => exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
    | ih x => exact h0 x
  exact inner_self_eq_zero.mp (hall ξ)

/-! ## C. The Friedrichs extension -/


/-- The identification of the energy completion with the closed form domain. -/
def equivRange : Completion (form hA hm).FormDomain ≃ₗ[ℂ]
    LinearMap.range (extension hA hm).toLinearMap :=
  LinearEquiv.ofInjective (extension hA hm).toLinearMap (injective_extension hA hm)

lemma equivRange_apply (ξ : Completion (form hA hm).FormDomain) :
    ((equivRange hA hm ξ : LinearMap.range (extension hA hm).toLinearMap) : H) =
      extension hA hm ξ := rfl

/-- The closure of the form of `A`: `⟪ι⁻¹ u, ι⁻¹ v⟫ₑ - (1 - m) ⟪u, v⟫` on the range of `ι`. -/
@[reducible] def closedForm : SemiboundedForm H where
  domain := LinearMap.range (extension hA hm).toLinearMap
  form := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun u v => ⟪(equivRange hA hm).symm u, (equivRange hA hm).symm v⟫_ℂ -
      ((1 - m : ℝ) : ℂ) * ⟪(u : H), (v : H)⟫_ℂ)
    (fun u u' v => by
      rw [LinearEquiv.map_add, inner_add_left, Submodule.coe_add, inner_add_left]; ring)
    (fun c u v => by
      rw [LinearEquiv.map_smul, inner_smul_left, Submodule.coe_smul, inner_smul_left]; ring)
    (fun u v v' => by
      rw [LinearEquiv.map_add, inner_add_right, Submodule.coe_add, inner_add_right]; ring)
    (fun c u v => by
      rw [LinearEquiv.map_smul, inner_smul_right, Submodule.coe_smul, inner_smul_right]
      simp only [RingHom.id_apply]; ring)
  conj_symm u v := by
    simp only [LinearMap.mk₂'ₛₗ_apply]
    rw [_root_.map_sub (starRingEnd ℂ), _root_.map_mul (starRingEnd ℂ), conj_ofReal,
      inner_conj_symm, inner_conj_symm]
  bound := m
  bound_le u := by
    simp only [LinearMap.mk₂'ₛₗ_apply, sub_re, re_ofReal_mul]
    set ξ := (equivRange hA hm).symm u
    have hu : (u : H) = extension hA hm ξ := by
      rw [← equivRange_apply hA hm, LinearEquiv.apply_symm_apply]
    have h1 : re ⟪ξ, ξ⟫_ℂ = ‖ξ‖ ^ 2 := by rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl
    have h2 : re ⟪(u : H), (u : H)⟫_ℂ = ‖(u : H)‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl
    have h3 : ‖(u : H)‖ ≤ ‖ξ‖ := hu ▸ norm_extension_le hA hm ξ
    rw [h1, h2]
    nlinarith [norm_nonneg (u : H)]

lemma closedForm_energy (u v : (closedForm hA hm).domain) :
    (closedForm hA hm).energy u v =
      ⟪(equivRange hA hm).symm u, (equivRange hA hm).symm v⟫_ℂ := by
  change (⟪(equivRange hA hm).symm u, (equivRange hA hm).symm v⟫_ℂ -
      ((1 - m : ℝ) : ℂ) * ⟪(u : H), (v : H)⟫_ℂ) + ((1 - m : ℝ) : ℂ) * ⟪(u : H), (v : H)⟫_ℂ = _
  ring

/-- The closure of the form of `A` is a closed form. -/
lemma form_isClosed : (closedForm hA hm).IsClosed := by
  let e : (closedForm hA hm).FormDomain ≃ Completion (form hA hm).FormDomain :=
    ((closedForm hA hm).toDomain.trans (equivRange hA hm).symm).toEquiv
  have hiso : Isometry e := by
    refine AddMonoidHomClass.isometry_of_norm
      ((closedForm hA hm).toDomain.trans (equivRange hA hm).symm) fun x => ?_
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), (closedForm hA hm).norm_formDomain_sq,
      closedForm_energy, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rfl
  exact (completeSpace_congr (e := e) hiso.isUniformEmbedding).mpr inferInstance

/-- The domain of `A` lies in the closed form domain. -/
lemma domain_le : A.domain ≤ (closedForm hA hm).domain := fun x hx => by
  refine ⟨((form hA hm).toDomain.symm ⟨x, hx⟩ : (form hA hm).FormDomain), ?_⟩
  change extension hA hm _ = x
  rw [extension_coe, LinearEquiv.apply_symm_apply]

/-- The closed form domain is dense. -/
lemma closedForm_dense (hdense : A.HasDenseDomain) : Dense ((closedForm hA hm).domain : Set H) :=
  hdense.mono (domain_le hA hm)

/-- The Friedrichs extension of `A`. -/
def extensionOperator : H →ₗ.[ℂ] H := (closedForm hA hm).operator

/-- **Friedrichs extension.** The Friedrichs extension is self-adjoint. -/
theorem isSelfAdjoint (hdense : A.HasDenseDomain) : IsSelfAdjoint (extensionOperator hA hm) :=
  (closedForm hA hm).operator_isSelfAdjoint (form_isClosed hA hm)
    (closedForm_dense hA hm hdense)

/-- The closed form represents `A` on its domain. -/
lemma closedForm_apply_domain (v : (closedForm hA hm).domain) (x : A.domain) :
    (closedForm hA hm).form v ⟨x, domain_le hA hm x.2⟩ = ⟪(v : H), A x⟫_ℂ := by
  have hx : (equivRange hA hm).symm ⟨x, domain_le hA hm x.2⟩ =
      (((form hA hm).toDomain.symm x : (form hA hm).FormDomain) :
        Completion (form hA hm).FormDomain) := by
    apply (equivRange hA hm).injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [equivRange_apply, extension_coe, LinearEquiv.apply_symm_apply]
  set ξ := (equivRange hA hm).symm v
  have hv : (v : H) = extension hA hm ξ := by
    rw [← equivRange_apply hA hm, LinearEquiv.apply_symm_apply]
  simp only [closedForm, LinearMap.mk₂'ₛₗ_apply]
  rw [hx, inner_coe_eq, ← hv, inner_add_right, inner_smul_right]
  ring

/-- The Friedrichs extension extends `A`. -/
lemma le_extension (hdense : A.HasDenseDomain) : A ≤ extensionOperator hA hm := by
  refine ⟨fun x hx => ?_, fun x y hxy => ?_⟩
  · exact (closedForm hA hm).mem_operator_domain_of_form
      (u := ⟨x, domain_le hA hm hx⟩) (closedForm_apply_domain hA hm · ⟨x, hx⟩)
  · obtain ⟨y, hy⟩ := y
    change (x : H) = y at hxy
    subst hxy
    exact ((closedForm hA hm).operator_apply_of_form (closedForm_dense hA hm hdense)
      (u := ⟨x, domain_le hA hm x.2⟩) (closedForm_apply_domain hA hm · x) hy).symm

end Friedrichs

end LinearPMap
