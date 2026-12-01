/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Fixed vectors after quotienting by a fixed line

A fixed class may be represented by a generalized fixed vector with defect in the removed line.

## i. Overview

All constructions work on an arbitrary vector space over a field. Only the dimension formulas
require finitely many neutral directions. The ambient space can be infinite-dimensional.

## ii. Key results

- `fixedClassEquiv` identifies the fixed vectors of the quotient with the corresponding
  preimage of the line modulo the line itself.

## iii. Table of contents

- A. Fixed classes and their lifts
- B. Dimension of the fixed space
- C. Reduction at a conserved linear functional

## iv. References

None.
-/

@[expose] public noncomputable section

namespace LinearMap.FixedLine

open Submodule LinearMap
open scoped Pointwise

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-! ## A. Fixed classes and their lifts -/

/-- The exact secular term is linear in the number of periods. -/
lemma iterate_of_shear (M : E →ₗ[K] E) {g w : E} {c : K}
    (hg : M g = g) (hw : M w = w + c • g) (k : ℕ) :
    (M ^ k) w = w + ((k : K) * c) • g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_add, map_smul, hg, hw]
    simp [Nat.cast_succ, add_mul, add_smul, add_assoc, add_comm]

/-- Vectors whose displacement under the endomorphism lies in the designated line. -/
def lifts (M : E →ₗ[K] E) (g : E) : Submodule K E :=
  (K ∙ g).comap (M - LinearMap.id)

variable (M : E →ₗ[K] E) {g : E} (hg : M g = g)

include hg in
lemma mem_lifts : g ∈ lifts M g := by
  change M g - g ∈ K ∙ g
  simp [hg]

/-- The induced action after dividing out the line spanned by a fixed vector. -/
def quotientMap : E ⧸ (K ∙ g) →ₗ[K] E ⧸ (K ∙ g) :=
  (K ∙ g).mapQ (K ∙ g) M (Submodule.span_le.mpr (by simp [hg]))

/-- Projection of a lift onto its fixed class. -/
def project : lifts M g →ₗ[K] LinearMap.ker (quotientMap M hg - LinearMap.id) :=
  (((K ∙ g).mkQ).comp (lifts M g).subtype).codRestrict _ fun x => by
    change (K ∙ g).mkQ (M x) - (K ∙ g).mkQ x = 0
    rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact x.property

lemma project_surjective : Function.Surjective (project M hg) := by
  intro q
  obtain ⟨x, hx⟩ := (K ∙ g).mkQ_surjective q.val
  have he := q.property
  rw [← hx] at he
  change (K ∙ g).mkQ (M x) - (K ∙ g).mkQ x = 0 at he
  rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
  exact ⟨⟨x, he⟩, Subtype.ext hx⟩

lemma ker_project : LinearMap.ker (project M hg) = K ∙ (⟨g, mem_lifts M hg⟩ : lifts M g) := by
  ext x
  change project M hg x = 0 ↔ _
  rw [← Subtype.coe_inj]
  change (K ∙ g).mkQ x.val = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton,
    Submodule.mem_span_singleton]
  exact exists_congr fun a => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- A fixed class is precisely a lift modulo the fixed line. -/
def fixedClassEquiv : (lifts M g ⧸ (K ∙ (⟨g, mem_lifts M hg⟩ : lifts M g))) ≃ₗ[K]
    LinearMap.ker (quotientMap M hg - LinearMap.id) :=
  (Submodule.quotEquivOfEq _ _ (ker_project M hg).symm).trans
    ((project M hg).quotKerEquivOfSurjective (project_surjective M hg))

/-! ## B. Dimension of the fixed space -/

/-- The defect on a lift takes its values in the removed line. -/
def defect (M : E →ₗ[K] E) (g : E) : lifts M g →ₗ[K] (K ∙ g : Submodule K E) :=
  ((M - LinearMap.id).comp (lifts M g).subtype).codRestrict _ fun x => x.property

/-- The zero-defect lifts are exactly the fixed vectors before quotienting. -/
def fixedLiftEquiv (M : E →ₗ[K] E) (g : E) :
    LinearMap.ker (M - LinearMap.id) ≃ₗ[K] LinearMap.ker (defect M g) where
  toFun x := ⟨⟨x, by change (M - LinearMap.id : E →ₗ[K] E) x.val ∈ K ∙ g; rw [x.property]; simp⟩,
    Subtype.ext x.property⟩
  invFun x := ⟨x.val.val, congrArg Subtype.val x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma range_defect_eq_top (h : g ∈ LinearMap.range (M - LinearMap.id)) :
    LinearMap.range (defect M g) = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  obtain ⟨v, hv⟩ := h
  intro y
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp y.property
  have he : (M - LinearMap.id : E →ₗ[K] E) (a • v) = y := by rw [map_smul, hv, ha]
  refine ⟨⟨a • v, ?_⟩, Subtype.ext he⟩
  change (M - LinearMap.id : E →ₗ[K] E) (a • v) ∈ K ∙ g
  exact he ▸ y.property

lemma range_defect_eq_bot (h : g ∉ LinearMap.range (M - LinearMap.id)) :
    LinearMap.range (defect M g) = ⊥ := by
  apply LinearMap.range_eq_bot.mpr
  ext x : 1
  apply Subtype.ext
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.property
  by_cases h0 : a = 0
  · change (M - LinearMap.id : E →ₗ[K] E) x.val = 0
    simpa only [h0, zero_smul] using ha.symm
  · apply (h _).elim
    refine ⟨a⁻¹ • x.val, ?_⟩
    rw [map_smul]
    rw [← ha, inv_smul_smul₀ h0]

/-- Count neutral classes after removing a nonzero fixed line. A generalized vector mapping
onto the removed direction contributes one additional class. Only the original fixed space
is assumed finite-dimensional. -/
lemma finrank_fixed_quotient [FiniteDimensional K (LinearMap.ker (M - LinearMap.id))]
    (h0 : g ≠ 0) [Decidable (g ∈ LinearMap.range (M - LinearMap.id))] :
    Module.finrank K (LinearMap.ker (quotientMap M hg - LinearMap.id)) + 1 =
      Module.finrank K (LinearMap.ker (M - LinearMap.id)) +
        (if g ∈ LinearMap.range (M - LinearMap.id) then 1 else 0) := by
  let D := defect M g
  let : FiniteDimensional K (LinearMap.ker D) := (fixedLiftEquiv M g).finiteDimensional
  let : FiniteDimensional K (lifts M g ⧸ LinearMap.ker D) :=
    D.quotKerEquivRange.symm.finiteDimensional
  let : FiniteDimensional K (lifts M g) := Module.Finite.of_submodule_quotient (LinearMap.ker D)
  have he := LinearMap.finrank_range_add_finrank_ker D
  have hq := (K ∙ (⟨g, mem_lifts M hg⟩ : lifts M g)).finrank_quotient_add_finrank
  rw [(fixedClassEquiv M hg).finrank_eq, finrank_span_singleton (by simpa using h0)] at hq
  rw [← (fixedLiftEquiv M g).finrank_eq] at he
  rw [hq, ← he, add_comm]
  congr 1
  change Module.finrank K (LinearMap.range (defect M g)) = _
  by_cases h : g ∈ LinearMap.range (M - LinearMap.id)
  · rw [range_defect_eq_top M h, finrank_top, finrank_span_singleton h0]
    simp [h]
  · rw [range_defect_eq_bot M h, finrank_bot]
    simp [h]

/-! ## C. Reduction at a conserved linear functional -/

variable {ℓ : E →ₗ[K] K} (hℓ : ∀ x, ℓ (M x) = ℓ x)

/-- Restrict the return to the tangent space of a conserved quantity. -/
def tangentMap : LinearMap.ker ℓ →ₗ[K] LinearMap.ker ℓ :=
  M.restrict fun x hx => (hℓ x).trans hx

include hg in
/-- A fixed gauge direction inside the tangent space. -/
lemma tangent_fixed (h₀ : ℓ g = 0) :
    tangentMap M hℓ ⟨g, h₀⟩ = ⟨g, h₀⟩ := Subtype.ext hg

variable {w : E} {c : K}

/-- Projection along a transverse direction whose displacement is a multiple of the
fixed vector. Fixed vectors project to lifts of neutral classes on the constraint. -/
def transverseProjection (h₀ : ℓ g = 0) (hw : M w = w + c • g) (h₁ : ℓ w = 1) :
    LinearMap.ker (M - LinearMap.id) →ₗ[K] lifts (tangentMap M hℓ) ⟨g, h₀⟩ where
  toFun x := by
    have hx : M x.val = x.val := sub_eq_zero.mp x.property
    let y : LinearMap.ker ℓ := ⟨x.val - ℓ x.val • w, by simp [h₁]⟩
    refine ⟨y, Submodule.mem_span_singleton.mpr ⟨-(ℓ x.val * c), Subtype.ext ?_⟩⟩
    change -(ℓ x.val * c) • g = M (x.val - ℓ x.val • w) - (x.val - ℓ x.val • w)
    rw [map_sub, map_smul, hx, hw, smul_add, smul_smul, neg_smul]
    abel
  map_add' x y := by
    apply Subtype.ext
    apply Subtype.ext
    change (x.val + y.val) - ℓ (x.val + y.val) • w = (_ - _) + (_ - _)
    rw [map_add, add_smul]
    abel
  map_smul' k x := by
    apply Subtype.ext
    apply Subtype.ext
    change k • x.val - ℓ (k • x.val) • w = k • (x.val - ℓ x.val • w)
    simp [smul_sub, smul_smul]

/-- A nonzero shear makes projection along the transverse vector a bijection between
the unreduced fixed space and all tangent lifts. -/
lemma transverseProjection_bijective (h₀ : ℓ g = 0) (hg₀ : g ≠ 0)
    (hw : M w = w + c • g) (h₁ : ℓ w = 1) (hc : c ≠ 0) :
    Function.Bijective (transverseProjection M hℓ h₀ hw h₁) := by
  constructor
  · apply (LinearMap.ker_eq_bot.mp ·)
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have he : x.val = ℓ x.val • w :=
      sub_eq_zero.mp (congrArg (fun y => y.val.val) hx)
    have hD := x.property
    change M x.val - x.val = 0 at hD
    conv at hD => lhs; rw [he, map_smul, hw, smul_add, add_sub_cancel_left, smul_smul]
    have hz := (mul_eq_zero.mp ((smul_eq_zero.mp hD).resolve_right hg₀)).resolve_right hc
    apply Subtype.ext
    exact he.trans (by rw [hz, zero_smul]; rfl)
  · intro y
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp y.property
    have he : d • g = M y.val.val - y.val.val := congrArg Subtype.val hd
    let k := d / c
    have hk : k * c = d := div_mul_cancel₀ d hc
    let x := y.val.val - k • w
    have hx : M x = x := by
      dsimp [x]
      rw [map_sub, map_smul, hw, smul_add, smul_smul, hk, he]
      abel
    refine ⟨⟨x, sub_eq_zero.mpr hx⟩, Subtype.ext (Subtype.ext ?_)⟩
    change x - ℓ x • w = y.val.val
    have hm : ℓ x = -k := by simp [x, h₁, show ℓ y.val.val = 0 from y.val.property]
    rw [hm, neg_smul, sub_neg_eq_add]
    exact sub_add_cancel ..

/-- With nonzero shear, restriction to the constraint and quotient by the fixed line
together remove exactly one ordinary fixed direction. -/
lemma finrank_reduction_of_shear [FiniteDimensional K (LinearMap.ker (M - LinearMap.id))]
    (h₀ : ℓ g = 0) (hg₀ : g ≠ 0) (hw : M w = w + c • g) (h₁ : ℓ w = 1) (hc : c ≠ 0) :
    Module.finrank K (LinearMap.ker (quotientMap _ (tangent_fixed M hg hℓ h₀) - LinearMap.id)) + 1 =
      Module.finrank K (LinearMap.ker (M - LinearMap.id)) := by
  let T := tangentMap M hℓ
  let g' : LinearMap.ker ℓ := ⟨g, h₀⟩
  have ht : T g' = g' := tangent_fixed M hg hℓ h₀
  let e := LinearEquiv.ofBijective _ (transverseProjection_bijective M hℓ h₀ hg₀ hw h₁ hc)
  let : FiniteDimensional K (lifts T g') := e.finiteDimensional
  have hline : (⟨g', mem_lifts T ht⟩ : lifts T g') ≠ 0 :=
    fun h => hg₀ (congrArg (fun x => x.val.val) h)
  have hd := (K ∙ (⟨g', mem_lifts T ht⟩ : lifts T g')).finrank_quotient_add_finrank
  rw [(fixedClassEquiv T ht).finrank_eq, finrank_span_singleton hline] at hd
  exact hd.trans e.finrank_eq.symm

/-- Restricting to a conserved level amounts to imposing one scalar equation
on the original fixed space. -/
def fixedTangentEquiv :
    LinearMap.ker (tangentMap M hℓ - LinearMap.id) ≃ₗ[K]
      LinearMap.ker (ℓ.domRestrict (LinearMap.ker (M - LinearMap.id))) where
  toFun x := ⟨⟨x.val.val, congrArg Subtype.val x.property⟩, x.val.property⟩
  invFun x := ⟨⟨x.val.val, x.property⟩, Subtype.ext x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A transverse fixed vector lowers the fixed-space dimension by one on imposing the
constraint. The line quotient can then be calculated by `finrank_fixed_quotient`. -/
lemma finrank_tangent_of_fixed [FiniteDimensional K (LinearMap.ker (M - LinearMap.id))]
    (hw : M w = w) (h₁ : ℓ w = 1) :
    Module.finrank K (LinearMap.ker (tangentMap M hℓ - LinearMap.id)) + 1 =
      Module.finrank K (LinearMap.ker (M - LinearMap.id)) := by
  let f := ℓ.domRestrict (LinearMap.ker (M - LinearMap.id))
  have hr : LinearMap.range f = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    refine ⟨a • (⟨w, sub_eq_zero.mpr hw⟩ : LinearMap.ker (M - LinearMap.id)), ?_⟩
    change ℓ (a • w) = a
    simp [h₁]
  have hd := LinearMap.finrank_range_add_finrank_ker f
  rw [hr, finrank_top, Module.finrank_self] at hd
  rw [(fixedTangentEquiv M hℓ).finrank_eq, add_comm]
  exact hd

open Classical in
/-- When the transverse direction itself is fixed, two dimensions are lost unless
a generalized vector already maps onto the gauge direction within the tangent space. -/
lemma finrank_reduction_of_fixed [FiniteDimensional K (LinearMap.ker (M - LinearMap.id))]
    (h₀ : ℓ g = 0) (hg₀ : g ≠ 0) (hw : M w = w) (h₁ : ℓ w = 1) :
    let T := tangentMap M hℓ
    let g' : LinearMap.ker ℓ := ⟨g, h₀⟩
    let ht := tangent_fixed M hg hℓ h₀
    Module.finrank K (LinearMap.ker (quotientMap T ht - LinearMap.id)) + 2 =
      Module.finrank K (LinearMap.ker (M - LinearMap.id)) +
        (if g' ∈ LinearMap.range (T - LinearMap.id) then 1 else 0) := by
  classical
  let T := tangentMap M hℓ
  let g' : LinearMap.ker ℓ := ⟨g, h₀⟩
  have ht : T g' = g' := tangent_fixed M hg hℓ h₀
  let : FiniteDimensional K (LinearMap.ker (T - LinearMap.id)) :=
    (fixedTangentEquiv M hℓ).symm.finiteDimensional
  have hq := finrank_fixed_quotient T ht (show g' ≠ 0 from fun h => hg₀ (congrArg Subtype.val h))
  have hd := finrank_tangent_of_fixed M hℓ hw h₁
  change Module.finrank K (LinearMap.ker (quotientMap T ht - LinearMap.id)) + 2 =
    Module.finrank K (LinearMap.ker (M - LinearMap.id)) +
      (if g' ∈ LinearMap.range (T - LinearMap.id) then 1 else 0)
  change Module.finrank K (LinearMap.ker (T - LinearMap.id)) + 1 = _ at hd
  rw [show 2 = 1 + 1 by decide, ← Nat.add_assoc, hq, ← hd]
  omega

end LinearMap.FixedLine
