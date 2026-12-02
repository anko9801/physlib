/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import Physlib.QuantumMechanics.Operators.SpectralTheory.KatoRellich
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Closed semibounded forms and their self-adjoint operators

A closed, densely defined, semibounded sesquilinear form is represented by a unique self-adjoint
operator.

## i. Overview

A semibounded form `s` on a subspace `D` of a Hilbert space `H` satisfies
`m ‖x‖² ≤ re s(x, x)` for a lower bound `m`. The energy inner product
`⟪x, y⟫ₛ = s(x, y) + (1 - m) ⟪x, y⟫` makes `D` a pre-Hilbert space whose norm dominates the
norm of `H`. The form is closed when `D` is complete for it.

For a closed, densely defined form, the operator `A` with graph
`{(u, f) | u ∈ D, s(x, u) = ⟪x, f⟫ for all x ∈ D}` is self-adjoint. By the Riesz representation
theorem on `(D, ⟪·,·⟫ₛ)` every `f ∈ H` is `(A + 1 - m) u` for some `u`; the domain of `A` is dense
because `⟪(A + 1 - m) u, u⟫ ≥ ‖u‖²`; and `A` is symmetric because `s` is Hermitian. It is the only
self-adjoint operator whose domain lies in `D` and which represents `s` there.

A Hermitian perturbation `q` with `|q(x, x)| ≤ a re s(x, x) + b ‖x‖²`, `a < 1`, leaves the form
semibounded with bound `(1 - a) m - b`, and its energy norm is equivalent to that of `s`, so the
perturbed form is closed whenever `s` is (the KLMN theorem). Its operator is then self-adjoint.

## ii. Key results

- `SemiboundedForm.FormDomain` carries the energy inner product.
- `SemiboundedForm.exists_energy_eq_inner` is the Riesz representation in the energy space.
- `SemiboundedForm.operator_isSelfAdjoint` : **the representation theorem**.
- `SemiboundedForm.form_eq_inner_operator` and `SemiboundedForm.eq_operator` give the
  representation and its uniqueness.
- `SemiboundedForm.perturb_isClosed` : **the KLMN theorem**.

## iii. Table of contents

- A. Semibounded forms and the energy space
- B. The represented operator
- C. Self-adjointness and uniqueness
- D. The KLMN theorem

## iv. References

* T. Kato, *Perturbation Theory for Linear Operators*, Theorem VI.2.1.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Theorem VIII.15.
-/

@[expose] public noncomputable section

open Complex
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ## A. Semibounded forms and the energy space -/

/-- A Hermitian sesquilinear form on a subspace of `H`, bounded below by `bound`. -/
structure SemiboundedForm (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The form domain. -/
  domain : Submodule ℂ H
  /-- The form, conjugate linear in the first and linear in the second argument. -/
  form : domain →ₗ⋆[ℂ] domain →ₗ[ℂ] ℂ
  conj_symm : ∀ x y, conj (form y x) = form x y
  /-- A lower bound of the form. -/
  bound : ℝ
  bound_le : ∀ x : domain, bound * ‖(x : H)‖ ^ 2 ≤ re (form x x)

namespace SemiboundedForm

variable (S : SemiboundedForm H)

/-- The energy inner product `s(x, y) + (1 - m) ⟪x, y⟫`. -/
def energy (x y : S.domain) : ℂ := S.form x y + ((1 - S.bound : ℝ) : ℂ) * ⟪(x : H), (y : H)⟫_ℂ

lemma re_energy_self (x : S.domain) : ‖(x : H)‖ ^ 2 ≤ re (S.energy x x) := by
  have h := S.bound_le x
  have hx : re ⟪(x : H), (x : H)⟫_ℂ = ‖(x : H)‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl
  simp only [energy, add_re, re_ofReal_mul]
  rw [hx]
  nlinarith

lemma conj_energy (x y : S.domain) : conj (S.energy y x) = S.energy x y := by
  simp only [energy, map_add, map_mul, conj_ofReal, inner_conj_symm, S.conj_symm]

/-- The form domain as a type carrying the energy inner product. -/
def FormDomain : Type _ := S.domain

instance : AddCommGroup S.FormDomain := inferInstanceAs (AddCommGroup S.domain)

instance : Module ℂ S.FormDomain := inferInstanceAs (Module ℂ S.domain)

/-- The identification of the energy space with the form domain. -/
def toDomain : S.FormDomain ≃ₗ[ℂ] S.domain := LinearEquiv.refl ℂ S.domain

/-- The energy inner product as an inner product space structure. -/
instance energyCore : InnerProductSpace.Core ℂ S.FormDomain where
  inner x y := S.energy (S.toDomain x) (S.toDomain y)
  conj_inner_symm x y := S.conj_energy _ _
  re_inner_nonneg x := (sq_nonneg _).trans (S.re_energy_self (S.toDomain x))
  add_left x y z := by
    simp only [energy, map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_left]
    ring
  smul_left x y r := by
    simp only [energy, map_smul, Submodule.coe_smul, inner_smul_left]
    simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
    ring
  definite x hx := by
    have h := S.re_energy_self (S.toDomain x)
    rw [show S.energy (S.toDomain x) (S.toDomain x) = 0 from hx, zero_re] at h
    have : ((S.toDomain x : S.domain) : H) = 0 := by
      have := le_antisymm h (sq_nonneg _)
      simpa using this
    exact S.toDomain.injective (Subtype.ext (by simpa using this))

instance : NormedAddCommGroup S.FormDomain :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := S.energyCore)

instance : InnerProductSpace ℂ S.FormDomain := InnerProductSpace.ofCore S.energyCore.toCore

lemma inner_formDomain (x y : S.FormDomain) :
    ⟪x, y⟫_ℂ = S.energy (S.toDomain x) (S.toDomain y) := rfl

/-- The energy norm dominates the norm of `H`. -/
lemma norm_le_norm_formDomain (x : S.FormDomain) : ‖((S.toDomain x : S.domain) : H)‖ ≤ ‖x‖ := by
  have h := S.re_energy_self (S.toDomain x)
  have hx : re ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl
  rw [← inner_formDomain, hx] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- A semibounded form is closed when its domain is complete for the energy norm. -/
def IsClosed : Prop := CompleteSpace S.FormDomain

/-- **Riesz representation in the energy space.** For a closed form every vector `f` of `H` is
represented in the energy inner product by some `u` in the form domain. -/
lemma exists_energy_eq_inner (hS : S.IsClosed) (f : H) :
    ∃ u : S.domain, ∀ x : S.domain, S.energy x u = ⟪(x : H), f⟫_ℂ := by
  have : CompleteSpace S.FormDomain := hS
  let ℓ : S.FormDomain →ₗ[ℂ] ℂ :=
    (innerₛₗ ℂ f).comp (S.domain.subtype.comp S.toDomain.toLinearMap)
  let ℓc : StrongDual ℂ S.FormDomain := ℓ.mkContinuous ‖f‖ fun y => by
    change ‖⟪f, ((S.toDomain y : S.domain) : H)⟫_ℂ‖ ≤ ‖f‖ * ‖y‖
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (S.norm_le_norm_formDomain y) (norm_nonneg _))
  refine ⟨S.toDomain ((InnerProductSpace.toDual ℂ S.FormDomain).symm ℓc), fun x => ?_⟩
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (E := S.FormDomain)
    (x := S.toDomain.symm x) (y := ℓc)
  rw [inner_formDomain] at h
  have h' := congrArg conj h
  rw [S.conj_energy] at h'
  change S.energy (S.toDomain (S.toDomain.symm x)) _ = conj ⟪f, (x : H)⟫_ℂ at h'
  rw [inner_conj_symm] at h'
  simpa using h'

/-! ## B. The represented operator -/

/-- The graph `{(u, f) | u ∈ D, s(x, u) = ⟪x, f⟫ for all x ∈ D}`. -/
def graph : Submodule ℂ (H × H) where
  carrier := {p | ∃ hp : p.1 ∈ S.domain, ∀ x : S.domain, S.form x ⟨p.1, hp⟩ = ⟪(x : H), p.2⟫_ℂ}
  zero_mem' := ⟨S.domain.zero_mem, fun x => by
    change S.form x 0 = _; simp⟩
  add_mem' := by
    intro p q ⟨hp, hf⟩ ⟨hq, hg⟩
    refine ⟨S.domain.add_mem hp hq, fun x => ?_⟩
    change S.form x (⟨p.1, hp⟩ + ⟨q.1, hq⟩) = ⟪(x : H), p.2 + q.2⟫_ℂ
    rw [map_add, hf, hg, inner_add_right]
  smul_mem' := by
    intro c p ⟨hp, hf⟩
    refine ⟨S.domain.smul_mem c hp, fun x => ?_⟩
    change S.form x (c • ⟨p.1, hp⟩) = ⟪(x : H), c • p.2⟫_ℂ
    rw [map_smul, hf, inner_smul_right, smul_eq_mul]

lemma mem_graph_iff {p : H × H} :
    p ∈ S.graph ↔ ∃ hp : p.1 ∈ S.domain, ∀ x : S.domain, S.form x ⟨p.1, hp⟩ = ⟪(x : H), p.2⟫_ℂ :=
  Iff.rfl

/-- On a dense form domain the graph is the graph of an operator. -/
lemma graph_snd_eq_zero [CompleteSpace H] (hD : Dense (S.domain : Set H)) :
    ∀ p ∈ S.graph, p.1 = 0 → p.2 = 0 := by
  intro p hp h0
  obtain ⟨hu, hf⟩ := (S.mem_graph_iff).1 hp
  have hx : ∀ x : S.domain, ⟪(x : H), p.2⟫_ℂ = 0 := fun x => by
    rw [← hf x]
    have : (⟨p.1, hu⟩ : S.domain) = 0 := Subtype.ext h0
    rw [this, map_zero]
  have hmem : p.2 ∈ (S.domain)ᗮ := (Submodule.mem_orthogonal _ _).mpr fun x hx' => hx ⟨x, hx'⟩
  have hbot : (S.domain)ᗮ = ⊥ :=
    Submodule.topologicalClosure_eq_top_iff.mp (Submodule.dense_iff_topologicalClosure_eq_top.mp hD)
  rw [hbot] at hmem
  exact (Submodule.mem_bot ℂ).mp hmem

/-- The operator represented by the form. -/
def operator : H →ₗ.[ℂ] H := S.graph.toLinearPMap

lemma mem_graph_operator [CompleteSpace H] (hD : Dense (S.domain : Set H)) (u : S.operator.domain) :
    ((u : H), S.operator u) ∈ S.graph :=
  S.graph.mem_graph_toLinearPMap (S.graph_snd_eq_zero hD) u

lemma operator_domain_le : S.operator.domain ≤ S.domain := by
  rintro _ ⟨p, hp, rfl⟩
  exact ((S.mem_graph_iff).1 hp).1

/-- **Representation.** `s(x, u) = ⟪x, A u⟫` for `x` in the form domain and `u` in the domain of
the operator. -/
lemma form_eq_inner_operator [CompleteSpace H] (hD : Dense (S.domain : Set H)) (x : S.domain)
    (u : S.operator.domain) :
    S.form x ⟨u, S.operator_domain_le u.2⟩ = ⟪(x : H), S.operator u⟫_ℂ := by
  obtain ⟨_, hf⟩ := (S.mem_graph_iff).1 (S.mem_graph_operator hD u)
  exact hf x

lemma mem_operator_domain_of_form {u : S.domain} {f : H}
    (h : ∀ x : S.domain, S.form x u = ⟪(x : H), f⟫_ℂ) :
    (u : H) ∈ S.operator.domain :=
  ⟨((u : H), f), (S.mem_graph_iff).2 ⟨u.2, h⟩, rfl⟩

lemma operator_apply_of_form [CompleteSpace H] (hD : Dense (S.domain : Set H)) {u : S.domain}
    {f : H} (h : ∀ x : S.domain, S.form x u = ⟪(x : H), f⟫_ℂ) (hu : (u : H) ∈ S.operator.domain) :
    S.operator ⟨u, hu⟩ = f := by
  have hg := S.graph_snd_eq_zero hD
  have h1 := S.mem_graph_operator hD ⟨u, hu⟩
  have h2 : ((u : H), f) ∈ S.graph := (S.mem_graph_iff).2 ⟨u.2, h⟩
  have := hg (((u : H), S.operator ⟨u, hu⟩) - ((u : H), f)) (S.graph.sub_mem h1 h2) (by simp)
  simpa [sub_eq_zero] using this

/-! ## C. Self-adjointness and uniqueness -/

variable [CompleteSpace H]

/-- `A + 1 - m` is onto for a closed form. -/
lemma operator_add_surjective (hS : S.IsClosed) (hD : Dense (S.domain : Set H)) (f : H) :
    ∃ u : S.operator.domain,
      S.operator u - ((S.bound - 1 : ℝ) : ℂ) • (u : H) = f := by
  obtain ⟨u, hu⟩ := S.exists_energy_eq_inner hS f
  have hform : ∀ x : S.domain,
      S.form x u = ⟪(x : H), f - ((1 - S.bound : ℝ) : ℂ) • (u : H)⟫_ℂ := fun x => by
    rw [inner_sub_right, inner_smul_right, ← hu x, energy]
    ring
  have hmem := S.mem_operator_domain_of_form hform
  refine ⟨⟨u, hmem⟩, ?_⟩
  rw [S.operator_apply_of_form hD hform hmem]
  push_cast
  simp only [sub_smul, one_smul]
  abel

/-- The represented operator is symmetric. -/
lemma operator_isSymmetric (hD : Dense (S.domain : Set H)) : S.operator.IsSymmetric := by
  intro u v
  have h1 := S.form_eq_inner_operator hD ⟨u, S.operator_domain_le u.2⟩ v
  have h2 := S.form_eq_inner_operator hD ⟨v, S.operator_domain_le v.2⟩ u
  rw [← inner_conj_symm, ← h2, S.conj_symm, h1]

/-- The represented operator has a dense domain. -/
lemma operator_hasDenseDomain (hS : S.IsClosed) (hD : Dense (S.domain : Set H)) :
    S.operator.HasDenseDomain := by
  rw [LinearPMap.HasDenseDomain, Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_orthogonal_eq_closure, Submodule.orthogonal_eq_top_iff]
  refine (Submodule.eq_bot_iff _).mpr fun h hh => ?_
  obtain ⟨w, hw⟩ := S.operator_add_surjective hS hD h
  have h0 : ⟪h, (w : H)⟫_ℂ = 0 := Submodule.inner_left_of_mem_orthogonal w.2 hh
  have hE := S.re_energy_self ⟨w, S.operator_domain_le w.2⟩
  have heq : S.energy ⟨w, S.operator_domain_le w.2⟩ ⟨w, S.operator_domain_le w.2⟩ =
      ⟪(w : H), h⟫_ℂ := by
    rw [energy, S.form_eq_inner_operator hD, ← hw, inner_sub_right, inner_smul_right]
    push_cast
    ring
  rw [heq, ← inner_conj_symm, h0, map_zero, zero_re] at hE
  have hw0 : (w : H) = 0 := by
    have := le_antisymm hE (sq_nonneg _); simpa using this
  have hw0' : w = 0 := Subtype.ext hw0
  rw [← hw, hw0', LinearPMap.map_zero]
  simp

/-- **Representation theorem.** The operator of a closed, densely defined, semibounded form is
self-adjoint. -/
theorem operator_isSelfAdjoint (hS : S.IsClosed) (hD : Dense (S.domain : Set H)) :
    IsSelfAdjoint S.operator := by
  have hz : (S.operator - (((S.bound - 1 : ℝ) : ℂ)) • 1).toFun.range = ⊤ :=
    (LinearPMap.range_sub_smul_eq_top_iff _).mpr (S.operator_add_surjective hS hD)
  refine (S.operator_isSymmetric hD).isSelfAdjoint_of_range_sub_eq_top
    (S.operator_hasDenseDomain hS hD) hz ?_
  rwa [conj_ofReal]

/-- **Uniqueness.** A self-adjoint operator whose domain lies in the form domain and which
represents the form there is the operator of the form. -/
lemma eq_operator (hS : S.IsClosed) (hD : Dense (S.domain : Set H)) {B : H →ₗ.[ℂ] H}
    (hB : IsSelfAdjoint B) (hle : B.domain ≤ S.domain)
    (hrep : ∀ (x : S.domain) (u : B.domain), S.form x ⟨u, hle u.2⟩ = ⟪(x : H), B u⟫_ℂ) :
    B = S.operator := by
  have hBA : B ≤ S.operator := by
    refine ⟨fun u hu => ?_, fun u v huv => ?_⟩
    · exact S.mem_operator_domain_of_form (u := ⟨u, hle hu⟩) (hrep · ⟨u, hu⟩)
    · obtain ⟨v, hv⟩ := v
      change (u : H) = v at huv
      subst huv
      exact (S.operator_apply_of_form hD (u := ⟨u, hle u.2⟩) (hrep · u) hv).symm
  have hA := S.operator_isSelfAdjoint hS hD
  have h1 := LinearPMap.adjoint_antitone (Or.inl (LinearPMap.IsSelfAdjoint.isUnbounded hB).1) hBA
  rw [LinearPMap.isSelfAdjoint_def.mp hA, LinearPMap.isSelfAdjoint_def.mp hB] at h1
  exact le_antisymm hBA h1

/-! ## D. The KLMN theorem -/

omit [CompleteSpace H] in
lemma norm_formDomain_sq (x : S.FormDomain) :
    ‖x‖ ^ 2 = re (S.energy (S.toDomain x) (S.toDomain x)) := by
  rw [← inner_formDomain, ← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl

omit [CompleteSpace H] in
/-- A Hermitian form `q` on the domain of `S`, bounded relative to `S` by
`|q(x, x)| ≤ a re s(x, x) + b ‖x‖²`. -/
structure RelBound (q : S.domain →ₗ⋆[ℂ] S.domain →ₗ[ℂ] ℂ) (a b : ℝ) : Prop where
  conj_symm : ∀ x y, conj (q y x) = q x y
  nonneg_a : 0 ≤ a
  lt_one : a < 1
  nonneg_b : 0 ≤ b
  bound : ∀ x, ‖q x x‖ ≤ a * re (S.form x x) + b * ‖(x : H)‖ ^ 2

variable {S} {q : S.domain →ₗ⋆[ℂ] S.domain →ₗ[ℂ] ℂ} {a b : ℝ}

omit [CompleteSpace H] in
/-- The perturbed form `s + q` on the domain of `s`, with lower bound `(1 - a) m - b`. -/
def perturb (hq : S.RelBound q a b) : SemiboundedForm H where
  domain := S.domain
  form := S.form + q
  conj_symm x y := by
    simp only [LinearMap.add_apply, map_add, S.conj_symm, hq.conj_symm]
  bound := (1 - a) * S.bound - b
  bound_le x := by
    have h1 := S.bound_le x
    have h2 := hq.bound x
    have h3 : -‖q x x‖ ≤ re (q x x) := by
      have := Complex.abs_re_le_norm (q x x); rw [abs_le] at this; linarith
    simp only [LinearMap.add_apply, add_re]
    have h4 := hq.lt_one
    have h5 : (1 - a) * (S.bound * ‖(x : H)‖ ^ 2) ≤ (1 - a) * re (S.form x x) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    nlinarith

omit [CompleteSpace H] in
lemma perturb_energy (hq : S.RelBound q a b) (x : S.domain) :
    re ((perturb hq).energy x x) = re (S.energy x x) + re (q x x) +
      (a * S.bound + b) * ‖(x : H)‖ ^ 2 := by
  have hx : re ⟪(x : H), (x : H)⟫_ℂ = ‖(x : H)‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl
  change re ((S.form x x + q x x) +
      ((1 - ((1 - a) * S.bound - b) : ℝ) : ℂ) * ⟪(x : H), (x : H)⟫_ℂ) =
    re (S.form x x + ((1 - S.bound : ℝ) : ℂ) * ⟪(x : H), (x : H)⟫_ℂ) + re (q x x) +
      (a * S.bound + b) * ‖(x : H)‖ ^ 2
  simp only [add_re, re_ofReal_mul, hx]
  ring

omit [CompleteSpace H] in
/-- The identification of the energy spaces of `s` and `s + q`. -/
def perturbEquiv (hq : S.RelBound q a b) : S.FormDomain ≃ₗ[ℂ] (perturb hq).FormDomain :=
  LinearEquiv.refl ℂ S.domain

omit [CompleteSpace H] in
/-- The two energy norms are equivalent: `(1 - a) ‖x‖ₛ² ≤ ‖x‖ₛ₊q² ≤ C ‖x‖ₛ²`. -/
lemma perturb_norm_sq_bounds (hq : S.RelBound q a b) (x : S.FormDomain) :
    (1 - a) * ‖x‖ ^ 2 ≤ ‖perturbEquiv hq x‖ ^ 2 ∧
      ‖perturbEquiv hq x‖ ^ 2 ≤ (1 + a + |2 * b - a + 2 * a * S.bound|) * ‖x‖ ^ 2 := by
  rw [norm_formDomain_sq, norm_formDomain_sq]
  change (1 - a) * re (S.energy (S.toDomain x) (S.toDomain x)) ≤
      re ((perturb hq).energy (S.toDomain x) (S.toDomain x)) ∧
    re ((perturb hq).energy (S.toDomain x) (S.toDomain x)) ≤
      (1 + a + |2 * b - a + 2 * a * S.bound|) * re (S.energy (S.toDomain x) (S.toDomain x))
  rw [perturb_energy]
  set y := S.toDomain x
  have hE := S.re_energy_self y
  have hdef : re (S.energy y y) = re (S.form y y) + (1 - S.bound) * ‖(y : H)‖ ^ 2 := by
    have hx : re ⟪(y : H), (y : H)⟫_ℂ = ‖(y : H)‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl
    simp only [energy, add_re, re_ofReal_mul, hx]
  have h2 := hq.bound y
  have h3 := Complex.abs_re_le_norm (q y y)
  rw [abs_le] at h3
  have ha := hq.nonneg_a
  have hb := hq.nonneg_b
  have hn := sq_nonneg ‖(y : H)‖
  have habs := le_abs_self (2 * b - a + 2 * a * S.bound)
  have habs' := neg_abs_le (2 * b - a + 2 * a * S.bound)
  have hadef : a * re (S.energy y y) = a * (re (S.form y y) + (1 - S.bound) * ‖(y : H)‖ ^ 2) := by
    rw [hdef]
  have hc := mul_le_mul_of_nonneg_right habs hn
  have hc' := mul_le_mul_of_nonneg_left hE (abs_nonneg (2 * b - a + 2 * a * S.bound))
  constructor
  · nlinarith
  · nlinarith

omit [CompleteSpace H] in
/-- **KLMN theorem.** A Hermitian perturbation that is form bounded relative to a closed
semibounded form with bound below one gives a closed semibounded form on the same domain. -/
theorem perturb_isClosed (hq : S.RelBound q a b) (hS : S.IsClosed) : (perturb hq).IsClosed := by
  set C := 1 + a + |2 * b - a + 2 * a * S.bound|
  have hC : 0 ≤ C := by have := hq.nonneg_a; positivity
  have ha1 : 0 < 1 - a := by linarith [hq.lt_one]
  have hlip : ∀ x, ‖perturbEquiv hq x‖ ≤ √C * ‖x‖ := fun x => by
    have h := (perturb_norm_sq_bounds hq x).2
    rw [← Real.sqrt_sq (norm_nonneg (perturbEquiv hq x)), ← Real.sqrt_sq (norm_nonneg x),
      ← Real.sqrt_mul hC]
    exact Real.sqrt_le_sqrt h
  have hanti : ∀ x, ‖x‖ ≤ (⟨√(1 / (1 - a)), Real.sqrt_nonneg _⟩ : NNReal) * ‖perturbEquiv hq x‖ :=
    fun x => by
    have h := (perturb_norm_sq_bounds hq x).1
    change ‖x‖ ≤ √(1 / (1 - a)) * ‖perturbEquiv hq x‖
    rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq (norm_nonneg (perturbEquiv hq x)),
      ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ ha1]
    linarith
  have hue : IsUniformEmbedding (perturbEquiv hq).toEquiv :=
    (AddMonoidHomClass.antilipschitz_of_bound (perturbEquiv hq) hanti).isUniformEmbedding
      (AddMonoidHomClass.lipschitz_of_bound (perturbEquiv hq) _ hlip).uniformContinuous
  exact (completeSpace_congr hue).mp hS

end SemiboundedForm
