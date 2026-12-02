/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import Physlib.QuantumMechanics.Operators.SpectralTheory.KatoRellich

/-!
# Boundary triples and self-adjoint extensions

Self-adjoint boundary conditions on a boundary triple give self-adjoint extensions.

## i. Overview

Let `S` be densely defined and symmetric. A boundary triple for `S†` is a Hilbert space `G` with
linear maps `Γ₀, Γ₁ : dom S† → G` satisfying Green's identity
`⟪S† f, g⟫ - ⟪f, S† g⟫ = ⟪Γ₁ f, Γ₀ g⟫ - ⟪Γ₀ f, Γ₁ g⟫` and such that `(Γ₀, Γ₁)` is onto `G × G`.
Both boundary maps vanish on the domain of `S`.

For a symmetric `B` on `G`, the restriction of `S†` to `{f | Γ₁ f = B Γ₀ f}` is a
self-adjoint extension of `S`; so is the restriction to `{f | Γ₀ f = 0}`. Symmetry follows from
Green's identity, and maximality from the surjectivity of the boundary maps. Point interactions
are of this form, with `B` the coupling constant.

## ii. Key results

- `BoundaryTriple.boundary_eq_zero` : the boundary maps vanish on the domain of `S`.
- `BoundaryTriple.isSelfAdjoint_restrict` : **self-adjoint boundary conditions** give self-adjoint
  extensions.
- `BoundaryTriple.isSelfAdjoint_restrictKer` : the extension with `Γ₀ f = 0` is self-adjoint.

## iii. Table of contents

- A. Boundary triples
- B. Self-adjoint boundary conditions

## iv. References

* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Chapter 14.
* J. Behrndt, S. Hassi and H. de Snoo, *Boundary Value Problems, Weyl Functions, and
  Differential Operators*, Chapter 2.
-/

@[expose] public noncomputable section

open Complex
open scoped InnerProductSpace ComplexConjugate

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-! ## A. Boundary triples -/

/-- A boundary triple for the adjoint of a densely defined symmetric operator `S`. -/
structure BoundaryTriple (S : H →ₗ.[ℂ] H) (G : Type*) [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] where
  /-- The first boundary map. -/
  Γ₀ : S†.domain →ₗ[ℂ] G
  /-- The second boundary map. -/
  Γ₁ : S†.domain →ₗ[ℂ] G
  green : ∀ f g : S†.domain,
    ⟪S† f, (g : H)⟫_ℂ - ⟪(f : H), S† g⟫_ℂ = ⟪Γ₁ f, Γ₀ g⟫_ℂ - ⟪Γ₀ f, Γ₁ g⟫_ℂ
  surjective : ∀ φ ψ : G, ∃ f : S†.domain, Γ₀ f = φ ∧ Γ₁ f = ψ

namespace BoundaryTriple

variable {S : H →ₗ.[ℂ] H} (T : BoundaryTriple S G) (hS : S.IsSymmetric)
  (hdense : S.HasDenseDomain)

include hS hdense in
/-- The domain of `S` lies in the domain of `S†`. -/
lemma le_adjoint : S ≤ S† := (isSymmetric_def.mp hS).le_adjoint hdense

include hS hdense in
/-- **Boundary maps on the minimal domain.** Both boundary maps vanish on the domain of `S`. -/
lemma boundary_eq_zero (f : S.domain) :
    T.Γ₀ ⟨f, (le_adjoint hS hdense).1 f.2⟩ = 0 ∧ T.Γ₁ ⟨f, (le_adjoint hS hdense).1 f.2⟩ = 0 := by
  set F : S†.domain := ⟨f, (le_adjoint hS hdense).1 f.2⟩
  have hF : S† F = S f := ((le_adjoint hS hdense).2 (x := f) (y := F) rfl).symm
  have hzero : ∀ g : S†.domain, ⟪T.Γ₁ F, T.Γ₀ g⟫_ℂ - ⟪T.Γ₀ F, T.Γ₁ g⟫_ℂ = 0 := fun g => by
    have e : ⟪(g : H), S f⟫_ℂ = ⟪S† g, (f : H)⟫_ℂ := (adjoint_isFormalAdjoint hdense g f).symm
    rw [← T.green, hF, ← inner_conj_symm (S f) (g : H), e, inner_conj_symm]
    exact sub_self _
  constructor
  · obtain ⟨g, hg0, hg1⟩ := T.surjective 0 (T.Γ₀ F)
    have := hzero g
    rw [hg0, hg1, inner_zero_right, zero_sub, neg_eq_zero] at this
    exact inner_self_eq_zero.mp this
  · obtain ⟨g, hg0, hg1⟩ := T.surjective (T.Γ₁ F) 0
    have := hzero g
    rw [hg0, hg1, inner_zero_right, sub_zero] at this
    exact inner_self_eq_zero.mp this

/-! ## B. Self-adjoint boundary conditions -/

/-- The domain `{f ∈ dom S† | Γ₁ f = B Γ₀ f}` of the boundary condition `B`. -/
def conditionDomain (B : G →ₗ[ℂ] G) : Submodule ℂ H :=
  (LinearMap.ker (T.Γ₁ - B ∘ₗ T.Γ₀)).map (S†.domain.subtype)

/-- The restriction of `S†` to the boundary condition `Γ₁ f = B Γ₀ f`. -/
def restrict (B : G →ₗ[ℂ] G) : H →ₗ.[ℂ] H :=
  S†.domRestrict (T.conditionDomain B)

lemma mem_conditionDomain {B : G →ₗ[ℂ] G} {f : H} :
    f ∈ T.conditionDomain B ↔ ∃ hf : f ∈ S†.domain, T.Γ₁ ⟨f, hf⟩ = B (T.Γ₀ ⟨f, hf⟩) := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g.2, by simpa [sub_eq_zero] using hg⟩
  · rintro ⟨hf, h⟩
    exact ⟨⟨f, hf⟩, by simpa [sub_eq_zero] using h, rfl⟩

lemma mem_restrict_domain {B : G →ₗ[ℂ] G} {f : H} :
    f ∈ (T.restrict B).domain ↔ ∃ hf : f ∈ S†.domain, T.Γ₁ ⟨f, hf⟩ = B (T.Γ₀ ⟨f, hf⟩) := by
  rw [restrict, domRestrict_domain, Submodule.mem_inf, mem_conditionDomain]
  exact ⟨And.left, fun h => ⟨h, h.1⟩⟩

include hS hdense in
/-- `S` is contained in every boundary-condition restriction. -/
lemma le_restrict (B : G →ₗ[ℂ] G) : S ≤ T.restrict B := by
  refine ⟨fun f hf => ?_, fun f g hfg => ?_⟩
  · obtain ⟨h0, h1⟩ := T.boundary_eq_zero hS hdense ⟨f, hf⟩
    exact T.mem_restrict_domain.2
      ⟨(le_adjoint hS hdense).1 hf, h1.trans ((congrArg B h0).trans (_root_.map_zero B)).symm⟩
  · exact (le_adjoint hS hdense).2 (x := f) (y := ⟨g, (T.mem_restrict_domain.1 g.2).1⟩) hfg

include hS hdense in
/-- The adjoint of a boundary-condition restriction satisfies the same boundary condition. -/
lemma adjoint_restrict_le {B : G →ₗ[ℂ] G} (hB : B.IsSymmetric) :
    (T.restrict B)† ≤ T.restrict B := by
  set A := T.restrict B
  have hdA : A.HasDenseDomain := Dense.mono (T.le_restrict hS hdense B).1 hdense
  have hAS : A† ≤ S† := adjoint_antitone (Or.inl hdense) (T.le_restrict hS hdense B)
  have hcond : ∀ h : A†.domain, T.Γ₁ ⟨h, hAS.1 h.2⟩ = B (T.Γ₀ ⟨h, hAS.1 h.2⟩) := by
    intro h
    set h' : S†.domain := ⟨h, hAS.1 h.2⟩
    have hval : A† h = S† h' := hAS.2 rfl
    refine ext_inner_left ℂ fun φ => ?_
    -- test against an `f` with boundary values `(φ, B φ)`, which lies in the domain of `A`
    obtain ⟨f, hf0, hf1⟩ := T.surjective φ (B φ)
    have hfA : (f : H) ∈ A.domain := T.mem_restrict_domain.2 ⟨f.2, hf1.trans (congrArg B hf0).symm⟩
    have hadj := adjoint_isFormalAdjoint hdA h ⟨f, hfA⟩
    have e : ⟪(h' : H), S† f⟫_ℂ = ⟪S† h', (f : H)⟫_ℂ := by rw [← hval]; exact hadj.symm
    have hlhs : ⟪S† f, (h' : H)⟫_ℂ - ⟪(f : H), S† h'⟫_ℂ = 0 := by
      rw [← inner_conj_symm (S† f) (h' : H), e, inner_conj_symm, sub_self]
    have hg := T.green f h'
    rw [hlhs, hf0, hf1, hB] at hg
    exact (sub_eq_zero.mp hg.symm).symm
  refine ⟨fun h hh => T.mem_restrict_domain.2 ⟨hAS.1 hh, hcond ⟨h, hh⟩⟩, fun x y hxy => ?_⟩
  exact hAS.2 (y := ⟨y, (T.mem_restrict_domain.1 y.2).1⟩) hxy

include hS hdense in
/-- **Self-adjoint boundary conditions.** For a symmetric `B` on `G`, the restriction of `S†` to
`Γ₁ f = B Γ₀ f` is a self-adjoint extension of `S`. -/
theorem isSelfAdjoint_restrict {B : G →ₗ[ℂ] G} (hB : B.IsSymmetric) :
    IsSelfAdjoint (T.restrict B) := by
  have hdA : (T.restrict B).HasDenseDomain := Dense.mono (T.le_restrict hS hdense B).1 hdense
  have hsym : (T.restrict B).IsSymmetric := by
    intro f g
    obtain ⟨hf, hfB⟩ := T.mem_restrict_domain.1 f.2
    obtain ⟨hg, hgB⟩ := T.mem_restrict_domain.1 g.2
    have h := T.green ⟨f, hf⟩ ⟨g, hg⟩
    rw [hfB, hgB, hB, sub_self] at h
    exact sub_eq_zero.mp h
  rw [isSelfAdjoint_def]
  exact le_antisymm (T.adjoint_restrict_le hS hdense hB)
    ((isSymmetric_def.mp hsym).le_adjoint hdA)

/-- The boundary triple with the roles of the boundary maps exchanged, `(Γ₁, -Γ₀)`. -/
def swap : BoundaryTriple S G where
  Γ₀ := T.Γ₁
  Γ₁ := -T.Γ₀
  green f g := by
    rw [T.green, LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right]
    ring
  surjective φ ψ := by
    obtain ⟨f, h0, h1⟩ := T.surjective (-ψ) φ
    exact ⟨f, h1, by rw [LinearMap.neg_apply, h0, neg_neg]⟩

/-- The restriction of `S†` to `Γ₀ f = 0`. -/
def restrictKer : H →ₗ.[ℂ] H := T.swap.restrict 0

lemma mem_restrictKer_domain {f : H} :
    f ∈ T.restrictKer.domain ↔ ∃ hf : f ∈ S†.domain, T.Γ₀ ⟨f, hf⟩ = 0 := by
  rw [restrictKer, mem_restrict_domain]
  simp [swap]

include hS hdense in
/-- The restriction of `S†` to `Γ₀ f = 0` is a self-adjoint extension of `S`. -/
lemma isSelfAdjoint_restrictKer : IsSelfAdjoint T.restrictKer :=
  T.swap.isSelfAdjoint_restrict hS hdense (B := 0) fun x y => by simp

end BoundaryTriple

end LinearPMap
