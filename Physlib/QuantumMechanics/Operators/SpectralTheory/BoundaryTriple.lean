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

For non-real `z`, `Γ₀` is a bijection from the solutions of `S† f = z f` onto `G`. Its inverse is
the `γ`-field `γ(z)`, and `M(z) = Γ₁ γ(z)` is the Weyl function. Krein's formula expresses the
resolvent of the extension with boundary condition `B` through that of the extension with
`Γ₀ f = 0`, the `γ`-field, and `(B - M(z))⁻¹`.

## ii. Key results

- `BoundaryTriple.boundary_eq_zero` : the boundary maps vanish on the domain of `S`.
- `BoundaryTriple.isSelfAdjoint_restrict` : **self-adjoint boundary conditions** give self-adjoint
  extensions.
- `BoundaryTriple.isSelfAdjoint_restrictKer` : the extension with `Γ₀ f = 0` is self-adjoint.
- `BoundaryTriple.inner_weyl_sub` : the Weyl function identity.
- `BoundaryTriple.sub_weyl_injective`, `BoundaryTriple.sub_weyl_surjective` : `B - M(z)` is
  invertible for symmetric `B`.
- `BoundaryTriple.krein` : **Krein's resolvent formula**.

## iii. Table of contents

- A. Boundary triples
- B. Self-adjoint boundary conditions
- C. The Weyl function and Krein's formula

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

/-- The solutions of `S† f = z f` in the domain of the adjoint. -/
def adjointEigen (S : H →ₗ.[ℂ] H) (z : ℂ) : Submodule ℂ S†.domain :=
  LinearMap.ker (S†.toFun - z • S†.domain.subtype)

lemma mem_adjointEigen {S : H →ₗ.[ℂ] H} {z : ℂ} {f : S†.domain} :
    f ∈ S.adjointEigen z ↔ S† f = z • (f : H) := by
  simp [adjointEigen, sub_eq_zero]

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

/-! ## C. The Weyl function and Krein's formula -/

/-- Green's identity on solutions of `S† f = w f` and `S† g = z g`. -/
lemma green_adjointEigen {w z : ℂ} {f g : S†.domain} (hf : f ∈ S.adjointEigen w)
    (hg : g ∈ S.adjointEigen z) :
    (conj w - z) * ⟪(f : H), (g : H)⟫_ℂ = ⟪T.Γ₁ f, T.Γ₀ g⟫_ℂ - ⟪T.Γ₀ f, T.Γ₁ g⟫_ℂ := by
  rw [← T.green, mem_adjointEigen.1 hf, mem_adjointEigen.1 hg, inner_smul_left, inner_smul_right]
  ring

/-- A solution of `S† f = z f`, `z` non-real, on which the boundary form vanishes is zero. -/
lemma eq_zero_of_mem_adjointEigen {z : ℂ} (hz : z.im ≠ 0) {f : S†.domain}
    (hf : f ∈ S.adjointEigen z) (h : ⟪T.Γ₁ f, T.Γ₀ f⟫_ℂ = ⟪T.Γ₀ f, T.Γ₁ f⟫_ℂ) : f = 0 := by
  have h' := T.green_adjointEigen hf hf
  rw [h, sub_self] at h'
  have hc : conj z - z ≠ 0 := by
    rw [sub_ne_zero, Ne, Complex.conj_eq_iff_im]
    exact hz
  exact Subtype.ext (inner_self_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hc))

include hS hdense in
/-- For non-real `z`, every boundary value is `Γ₀ f` for a solution of `S† f = z f`. -/
lemma exists_adjointEigen {z : ℂ} (hz : z.im ≠ 0) (φ : G) :
    ∃ f ∈ S.adjointEigen z, T.Γ₀ f = φ := by
  obtain ⟨g, hg0, -⟩ := T.surjective φ 0
  -- subtract the solution of `(A₀ - z) x = (S† - z) g` with `Γ₀ x = 0`
  obtain ⟨x, hx⟩ := (range_sub_smul_eq_top_iff z).1 (LinearMap.range_eq_top.mpr
    (IsSelfAdjoint.sub_smul_surjective (T.isSelfAdjoint_restrictKer hS hdense) hz))
    (S† g - z • (g : H))
  obtain ⟨hx', hx0⟩ := T.mem_restrictKer_domain.1 x.2
  change S† ⟨x, hx'⟩ - z • (x : H) = _ at hx
  refine ⟨g - ⟨x, hx'⟩, mem_adjointEigen.2 ?_, by rw [_root_.map_sub, hg0, hx0, sub_zero]⟩
  rw [LinearPMap.map_sub, Submodule.coe_sub, smul_sub]
  linear_combination (norm := module) -hx

/-- `Γ₀` on the solutions of `S† f = z f`, a bijection onto `G` for non-real `z`. -/
def gammaEquiv {z : ℂ} (hz : z.im ≠ 0) : S.adjointEigen z ≃ₗ[ℂ] G :=
  LinearEquiv.ofBijective (T.Γ₀ ∘ₗ (S.adjointEigen z).subtype)
    ⟨(injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext <|
      T.eq_zero_of_mem_adjointEigen hz f.2 (by
        rw [show T.Γ₀ f = 0 from hf, inner_zero_left, inner_zero_right]),
    fun φ => by
      obtain ⟨f, hf, h⟩ := T.exists_adjointEigen hS hdense hz φ
      exact ⟨⟨f, hf⟩, h⟩⟩

/-- The `γ`-field: the solution of `S† f = z f` with boundary value `Γ₀ f = φ`. -/
def gamma {z : ℂ} (hz : z.im ≠ 0) : G →ₗ[ℂ] S†.domain :=
  (S.adjointEigen z).subtype ∘ₗ (T.gammaEquiv hS hdense hz).symm.toLinearMap

/-- The Weyl function `M(z) = Γ₁ γ(z)`. -/
def weyl {z : ℂ} (hz : z.im ≠ 0) : G →ₗ[ℂ] G := T.Γ₁ ∘ₗ T.gamma hS hdense hz

variable {z : ℂ} (hz : z.im ≠ 0)

lemma gamma_mem (φ : G) : T.gamma hS hdense hz φ ∈ S.adjointEigen z :=
  ((T.gammaEquiv hS hdense hz).symm φ).2

lemma Γ₀_gamma (φ : G) : T.Γ₀ (T.gamma hS hdense hz φ) = φ :=
  (T.gammaEquiv hS hdense hz).apply_symm_apply φ

lemma weyl_apply (φ : G) : T.weyl hS hdense hz φ = T.Γ₁ (T.gamma hS hdense hz φ) := rfl

/-- The Weyl function identity `M(w)* - M(z) = (w̄ - z) γ(w)* γ(z)`. -/
lemma inner_weyl_sub {w : ℂ} (hw : w.im ≠ 0) (φ ψ : G) :
    ⟪T.weyl hS hdense hw φ, ψ⟫_ℂ - ⟪φ, T.weyl hS hdense hz ψ⟫_ℂ =
      (conj w - z) * ⟪(T.gamma hS hdense hw φ : H), T.gamma hS hdense hz ψ⟫_ℂ := by
  rw [T.green_adjointEigen (T.gamma_mem hS hdense hw φ) (T.gamma_mem hS hdense hz ψ),
    T.Γ₀_gamma hS hdense hw, T.Γ₀_gamma hS hdense hz]
  rfl

/-- The Weyl function satisfies `M(z̄)* = M(z)`. -/
lemma inner_weyl_conj (hz' : (conj z).im ≠ 0) (φ ψ : G) :
    ⟪T.weyl hS hdense hz' φ, ψ⟫_ℂ = ⟪φ, T.weyl hS hdense hz ψ⟫_ℂ := by
  have h := T.inner_weyl_sub hS hdense hz hz' φ ψ
  rwa [conj_conj, sub_self, zero_mul, sub_eq_zero] at h

/-- The adjoint of the `γ`-field: `γ(z̄)* (S† - z) f = Γ₁ f - M(z̄)* Γ₀ f`. -/
lemma inner_gamma_conj (hz' : (conj z).im ≠ 0) (φ : G) (f : S†.domain) :
    ⟪(T.gamma hS hdense hz' φ : H), S† f - z • (f : H)⟫_ℂ =
      ⟪φ, T.Γ₁ f⟫_ℂ - ⟪T.weyl hS hdense hz' φ, T.Γ₀ f⟫_ℂ := by
  have hg := T.green (T.gamma hS hdense hz' φ) f
  rw [mem_adjointEigen.1 (T.gamma_mem hS hdense hz' φ), T.Γ₀_gamma hS hdense hz',
    inner_smul_left, conj_conj] at hg
  rw [inner_sub_right, inner_smul_right, weyl_apply]
  linear_combination -hg

/-- For symmetric `B` and non-real `z`, `B - M(z)` is injective. -/
lemma sub_weyl_injective {B : G →ₗ[ℂ] G} (hB : B.IsSymmetric) :
    Function.Injective (B - T.weyl hS hdense hz) := by
  refine (injective_iff_map_eq_zero _).2 fun φ hφ => ?_
  rw [LinearMap.sub_apply, sub_eq_zero] at hφ
  have h1 : T.Γ₁ (T.gamma hS hdense hz φ) = B (T.Γ₀ (T.gamma hS hdense hz φ)) := by
    rw [T.Γ₀_gamma hS hdense hz]
    exact hφ.symm
  have hf0 := T.eq_zero_of_mem_adjointEigen hz (T.gamma_mem hS hdense hz φ) (by rw [h1, hB])
  rw [← T.Γ₀_gamma hS hdense hz φ, hf0, _root_.map_zero]

/-- For symmetric `B` and non-real `z`, `B - M(z)` is surjective. -/
lemma sub_weyl_surjective {B : G →ₗ[ℂ] G} (hB : B.IsSymmetric) :
    Function.Surjective (B - T.weyl hS hdense hz) := by
  intro ψ
  obtain ⟨k, hk0, hk1⟩ := T.surjective 0 ψ
  -- solve `(A_B - z) u = (S† - z) k`; then `u - k = γ(z) Γ₀ u`
  obtain ⟨u, hu⟩ := (range_sub_smul_eq_top_iff z).1 (LinearMap.range_eq_top.mpr
    (IsSelfAdjoint.sub_smul_surjective (T.isSelfAdjoint_restrict hS hdense hB) hz))
    (S† k - z • (k : H))
  obtain ⟨hu', huB⟩ := T.mem_restrict_domain.1 u.2
  set u' : S†.domain := ⟨u, hu'⟩
  change S† u' - z • (u' : H) = _ at hu
  have hmem : u' - k ∈ S.adjointEigen z := mem_adjointEigen.2 (by
    rw [LinearPMap.map_sub, Submodule.coe_sub, smul_sub]
    linear_combination (norm := module) hu)
  have hγ : T.gamma hS hdense hz (T.Γ₀ u') = u' - k := by
    have h : T.gammaEquiv hS hdense hz ⟨u' - k, hmem⟩ = T.Γ₀ u' := by
      change T.Γ₀ (u' - k) = _
      rw [_root_.map_sub, hk0, sub_zero]
    change ((T.gammaEquiv hS hdense hz).symm (T.Γ₀ u') : S†.domain) = u' - k
    rw [← h, LinearEquiv.symm_apply_apply]
  refine ⟨T.Γ₀ u', ?_⟩
  rw [LinearMap.sub_apply, weyl_apply, hγ, _root_.map_sub, hk1, ← huB]
  abel

/-- **Krein's resolvent formula.** Let `B` be symmetric and `z` non-real. If `f₀` solves
`(A₀ - z) f₀ = g` for the extension `A₀` with `Γ₀ f₀ = 0`, and `(B - M(z)) φ = Γ₁ f₀`, then
`f₀ + γ(z) φ` solves `(A_B - z) f = g`. Since `Γ₁ f₀ = γ(z̄)* g` (`inner_gamma_conj`), this is
`(A_B - z)⁻¹ = (A₀ - z)⁻¹ + γ(z) (B - M(z))⁻¹ γ(z̄)*`. -/
theorem krein {B : G →ₗ[ℂ] G} {g : H} {f₀ : S†.domain} (h0 : T.Γ₀ f₀ = 0)
    (hf₀ : S† f₀ - z • (f₀ : H) = g) {φ : G} (hφ : B φ - T.weyl hS hdense hz φ = T.Γ₁ f₀) :
    ∃ hf : ((f₀ + T.gamma hS hdense hz φ : S†.domain) : H) ∈ (T.restrict B).domain,
      T.restrict B ⟨_, hf⟩ - z • ((f₀ + T.gamma hS hdense hz φ : S†.domain) : H) = g := by
  let f := f₀ + T.gamma hS hdense hz φ
  refine ⟨T.mem_restrict_domain.2 ⟨f.2, ?_⟩, ?_⟩
  · change T.Γ₁ f = B (T.Γ₀ f)
    rw [_root_.map_add, _root_.map_add, h0, T.Γ₀_gamma hS hdense hz, zero_add,
      ← T.weyl_apply hS hdense hz, ← hφ, sub_add_cancel]
  · change S† f - z • (f : H) = g
    rw [show f = f₀ + T.gamma hS hdense hz φ from rfl, LinearPMap.map_add, Submodule.coe_add,
      mem_adjointEigen.1 (T.gamma_mem hS hdense hz φ),
      ← hf₀, smul_add]
    abel

end BoundaryTriple

end LinearPMap
