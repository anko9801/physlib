/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.BBGKY
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.HartreeProduct
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.Ring

/-!
# One-body operators on the `N`-particle space

A one-particle matrix acting on a chosen particle gives a star algebra homomorphism.

## i. Overview

The one-particle space has a finite basis `ι`, and an `N`-particle amplitude is a function
of the configuration `x : Fin N → ι`. A matrix `A` on `ι` acts on particle `j` by
`(A_j Ψ)(x) = Σ_w A(x_j, w) Ψ(x[j ↦ w])`. The map `A ↦ A_j` preserves products, sums, the
identity and the adjoint, so it is a star algebra homomorphism `oneBodyHom j`.
Operators on different particles commute, and so do a multiplication operator and a
one-body operator on a particle that it does not depend on.

The mean-field identity `p_j V_{0j} p_j = m_0 p_j` holds for the projection `p_j` of particle
`j` on an orbital `φ`. Here `V_{0j}` is the multiplication by `V(x_0, x_j)` and `m_0` is the
multiplication by the Hartree potential `Σ_u V(x_0, u) |φ(u)|²`.

A permutation `σ` of the particles relabels configurations. It maps `A_j` to `A_{σ j}` and
leaves the expectation value of every matrix in an exchange-symmetric state unchanged.

## ii. Key results

- `ManyBodyOperators.oneBodyHom` is the star algebra homomorphism `A ↦ A_j`.
- `ManyBodyOperators.commute_oneBody` shows that different particles commute.
- `ManyBodyOperators.oneBody_mul_diagonal_mul_oneBody` is the mean-field identity.
- `ManyBodyOperators.expect_reindex` is the invariance of expectation values under
  relabeling.

## iii. Table of contents

- A. One-body operators
- B. Commutation
- C. The mean-field identity
- D. Relabeling particles

## iv. References

- P. Pickl, *A simple derivation of mean field limits for quantum systems*,
  Lett. Math. Phys. 97, 151–164 (2011), https://doi.org/10.1007/s11005-011-0470-4.
-/

@[expose] public noncomputable section

namespace ColdAtoms.ManyBodyOperators

open Finset Matrix ColdAtoms.BBGKY ColdAtoms.HartreeProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-!
## A. One-body operators
-/

/-- The matrix `A` acting on particle `j` and the identity on the other particles. -/
def oneBody (j : Fin N) (A : Matrix ι ι ℂ) : Matrix (Fin N → ι) (Fin N → ι) ℂ :=
  Matrix.of fun x y => if ∀ l, l ≠ j → x l = y l then A (x j) (y j) else 0

omit [Fintype ι] [DecidableEq ι] in
lemma update_eq_iff (x y : Fin N → ι) (j : Fin N) (w : ι) :
    (∀ l, l ≠ j → Function.update x j w l = y l) ↔ ∀ l, l ≠ j → x l = y l :=
  forall_congr' fun l => imp_congr_right fun hl => by rw [Function.update_of_ne hl]

/-- Summing over configurations that differ from `x` only at particle `j`. -/
lemma sum_ite_eq_sum_update (x : Fin N → ι) (j : Fin N) (F : (Fin N → ι) → ℂ) :
    ∑ y, (if ∀ l, l ≠ j → x l = y l then F y else 0) = ∑ w, F (Function.update x j w) := by
  rw [Finset.sum_ite, sum_const_zero, add_zero]
  symm
  refine sum_nbij' (fun w => Function.update x j w) (fun y => y j) ?_ ?_ ?_ ?_ ?_
  · intro w _
    simp only [mem_filter, mem_univ, true_and]
    intro l hl
    rw [Function.update_of_ne hl]
  · simp
  · simp
  · intro y hy
    have hy' := (mem_filter.mp hy).2
    funext l
    by_cases hl : l = j
    · subst hl; simp
    · rw [Function.update_of_ne hl, hy' l hl]
  · simp

lemma oneBody_mul_apply (j : Fin N) (A : Matrix ι ι ℂ) (M : Matrix (Fin N → ι) (Fin N → ι) ℂ)
    (x y : Fin N → ι) : (oneBody j A * M) x y = ∑ w, A (x j) w * M (Function.update x j w) y := by
  rw [Matrix.mul_apply]
  simp only [oneBody, of_apply, ite_mul, zero_mul]
  rw [sum_ite_eq_sum_update x j (fun z => A (x j) (z j) * M z y)]
  simp

lemma oneBody_mul (j : Fin N) (A B : Matrix ι ι ℂ) :
    oneBody j A * oneBody j B = oneBody j (A * B) := by
  ext x y
  rw [oneBody_mul_apply]
  simp only [oneBody, of_apply, update_eq_iff, Function.update_self]
  split_ifs <;> simp [Matrix.mul_apply]

omit [Fintype ι] in
lemma oneBody_one (j : Fin N) : oneBody j (1 : Matrix ι ι ℂ) = 1 := by
  ext x y
  simp only [oneBody, of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ite_false]
    split_ifs with h h'
    · exact absurd (funext fun l => by
        by_cases hl : l = j
        · subst hl; exact h'
        · exact h l hl) hxy
    · rfl
    · rfl

omit [Fintype ι] in
lemma oneBody_add (j : Fin N) (A B : Matrix ι ι ℂ) :
    oneBody j (A + B) = oneBody j A + oneBody j B := by
  ext x y
  simp only [oneBody, of_apply, Matrix.add_apply]
  split_ifs <;> simp

omit [Fintype ι] in
lemma oneBody_smul (j : Fin N) (c : ℂ) (A : Matrix ι ι ℂ) :
    oneBody j (c • A) = c • oneBody j A := by
  ext x y
  simp only [oneBody, of_apply, Matrix.smul_apply]
  split_ifs <;> simp

omit [Fintype ι] in
lemma oneBody_conjTranspose (j : Fin N) (A : Matrix ι ι ℂ) :
    (oneBody j A)ᴴ = oneBody j Aᴴ := by
  ext x y
  simp only [conjTranspose_apply, oneBody, of_apply]
  have hc : (∀ l, l ≠ j → y l = x l) ↔ ∀ l, l ≠ j → x l = y l :=
    forall_congr' fun l => imp_congr_right fun _ => eq_comm
  simp only [hc, apply_ite star, star_zero]

/-- The action on particle `j` as a star algebra homomorphism. -/
def oneBodyHom (j : Fin N) : Matrix ι ι ℂ →⋆ₐ[ℂ] Matrix (Fin N → ι) (Fin N → ι) ℂ where
  toFun := oneBody j
  map_one' := oneBody_one j
  map_mul' A B := (oneBody_mul j A B).symm
  map_zero' := by ext; simp [oneBody]
  map_add' := oneBody_add j
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, oneBody_smul, oneBody_one]
  map_star' A := (oneBody_conjTranspose j A).symm

@[simp]
lemma oneBodyHom_apply (j : Fin N) (A : Matrix ι ι ℂ) : oneBodyHom j A = oneBody j A := rfl

omit [Fintype ι] in
/-- The free Hamiltonian is the sum of the one-body operators. -/
lemma freeHamiltonian_eq_sum (h : Matrix ι ι ℂ) (N : ℕ) :
    freeHamiltonian h N = ∑ j, oneBody j h := by
  ext x y
  simp [freeHamiltonian, oneBody, Matrix.sum_apply]

/-!
## B. Commutation
-/

lemma oneBody_mul_oneBody_apply {j k : Fin N} (hjk : j ≠ k) (A B : Matrix ι ι ℂ)
    (x y : Fin N → ι) : (oneBody j A * oneBody k B) x y =
      if ∀ l, l ≠ j → l ≠ k → x l = y l then A (x j) (y j) * B (x k) (y k) else 0 := by
  rw [oneBody_mul_apply]
  have hcond : ∀ w, (∀ l, l ≠ k → Function.update x j w l = y l) ↔
      (w = y j ∧ ∀ l, l ≠ j → l ≠ k → x l = y l) := fun w => by
    constructor
    · intro h
      refine ⟨by simpa using h j hjk, fun l hlj hlk => ?_⟩
      simpa [Function.update_of_ne hlj] using h l hlk
    · rintro ⟨rfl, h⟩ l hlk
      by_cases hlj : l = j
      · subst hlj; simp
      · rw [Function.update_of_ne hlj]; exact h l hlj hlk
  simp only [oneBody, of_apply, Function.update_of_ne hjk.symm]
  by_cases hC : ∀ l, l ≠ j → l ≠ k → x l = y l
  · rw [ite_eq_left hC, Finset.sum_eq_single (y j)]
    · rw [ite_eq_left ((hcond (y j)).2 ⟨rfl, hC⟩)]
    · intro w _ hw
      rw [ite_eq_right fun h => hw ((hcond w).1 h).1, mul_zero]
    · simp
  · rw [ite_eq_right hC]
    refine sum_eq_zero fun w _ => ?_
    rw [ite_eq_right fun h => hC ((hcond w).1 h).2, mul_zero]

lemma commute_oneBody {j k : Fin N} (hjk : j ≠ k) (A B : Matrix ι ι ℂ) :
    Commute (oneBody j A) (oneBody k B) := by
  ext x y
  rw [oneBody_mul_oneBody_apply hjk, oneBody_mul_oneBody_apply hjk.symm]
  have hc : (∀ l, l ≠ k → l ≠ j → x l = y l) ↔ ∀ l, l ≠ j → l ≠ k → x l = y l :=
    ⟨fun h l h1 h2 => h l h2 h1, fun h l h1 h2 => h l h2 h1⟩
  by_cases h1 : ∀ l, l ≠ j → l ≠ k → x l = y l
  · rw [ite_eq_left h1, ite_eq_left (hc.2 h1), mul_comm]
  · rw [ite_eq_right h1, ite_eq_right (mt hc.1 h1)]

/-- A multiplication operator that does not depend on particle `k` commutes with every
operator on particle `k`. -/
lemma commute_diagonal_oneBody {k : Fin N} {f : (Fin N → ι) → ℂ}
    (hf : ∀ x w, f (Function.update x k w) = f x) (A : Matrix ι ι ℂ) :
    Commute (diagonal f) (oneBody k A) := by
  ext x y
  simp only [diagonal_mul, mul_diagonal, oneBody, of_apply]
  split_ifs with h
  · have hy : y = Function.update x k (y k) := funext fun l => by
      by_cases hl : l = k
      · subst hl; simp
      · rw [Function.update_of_ne hl, h l hl]
    rw [hy, hf, mul_comm]
  · simp

omit [Fintype ι] in
/-- A one-body operator on particle `0` acting through a function of `x 0` only. -/
lemma oneBody_diagonal (j : Fin N) (f : ι → ℂ) :
    oneBody j (diagonal f) = diagonal fun x => f (x j) := by
  ext x y
  simp only [oneBody, of_apply, diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ite_false]
    split_ifs with h h'
    · exact absurd (funext fun l => by
        by_cases hl : l = j
        · subst hl; exact h'
        · exact h l hl) hxy
    · rfl
    · rfl

/-!
## C. The mean-field identity
-/

/-- **The mean-field identity.** Projecting particle `j ≠ 0` on the orbital `φ` replaces
the pair interaction `V(x₀, xⱼ)` by the Hartree potential of particle `0`. -/
lemma oneBody_mul_diagonal_mul_oneBody [NeZero N] (V : ι → ι → ℝ) (φ : ι → ℂ) {j : Fin N}
    (hj : j ≠ 0) :
    oneBody j (rankOne φ) * diagonal (fun x => (V (x 0) (x j) : ℂ)) * oneBody j (rankOne φ) =
      diagonal (fun x => (meanField V φ (x 0) : ℂ)) * oneBody j (rankOne φ) := by
  ext x y
  rw [mul_assoc, oneBody_mul_apply]
  simp only [diagonal_mul, oneBody, of_apply, update_eq_iff, Function.update_self,
    Function.update_of_ne hj.symm]
  split_ifs with h
  · simp only [rankOne, of_apply, meanField]
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w _
    rw [← Complex.mul_conj]
    simp only [Complex.star_def]
    ring
  · simp

/-!
## D. Relabeling particles
-/

/-- Relabeling the particles of a configuration by `σ`. -/
def permCfg (σ : Equiv.Perm (Fin N)) : (Fin N → ι) ≃ (Fin N → ι) :=
  Equiv.arrowCongr σ (Equiv.refl ι)

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma permCfg_symm_apply (σ : Equiv.Perm (Fin N)) (x : Fin N → ι) (l : Fin N) :
    (permCfg σ).symm x l = x (σ l) := rfl

/-- The relabeling of a matrix on `N`-particle configurations. -/
def reindexCfg (σ : Equiv.Perm (Fin N)) :
    Matrix (Fin N → ι) (Fin N → ι) ℂ ≃ₐ[ℂ] Matrix (Fin N → ι) (Fin N → ι) ℂ :=
  reindexAlgEquiv ℂ ℂ (permCfg σ)

lemma reindexCfg_apply (σ : Equiv.Perm (Fin N)) (M : Matrix (Fin N → ι) (Fin N → ι) ℂ)
    (x y : Fin N → ι) : reindexCfg σ M x y = M ((permCfg σ).symm x) ((permCfg σ).symm y) := by
  simp [reindexCfg]

/-- Relabeling moves a one-body operator to the relabeled particle. -/
lemma reindexCfg_oneBody (σ : Equiv.Perm (Fin N)) (j : Fin N) (A : Matrix ι ι ℂ) :
    reindexCfg σ (oneBody j A) = oneBody (σ j) A := by
  ext x y
  simp only [reindexCfg_apply, oneBody, of_apply, permCfg_symm_apply]
  have hc : (∀ l, l ≠ j → x (σ l) = y (σ l)) ↔ ∀ l, l ≠ σ j → x l = y l :=
    ⟨fun h l hl => by simpa using h (σ.symm l) (by rintro rfl; simp at hl),
      fun h l hl => h (σ l) (σ.injective.ne hl)⟩
  simp only [hc]

lemma reindexCfg_diagonal (σ : Equiv.Perm (Fin N)) (f : (Fin N → ι) → ℂ) :
    reindexCfg σ (diagonal f) = diagonal fun x => f ((permCfg σ).symm x) := by
  ext x y
  simp only [reindexCfg_apply, diagonal_apply, EmbeddingLike.apply_eq_iff_eq]

/-- An amplitude is exchange symmetric if relabeling the particles does not change it. -/
def IsExchangeSymmetric (Ψ : (Fin N → ι) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) x, Ψ ((permCfg σ).symm x) = Ψ x

/-- Relabeling does not change an expectation value in an exchange-symmetric state. -/
lemma expect_reindex {Ψ : (Fin N → ι) → ℂ} (hΨ : IsExchangeSymmetric Ψ)
    (σ : Equiv.Perm (Fin N)) (M : Matrix (Fin N → ι) (Fin N → ι) ℂ) :
    reindexCfg σ M *ᵥ Ψ ⬝ᵥ star Ψ = M *ᵥ Ψ ⬝ᵥ star Ψ := by
  set e := (permCfg (ι := ι) σ).symm
  have hΨ' : ∀ x, Ψ (e.symm x) = Ψ x := fun x => by
    rw [← hΨ σ (e.symm x), Equiv.apply_symm_apply]
  simp only [dotProduct, mulVec, reindexCfg_apply, Pi.star_apply]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  rw [← hΨ σ x]
  congr 1
  refine Fintype.sum_equiv e _ _ fun y => ?_
  rw [hΨ σ y]

end ColdAtoms.ManyBodyOperators
