/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.BBGKY
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Hartree products solve the Hartree hierarchy

A solution of the Hartree equation gives a factorized solution of every hierarchy level.

## i. Overview

The one-particle space has a finite basis `ι`. A `k`-particle kernel is a matrix indexed by
configurations `Fin k → ι`. The free Hamiltonian is `Σⱼ hⱼ` for a Hermitian one-body
matrix `h`, and particles interact through a real kernel `V`. The infinite Hartree
hierarchy is the formal `N → ∞` limit of the BBGKY reduction of `ColdAtoms.BBGKY`, with
collision coefficient one. Its `k`-th level reads

`i ∂ₜ γ⁽ᵏ⁾ = [Σⱼ hⱼ, γ⁽ᵏ⁾] + Σⱼ Tr_{k+1} [V_{j,k+1}, γ⁽ᵏ⁺¹⁾]`.

The collision term is the one-spectator term `collisionAt` of `ColdAtoms.BBGKY`, with the
retained configuration `Fin k → ι` as its left argument and the last particle as spectator.

If `φ` solves the Hartree equation `i φ' = hφ + (Σᵤ V(·,u)|φ(u)|²) φ`, then the products
`|φ⟩⟨φ|^{⊗k}` solve every level of this hierarchy at once. On a product state the collision
term is the commutator with the self-consistent potential. For the on-site kernel `g δ` the
Hartree equation is the discrete Gross–Pitaevskii equation.

This file does not connect the product family to the uniqueness of
`ColdAtoms.BoundedHierarchy`. That needs the interaction picture
`U_k(t)* γ⁽ᵏ⁾(t) U_k(t)` with the free propagator, its Duhamel integral form, and norms on
the kernel spaces in which the conjugated collision maps are bounded by `C (k + 1)`. With
these, any bounded hierarchy solution with factorized initial data would be the product.

## ii. Key results

- `collisionAt_rankOne_productVec` evaluates the collision term on a product state.
- `hasDerivAt_rankOne_productVec` shows that Hartree products solve every hierarchy level.
- `hartreeRHS_contact` identifies the on-site case with the discrete Gross–Pitaevskii equation.

## iii. Table of contents

- A. Product states and the free Hamiltonian
- B. The Hartree hierarchy
- C. Factorized solutions

## iv. References

- L. Erdős, B. Schlein and H.-T. Yau, *Derivation of the Gross-Pitaevskii equation for the
  dynamics of Bose-Einstein condensate*, Ann. of Math. 172, 291–370 (2010),
  https://annals.math.princeton.edu/2010/172-1/p06.
- H. Spohn, *Kinetic equations from Hamiltonian dynamics: Markovian limits*,
  Rev. Mod. Phys. 52, 569 (1980). https://doi.org/10.1103/RevModPhys.52.569
-/

@[expose] public noncomputable section

namespace ColdAtoms.HartreeProduct

open Finset ColdAtoms.BBGKY

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-!
## A. Product states and the free Hamiltonian
-/

/-- The `k`-particle product amplitude `φ^{⊗k}`. -/
def productVec (φ : ι → ℂ) (k : ℕ) : (Fin k → ι) → ℂ := fun x => ∏ j, φ (x j)

/-- The free Hamiltonian `Σⱼ hⱼ`, with `h` acting on particle `j` and the identity
elsewhere. -/
def freeHamiltonian (h : Matrix ι ι ℂ) (k : ℕ) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  Matrix.of fun x y => ∑ j, if ∀ l, l ≠ j → x l = y l then h (x j) (y j) else 0

omit [Fintype ι] [DecidableEq ι] in
lemma productVec_snoc (φ : ι → ℂ) {k : ℕ} (x : Fin k → ι) (u : ι) :
    productVec φ (k + 1) (Fin.snoc x u) = productVec φ k x * φ u := by
  simp [productVec, Fin.prod_univ_castSucc]

omit [Fintype ι] [DecidableEq ι] in
/-- Changing the coordinate of particle `j` changes only its factor. -/
lemma productVec_update (φ : ι → ℂ) {k : ℕ} (x : Fin k → ι) (j : Fin k) (w : ι) :
    productVec φ k (Function.update x j w) = φ w * ∏ l ∈ univ.erase j, φ (x l) := by
  rw [productVec, ← mul_prod_erase univ _ (mem_univ j), Function.update_self]
  congr 1
  exact prod_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]

private lemma sum_update_eq {k : ℕ} (x : Fin k → ι) (j : Fin k) (F : (Fin k → ι) → ℂ) :
    ∑ y, (if ∀ l, l ≠ j → x l = y l then F y else 0) =
      ∑ w, F (Function.update x j w) := by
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

/-- The free Hamiltonian acts on an amplitude by `h` on one particle at a time. -/
lemma freeHamiltonian_mulVec (h : Matrix ι ι ℂ) {k : ℕ} (Φ : (Fin k → ι) → ℂ)
    (x : Fin k → ι) : (freeHamiltonian h k).mulVec Φ x =
      ∑ j, ∑ w, h (x j) w * Φ (Function.update x j w) := by
  simp only [Matrix.mulVec, dotProduct, freeHamiltonian, Matrix.of_apply, sum_mul, ite_mul,
    zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_update_eq x j (fun y => h (x j) (y j) * Φ y)]
  simp

omit [Fintype ι] in
lemma freeHamiltonian_isHermitian {h : Matrix ι ι ℂ} (hH : h.IsHermitian) (k : ℕ) :
    (freeHamiltonian h k).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, freeHamiltonian, Matrix.of_apply, star_sum]
  refine sum_congr rfl fun j _ => ?_
  have hc : (∀ l, l ≠ j → y l = x l) ↔ ∀ l, l ≠ j → x l = y l :=
    forall_congr' fun l => imp_congr_right fun _ => eq_comm
  simp only [hc, apply_ite star, star_zero, hH.apply]

/-!
## B. The Hartree hierarchy
-/

/-- The Hartree mean-field potential `Σᵤ V(x, u) |φ(u)|²`. -/
def meanField (V : ι → ι → ℝ) (φ : ι → ℂ) (x : ι) : ℝ :=
  ∑ u, V x u * Complex.normSq (φ u)

/-- The right side `hφ + (Σᵤ V(·,u)|φ(u)|²) φ` of the Hartree equation. -/
def hartreeRHS (h : Matrix ι ι ℂ) (V : ι → ι → ℝ) (φ : ι → ℂ) : ι → ℂ :=
  fun x => h.mulVec φ x + (meanField V φ x : ℂ) * φ x

/-- The interaction `Σⱼ V(xⱼ, b)` of the retained particles with one spectator at `b`. -/
def retainedPotential (V : ι → ι → ℝ) (k : ℕ) (x : Fin k → ι) (b : ι) : ℂ :=
  ∑ j, (V (x j) b : ℂ)

/-- A `(k+1)`-particle configuration as `k` retained particles and the last spectator. -/
def splitLast (k : ℕ) (p : (Fin k → ι) × (Fin 1 → ι)) : Fin (k + 1) → ι :=
  Fin.snoc p.1 (p.2 0)

/-- The right side of the `k`-th level of the Hartree hierarchy with collision coefficient
one. -/
def hierarchyRHS (h : Matrix ι ι ℂ) (V : ι → ι → ℝ) {k : ℕ}
    (γ : Matrix (Fin k → ι) (Fin k → ι) ℂ)
    (γ' : Matrix (Fin (k + 1) → ι) (Fin (k + 1) → ι) ℂ) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  commutator (freeHamiltonian h k) γ +
    collisionAt (retainedPotential V k) (γ'.submatrix (splitLast k) (splitLast k)) 0

/-- The on-site interaction `g δ_{xu}`, the lattice form of the contact interaction. -/
def contact (g : ℝ) : ι → ι → ℝ := fun x u => if x = u then g else 0

/-- With an on-site interaction the Hartree equation is the discrete Gross–Pitaevskii
equation `i φ' = hφ + g |φ|² φ`. -/
lemma hartreeRHS_contact (h : Matrix ι ι ℂ) (g : ℝ) (φ : ι → ℂ) (x : ι) :
    hartreeRHS h (contact g) φ x = h.mulVec φ x + (g * Complex.normSq (φ x) : ℝ) * φ x := by
  simp [hartreeRHS, meanField, contact]

/-!
## C. Factorized solutions
-/

omit [DecidableEq ι] in
private lemma sum_fin_one {M : Type*} [AddCommMonoid M] (F : ι → M) :
    ∑ z : Fin 1 → ι, F (z 0) = ∑ u, F u :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun _ => rfl

/-- On a product state the collision term is the commutator with the self-consistent
potential `Σⱼ (Σᵤ V(xⱼ,u)|φ(u)|²)`. -/
lemma collisionAt_rankOne_productVec (V : ι → ι → ℝ) (φ : ι → ℂ) (k : ℕ) :
    collisionAt (retainedPotential V k)
      ((rankOne (productVec φ (k + 1))).submatrix (splitLast k) (splitLast k)) 0 =
    commutator (Matrix.diagonal fun x => ∑ j, (meanField V φ (x j) : ℂ))
      (rankOne (productVec φ k)) := by
  ext x y
  refine (sum_fin_one fun u => (retainedPotential V k x u - retainedPotential V k y u) *
    (productVec φ (k + 1) (Fin.snoc x u) * star (productVec φ (k + 1) (Fin.snoc y u)))).trans ?_
  simp only [productVec_snoc, BBGKY.commutator, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, rankOne, Matrix.of_apply, retainedPotential, meanField]
  push_cast
  simp only [← Complex.mul_conj, star_mul', Complex.star_def, sum_mul, mul_sum, sub_mul,
    sum_sub_distrib]
  congr 1 <;> rw [sum_comm] <;> exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The product amplitude of a Hartree solution evolves with the free Hamiltonian plus the
self-consistent potential of all `k` particles. -/
lemma hasDerivAt_productVec {h : Matrix ι ι ℂ} (V : ι → ι → ℝ) {φ : ℝ → ι → ℂ} {t : ℝ}
    (hφ : ∀ x, HasDerivAt (fun s => φ s x) (-Complex.I * hartreeRHS h V (φ t) x) t)
    (k : ℕ) (x : Fin k → ι) :
    HasDerivAt (fun s => productVec (φ s) k x) (-Complex.I *
      (freeHamiltonian h k + Matrix.diagonal fun z : Fin k → ι =>
        ∑ j, (meanField V (φ t) (z j) : ℂ)).mulVec (productVec (φ t) k) x) t := by
  have hd := HasDerivAt.fun_finsetProd (u := univ) (f := fun j s => φ s (x j))
    fun j _ => hφ (x j)
  refine hd.congr_deriv ?_
  rw [Matrix.add_mulVec, Pi.add_apply, freeHamiltonian_mulVec, Matrix.mulVec_diagonal,
    sum_mul, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [productVec_update, hartreeRHS, smul_eq_mul]
  rw [Matrix.mulVec, dotProduct, productVec, ← mul_prod_erase univ _ (mem_univ j)]
  simp only [← mul_assoc, ← sum_mul]
  ring

/-- Hartree products solve the Hartree hierarchy: if `i φ' = hφ + (Σᵤ V(·,u)|φ(u)|²) φ`
with `h` Hermitian, then `γ⁽ᵏ⁾ = |φ⟩⟨φ|^{⊗k}` obeys the `k`-th level
`i ∂ₜ γ⁽ᵏ⁾ = [Σⱼ hⱼ, γ⁽ᵏ⁾] + Σⱼ Tr_{k+1} [V_{j,k+1}, γ⁽ᵏ⁺¹⁾]` for every `k`. -/
lemma hasDerivAt_rankOne_productVec {h : Matrix ι ι ℂ} (hH : h.IsHermitian) (V : ι → ι → ℝ)
    {φ : ℝ → ι → ℂ} {t : ℝ}
    (hφ : ∀ x, HasDerivAt (fun s => φ s x) (-Complex.I * hartreeRHS h V (φ t) x) t)
    (k : ℕ) (x y : Fin k → ι) :
    HasDerivAt (fun s => rankOne (productVec (φ s) k) x y)
      (-Complex.I * hierarchyRHS h V (rankOne (productVec (φ t) k))
        (rankOne (productVec (φ t) (k + 1))) x y) t := by
  have hW : (Matrix.diagonal fun x : Fin k → ι => ∑ j, (meanField V (φ t) (x j) : ℂ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext; simp)
  have hd := hasDerivAt_rankOne ((freeHamiltonian_isHermitian hH k).add hW)
    (fun s => productVec (φ s) k) (hasDerivAt_productVec V hφ k) x y
  refine hd.congr_deriv ?_
  rw [hierarchyRHS, collisionAt_rankOne_productVec]
  simp only [BBGKY.commutator, add_mul, mul_add]
  congr 1
  simp only [Matrix.add_apply, Matrix.sub_apply]
  ring

end ColdAtoms.HartreeProduct
