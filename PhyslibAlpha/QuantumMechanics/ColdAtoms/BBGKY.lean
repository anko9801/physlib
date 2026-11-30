/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import QuantumInfo.ForMathlib.Matrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.Ring

/-!
# The finite-dimensional BBGKY reduction

The microscopic matrix evolution gives an exact equation for the reduced density.

## i. Overview

We split a finite mode basis into retained configurations and the modes of `r` spectator
particles. The Hamiltonian is the sum of an operator internal to the retained subsystem,
an operator internal to the spectators, and a diagonal pair potential connecting the two.
Taking the partial trace of the microscopic von Neumann equation removes the spectator
commutator and gives the retained commutator plus a sum of collision terms. Exchange symmetry
of the density matrix replaces that sum by `r` times any one of its terms.

For a factorized state of two particles and a diagonal contact interaction, the collision
term is the commutator of the rank-one density with the self-consistent local potential
`g |ψ|²`. The finite-dimensional equation is valid prior to any dynamical or continuum limit.

## ii. Key results

- `traceRight_commutator` gives the reduced microscopic commutator.
- `hasDerivAt_reduced` gives the entrywise reduced evolution.
- `hasDerivAt_reduced_of_symmetry` gives the exact spectator multiplicity.
- `hasDerivAt_rankOne` derives the density evolution from a pure microscopic state.
- `hasDerivAt_marginal_of_schrodinger` applies the reduction directly to a bosonic wavefunction.
- `collision_contact_product` derives the contact cubic term on a product state.

## iii. Table of contents

- A. Partial trace of the microscopic commutator
- B. Reduced evolution for exchange-symmetric spectators
- C. The factorized contact term

## iv. References

- L. Erdős, B. Schlein and H.-T. Yau, *Derivation of the Gross-Pitaevskii equation for the
  dynamics of Bose-Einstein condensate*, Ann. of Math. 172, 291–370 (2010),
  https://annals.math.princeton.edu/2010/172-1/p06.
-/

@[expose] public noncomputable section

namespace ColdAtoms.BBGKY

open scoped BigOperators Kronecker

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-!
## A. Partial trace of the microscopic commutator
-/

/-- The commutator in the convention `[H, ρ] = Hρ - ρH`. -/
def commutator {ι : Type*} [Fintype ι] (H ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ := H * ρ - ρ * H

omit [DecidableEq α] in
private lemma traceRight_left_mul (H : Matrix α α ℂ) (ρ : Matrix (α × β) (α × β) ℂ) :
    Matrix.traceRight ((H ⊗ₖ (1 : Matrix β β ℂ)) * ρ) = H * ρ.traceRight := by
  ext x y
  simp [Matrix.traceRight, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, ite_mul, Finset.mul_sum]
  exact Finset.sum_comm

omit [DecidableEq α] in
private lemma traceRight_mul_left (H : Matrix α α ℂ) (ρ : Matrix (α × β) (α × β) ℂ) :
    Matrix.traceRight (ρ * (H ⊗ₖ (1 : Matrix β β ℂ))) = ρ.traceRight * H := by
  ext x y
  simp [Matrix.traceRight, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, Finset.sum_mul]
  exact Finset.sum_comm

omit [DecidableEq β] in
private lemma traceRight_right_commutator (K : Matrix β β ℂ) (ρ : Matrix (α × β) (α × β) ℂ) :
    Matrix.traceRight (commutator ((1 : Matrix α α ℂ) ⊗ₖ K) ρ) = 0 := by
  ext x y
  rw [commutator, Matrix.traceRight_sub, Matrix.sub_apply, Matrix.zero_apply, sub_eq_zero]
  simp [Matrix.traceRight, Matrix.mul_apply, Fintype.sum_prod_type_right,
    Matrix.one_apply, ite_mul, mul_ite]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- The contribution of one spectator to the reduced commutator. The left argument of
`V` may itself be a configuration of several retained particles. -/
def collisionAt {r : ℕ} (V : α → β → ℂ) (ρ : Matrix (α × (Fin r → β)) (α × (Fin r → β)) ℂ)
    (j : Fin r) : Matrix α α ℂ :=
  Matrix.of fun x y => ∑ z, (V x (z j) - V y (z j)) * ρ (x, z) (y, z)

/-- Hamiltonian with both internal terms and all cross-pair interactions. -/
def hamiltonian {r : ℕ} (H : Matrix α α ℂ) (K : Matrix (Fin r → β) (Fin r → β) ℂ)
    (V : α → β → ℂ) : Matrix (α × (Fin r → β)) (α × (Fin r → β)) ℂ :=
  (H ⊗ₖ 1) + (1 ⊗ₖ K) + Matrix.diagonal (fun p => ∑ j : Fin r, V p.1 (p.2 j))

private lemma traceRight_diagonal {r : ℕ} (V : α → β → ℂ)
    (ρ : Matrix (α × (Fin r → β)) (α × (Fin r → β)) ℂ) :
    Matrix.traceRight (commutator (Matrix.diagonal (fun p : α × (Fin r → β) =>
      ∑ j : Fin r, V p.1 (p.2 j))) ρ) = ∑ j, collisionAt V ρ j := by
  classical
  ext x y
  simp only [commutator, Matrix.traceRight, Matrix.of_apply, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.sum_apply, collisionAt]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The spectator Hamiltonian disappears under the partial trace, and the cross-pair
interactions are the source for the reduced evolution. -/
lemma traceRight_commutator {r : ℕ} (H : Matrix α α ℂ)
    (K : Matrix (Fin r → β) (Fin r → β) ℂ) (V : α → β → ℂ)
    (ρ : Matrix (α × (Fin r → β)) (α × (Fin r → β)) ℂ) :
    (commutator (hamiltonian H K V) ρ).traceRight =
      commutator H ρ.traceRight + ∑ j, collisionAt V ρ j := by
  have hadd (A B : Matrix (α × (Fin r → β)) (α × (Fin r → β)) ℂ) :
      commutator (A + B) ρ = commutator A ρ + commutator B ρ := by
    simp only [commutator, add_mul, mul_add]
    abel
  rw [hamiltonian, hadd, hadd, Matrix.traceRight_add, Matrix.traceRight_add,
    traceRight_right_commutator, add_zero, traceRight_diagonal]
  unfold commutator
  rw [Matrix.traceRight_sub, traceRight_left_mul, traceRight_mul_left]

/-!
## B. Reduced evolution for exchange-symmetric spectators
-/

/-- Exchange symmetry among spectator particles, acting simultaneously on bra and ket. -/
def SpectatorsSymmetric {r : ℕ} (ρ : Matrix (α × (Fin r → β)) (α × (Fin r → β)) ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin r)) x y z w, ρ (x, z ∘ σ) (y, w ∘ σ) = ρ (x, z) (y, w)

/-- Diagonal in the spectator index of the next marginal, tracing out every other spectator. -/
def spectatorDiagonal {r : ℕ} (ρ : Matrix (α × (Fin r → β)) (α × (Fin r → β)) ℂ)
    (j : Fin r) (x y : α) (b : β) : ℂ :=
  ∑ z : Fin r → β, if z j = b then ρ (x, z) (y, z) else 0

omit [Fintype α] [DecidableEq α] in
/-- Diagonal interactions only need the diagonal in the new index of the next marginal. -/
lemma collisionAt_eq_sum_diagonal {r : ℕ} (V : α → β → ℂ)
    (ρ : Matrix (α × (Fin r → β)) (α × (Fin r → β)) ℂ) (j : Fin r) (x y : α) :
    collisionAt V ρ j x y = ∑ b, (V x b - V y b) * spectatorDiagonal ρ j x y b := by
  simp only [collisionAt, spectatorDiagonal, Matrix.of_apply, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
private lemma collisionAt_eq {r : ℕ} (V : α → β → ℂ)
    {ρ : Matrix (α × (Fin r → β)) (α × (Fin r → β)) ℂ} (hρ : SpectatorsSymmetric ρ)
    (i j : Fin r) : collisionAt V ρ i = collisionAt V ρ j := by
  let σ := Equiv.swap i j
  let e : (Fin r → β) ≃ (Fin r → β) := {
    toFun := fun z => z ∘ σ
    invFun := fun z => z ∘ σ.symm
    left_inv := by intro z; funext k; simp
    right_inv := by intro z; funext k; simp }
  ext x y
  apply Fintype.sum_equiv e
  intro z
  change (V x (z i) - V y (z i)) * ρ (x, z) (y, z) =
    (V x (z (σ j)) - V y (z (σ j))) * ρ (x, z ∘ σ) (y, z ∘ σ)
  rw [hρ σ x y z z]
  simp [σ]

/-- Entrywise derivative of the partial trace in the finite-dimensional von Neumann equation.
The Hamiltonian is expressed in frequency units. -/
lemma hasDerivAt_reduced {r : ℕ} (H : Matrix α α ℂ)
    (K : Matrix (Fin r → β) (Fin r → β) ℂ) (V : α → β → ℂ)
    (ρ : ℝ → Matrix (α × (Fin r → β)) (α × (Fin r → β)) ℂ) {t : ℝ}
    (h : ∀ x y, HasDerivAt (fun s => ρ s x y)
      (-Complex.I * commutator (hamiltonian H K V) (ρ t) x y) t) (x y : α) :
    HasDerivAt (fun s => (ρ s).traceRight x y)
      (-Complex.I * (commutator H (ρ t).traceRight + ∑ j, collisionAt V (ρ t) j) x y) t := by
  rw [← traceRight_commutator H K V (ρ t)]
  simp only [Matrix.traceRight, Matrix.of_apply, Finset.mul_sum]
  exact HasDerivAt.fun_sum (fun z _ => h (x, z) (y, z))

/-- Bosonic exchange symmetry makes the coupling to the next marginal `r` identical terms. -/
lemma hasDerivAt_reduced_of_symmetry {r : ℕ} (H : Matrix α α ℂ)
    (K : Matrix (Fin r → β) (Fin r → β) ℂ) (V : α → β → ℂ)
    (ρ : ℝ → Matrix (α × (Fin r → β)) (α × (Fin r → β)) ℂ) {t : ℝ}
    (h : ∀ x y, HasDerivAt (fun s => ρ s x y)
      (-Complex.I * commutator (hamiltonian H K V) (ρ t) x y) t)
    (hsym : SpectatorsSymmetric (ρ t)) (j : Fin r) (x y : α) :
    HasDerivAt (fun s => (ρ s).traceRight x y)
      (-Complex.I * (commutator H (ρ t).traceRight + r • collisionAt V (ρ t) j) x y) t := by
  have heq : ∑ i : Fin r, collisionAt V (ρ t) i = r • collisionAt V (ρ t) j := by
    simp_rw [collisionAt_eq V hsym _ j]
    simp
  rw [← heq]
  exact hasDerivAt_reduced H K V ρ h x y

/-!
## C. The factorized contact term
-/

/-- The rank-one kernel of a pure one-particle amplitude. -/
def rankOne {ι : Type*} (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun x y => ψ x * star (ψ y)

/-- The microscopic Schrödinger equation induces the von Neumann equation on its rank-one state. -/
lemma hasDerivAt_rankOne {ι : Type*} [Fintype ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (ψ : ℝ → ι → ℂ) {t : ℝ}
    (h : ∀ x, HasDerivAt (fun s => ψ s x) (-Complex.I * H.mulVec (ψ t) x) t) (x y : ι) :
    HasDerivAt (fun s => rankOne (ψ s) x y)
      (-Complex.I * commutator H (rankOne (ψ t)) x y) t := by
  have hl : (H * rankOne (ψ t)) x y = H.mulVec (ψ t) x * star (ψ t y) := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, rankOne, Finset.sum_mul, mul_assoc]
  have hr : (rankOne (ψ t) * H) x y = ψ t x * star (H.mulVec (ψ t) y) := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, rankOne, Matrix.of_apply, star_sum,
      Finset.mul_sum, star_mul]
    apply Finset.sum_congr rfl
    intro z _
    rw [hH.apply z y]
    ring
  have hd := (h x).mul (h y).star
  convert hd using 1
  · rfl
  · simp [commutator, hl, hr]
    ring

omit [Fintype α] [Fintype β] in
/-- Internal Hermitian terms and a real pair potential give a Hermitian microscopic Hamiltonian. -/
lemma hamiltonian_isHermitian {r : ℕ} {H : Matrix α α ℂ} (hH : H.IsHermitian)
    {K : Matrix (Fin r → β) (Fin r → β) ℂ} (hK : K.IsHermitian) (V : α → β → ℝ) :
    (hamiltonian H K fun x y => (V x y : ℂ)).IsHermitian := by
  have hl : (H ⊗ₖ (1 : Matrix (Fin r → β) (Fin r → β) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hH.eq, Matrix.conjTranspose_one]
  have hr : ((1 : Matrix α α ℂ) ⊗ₖ K).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hK.eq]
  unfold hamiltonian
  refine (hl.add hr).add (Matrix.isHermitian_diagonal_of_self_adjoint _ ?_)
  ext p
  simp

/-- The exact marginal equation for an exchange-symmetric microscopic Schrödinger wave. -/
lemma hasDerivAt_marginal_of_schrodinger {r : ℕ} {H : Matrix α α ℂ} (hH : H.IsHermitian)
    {K : Matrix (Fin r → β) (Fin r → β) ℂ} (hK : K.IsHermitian) (V : α → β → ℝ)
    (ψ : ℝ → α × (Fin r → β) → ℂ) {t : ℝ}
    (hevol : ∀ a, HasDerivAt (fun s => ψ s a)
      (-Complex.I * (hamiltonian H K fun x y => (V x y : ℂ)).mulVec (ψ t) a) t)
    (hsym : ∀ (σ : Equiv.Perm (Fin r)) x z, ψ t (x, z ∘ σ) = ψ t (x, z))
    (j : Fin r) (x y : α) :
    HasDerivAt (fun s => (rankOne (ψ s)).traceRight x y)
      (-Complex.I * (commutator H (rankOne (ψ t)).traceRight +
        r • collisionAt (fun a b => (V a b : ℂ)) (rankOne (ψ t)) j) x y) t := by
  refine hasDerivAt_reduced_of_symmetry H K _ (fun s => rankOne (ψ s)) ?_ ?_ j x y
  · exact hasDerivAt_rankOne (hamiltonian_isHermitian hH hK V) ψ hevol
  · intro σ a b z w
    simp only [rankOne, Matrix.of_apply, hsym]

/-- A contact pair interaction induces the cubic site potential in the product-state reduction. -/
lemma collision_contact_product (g : ℝ) (ψ : α → ℂ) :
    collisionAt (fun x y : α => if x = y then (g : ℂ) else 0)
      (rankOne (fun p : α × (Fin 1 → α) => ψ p.1 * ψ (p.2 0))) 0 =
    commutator (Matrix.diagonal (fun x => (g : ℂ) * (ψ x * star (ψ x)))) (rankOne ψ) := by
  classical
  ext x y
  simp only [commutator, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, rankOne,
    Matrix.of_apply, collisionAt, star_mul]
  have hsum (a : α) (F : α → ℂ) :
      ∑ z : Fin 1 → α, (if a = z 0 then F (z 0) else 0) = F a := by
    let e : (Fin 1 → α) ≃ α := {
      toFun := fun z => z 0
      invFun := fun b _ => b
      left_inv := by intro z; funext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
    calc
      _ = ∑ b : α, if a = b then F b else 0 := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by simp
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
  let F := fun z : α => (g : ℂ) * (ψ x * ψ z * (star (ψ z) * star (ψ y)))
  change (∑ z : Fin 1 → α, if x = z 0 then F (z 0) else 0) -
    (∑ z : Fin 1 → α, if y = z 0 then F (z 0) else 0) = _
  rw [hsum x F, hsum y F]
  unfold F
  ring

end ColdAtoms.BBGKY
