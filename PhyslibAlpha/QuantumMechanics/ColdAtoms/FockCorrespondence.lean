/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.FockSpace
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.HartreeProduct
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# First and second quantization of a one-particle operator

The second quantization `dΓ(h)` acts on occupation numbers as `Σⱼ hⱼ` acts on configurations.

## i. Overview

A configuration `x : Fin N → ι` of `N` particles has the occupation numbers
`n_u = #{j | x_j = u}`. Summing an `N`-particle amplitude over all configurations with the
same occupation numbers and multiplying by `√(Π_u n_u! / N!)` gives an amplitude on the
occupation numbers, the Fock amplitude of the `N`-particle state. For an exchange-symmetric
state it is `√(N! / Π_u n_u!)` times the common value of the amplitude, the usual
normalization of the occupation-number basis.

Moving particle `j` from mode `u = x_j` to mode `w` changes the occupation numbers by
taking one particle out of `u` and putting it into `w`. Reindexing the pairs
(configuration, moved particle) by this move shows that the free Hamiltonian `Σⱼ hⱼ` of
`ColdAtoms.HartreeProduct` acts on occupation sums through the counting factor `n'_w` of the
target mode. The square-root weights turn this factor into `√(n_u) √(n'_w)`, which is the
action of `a_u† a_w`. Hence the Fock amplitude of `(Σⱼ hⱼ) Ψ` is
`dΓ(h) = Σ_{u,w} h_{uw} a_u† a_w` applied to the Fock amplitude of `Ψ`.

## ii. Key results

- `FockCorrespondence.occupation_update` is the change of occupation numbers by a move.
- `FockCorrespondence.occupationSum_freeHamiltonian` is the action on occupation sums.
- `FockCorrespondence.toFock_freeHamiltonian` identifies `Σⱼ hⱼ` with `dΓ(h)`.

## iii. Table of contents

- A. Occupation numbers
- B. Moving one particle
- C. The free Hamiltonian on occupation sums
- D. The Fock amplitude

## iv. References

- J. Dereziński and C. Gérard, *Mathematics of Quantization and Quantum Fields*, Cambridge
  University Press (2013), Chapter 3.
-/

@[expose] public noncomputable section

namespace ColdAtoms.FockCorrespondence

open Finset ColdAtoms.FockSpace ColdAtoms.HartreeProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-!
## A. Occupation numbers
-/

/-- The occupation number `#{j | x_j = u}` of mode `u` in the configuration `x`. -/
def occupation (x : Fin N → ι) (u : ι) : ℕ := (univ.filter fun j => x j = u).card

/-- The occupation numbers without particle `j`. -/
def occupationErase (x : Fin N → ι) (j : Fin N) (u : ι) : ℕ :=
  ((univ.erase j).filter fun l => x l = u).card

omit [Fintype ι] in
lemma occupation_eq (x : Fin N → ι) (j : Fin N) (u : ι) :
    occupation x u = occupationErase x j u + if x j = u then 1 else 0 := by
  rw [occupation, occupationErase, ← insert_erase (mem_univ j), filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp), insert_erase (mem_univ j)]
  · rw [insert_erase (mem_univ j), add_zero]

omit [Fintype ι] in
lemma occupationErase_update (x : Fin N → ι) (j : Fin N) (w : ι) :
    occupationErase (Function.update x j w) j = occupationErase x j := by
  funext u
  refine congrArg card (filter_congr fun l hl => ?_)
  rw [Function.update_of_ne (ne_of_mem_erase hl)]

/-- The amplitude summed over the configurations with occupation numbers `n`. -/
def occupationSum (Ψ : (Fin N → ι) → ℂ) (n : ι → ℕ) : ℂ :=
  ∑ x ∈ univ.filter (fun x => occupation x = n), Ψ x

/-!
## B. Moving one particle
-/

/-- The occupation numbers after moving one particle from mode `u` to mode `w`. -/
def move (n : ι → ℕ) (u w : ι) : ι → ℕ :=
  Function.update (Function.update n u (n u - 1)) w (Function.update n u (n u - 1) w + 1)

omit [Fintype ι] in
/-- Taking the particle out of its mode leaves the occupation numbers without it. -/
lemma update_occupation (x : Fin N → ι) (j : Fin N) :
    Function.update (occupation x) (x j) (occupation x (x j) - 1) = occupationErase x j := by
  funext u
  by_cases hu : u = x j
  · subst hu
    rw [Function.update_self, occupation_eq x j, ite_eq_left rfl, Nat.add_sub_cancel]
  · rw [Function.update_of_ne hu, occupation_eq x j, ite_eq_right (Ne.symm hu), add_zero]

omit [Fintype ι] in
/-- **The occupation numbers after a move.** Moving particle `j` to mode `w` moves one
particle from mode `x_j` to mode `w`. -/
lemma occupation_update (x : Fin N → ι) (j : Fin N) (w : ι) :
    occupation (Function.update x j w) = move (occupation x) (x j) w := by
  rw [move, update_occupation]
  funext u
  rw [occupation_eq _ j, occupationErase_update, Function.update_self]
  by_cases hu : u = w
  · subst hu; rw [Function.update_self, ite_eq_left rfl]
  · rw [Function.update_of_ne hu, ite_eq_right (Ne.symm hu), add_zero]

omit [Fintype ι] in
/-- Moving the particle back restores the occupation numbers. -/
lemma move_move {n : ι → ℕ} {u : ι} (hu : n u ≠ 0) (w : ι) : move (move n u w) w u = n := by
  funext v
  simp only [move]
  by_cases hvu : v = u <;> by_cases hvw : v = w <;> by_cases huw : u = w <;>
    simp_all [Function.update_apply] <;> omega

omit [Fintype ι] in
lemma move_self {n : ι → ℕ} {u : ι} (hu : n u ≠ 0) : move n u u = n := by
  funext v
  simp only [move]
  by_cases hvu : v = u
  · subst hvu; simp; omega
  · simp [hvu]

/-- The factorial weights before and after a move: `n_u Π (n'_v)! = n'_w Π (n_v)!`. -/
lemma mul_prod_factorial_move {n : ι → ℕ} {u : ι} (hu : n u ≠ 0) (w : ι) :
    n u * ∏ v, (move n u w v).factorial = move n u w w * ∏ v, (n v).factorial := by
  by_cases huw : u = w
  · subst huw
    rw [move_self hu]
  have hmw : move n u w w = n w + 1 := by simp [move, Ne.symm huw]
  have hmu : move n u w u = n u - 1 := by simp [move, Function.update_apply, huw]
  have hmv : ∀ v, v ≠ u → v ≠ w → move n u w v = n v := fun v h1 h2 => by
    simp [move, Function.update_apply, h1, h2]
  have hw : w ∈ univ.erase u := mem_erase.2 ⟨Ne.symm huw, mem_univ w⟩
  rw [← mul_prod_erase _ _ (mem_univ u), ← mul_prod_erase _ _ hw,
    ← mul_prod_erase _ _ (mem_univ u), ← mul_prod_erase _ _ hw, hmw, hmu]
  have hrest : ∏ v ∈ (univ.erase u).erase w, (move n u w v).factorial =
      ∏ v ∈ (univ.erase u).erase w, (n v).factorial :=
    prod_congr rfl fun v hv => by
      rw [hmv v (ne_of_mem_erase (mem_of_mem_erase hv)) (ne_of_mem_erase hv)]
  rw [hrest, Nat.factorial_succ]
  have hf : n u * (n u - 1).factorial = (n u).factorial := Nat.mul_factorial_pred (by omega)
  calc n u * ((n u - 1).factorial * ((n w + 1) * (n w).factorial *
          ∏ v ∈ (univ.erase u).erase w, (n v).factorial))
      = (n u * (n u - 1).factorial) * ((n w + 1) * (n w).factorial *
          ∏ v ∈ (univ.erase u).erase w, (n v).factorial) := by ring
    _ = _ := by rw [hf]; ring

/-!
## C. The free Hamiltonian on occupation sums
-/

omit [Fintype ι] in
lemma sum_filter_filter {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P]
    (Q : X → Fin N → Prop) [∀ x, DecidablePred (Q x)] (f : X → Fin N → ℂ) :
    ∑ x ∈ univ.filter P, ∑ j ∈ univ.filter (Q x), f x j =
      ∑ p ∈ univ.filter (fun p : X × Fin N => P p.1 ∧ Q p.1 p.2), f p.1 p.2 := by
  rw [sum_filter, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_filter]
  split_ifs with hP
  · exact sum_congr rfl fun j _ => by simp [hP]
  · simp [hP]

/-- Moving one particle from mode `u` to mode `w` in all configurations with occupation
numbers `n` gives each configuration of the target occupation `n'` once for every particle
in mode `w`. -/
lemma sum_move (Ψ : (Fin N → ι) → ℂ) (n : ι → ℕ) (u w : ι) :
    ∑ x ∈ univ.filter (fun x => occupation x = n),
        ∑ j ∈ univ.filter (fun j => x j = u), Ψ (Function.update x j w) =
      if n u = 0 then 0 else (move n u w w : ℂ) * occupationSum Ψ (move n u w) := by
  split_ifs with hu
  · refine sum_eq_zero fun x hx => sum_eq_zero fun j hj => ?_
    have h1 := (mem_filter.1 hx).2
    have h2 := (mem_filter.1 hj).2
    have : occupation x u ≠ 0 := by
      rw [occupation_eq x j, h2, ite_eq_left rfl]; omega
    rw [h1] at this
    exact absurd hu this
  rw [sum_filter_filter, occupationSum, mul_sum]
  have hR : ∀ y ∈ univ.filter (fun y => occupation y = move n u w),
      (move n u w w : ℂ) * Ψ y = ∑ j ∈ univ.filter (fun j => y j = w), Ψ y := fun y hy => by
    rw [sum_const, nsmul_eq_mul, ← (mem_filter.1 hy).2]
    rfl
  rw [sum_congr rfl hR, sum_filter_filter]
  refine sum_nbij' (fun p => (Function.update p.1 p.2 w, p.2))
    (fun q => (Function.update q.1 q.2 u, q.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, j⟩ hp
    obtain ⟨h1, h2⟩ := (mem_filter.1 hp).2
    dsimp only at h1 h2
    refine mem_filter.2 ⟨mem_univ _, ?_, Function.update_self _ _ _⟩
    dsimp only
    rw [occupation_update, h1, h2]
  · rintro ⟨y, j⟩ hq
    obtain ⟨h1, h2⟩ := (mem_filter.1 hq).2
    dsimp only at h1 h2
    refine mem_filter.2 ⟨mem_univ _, ?_, Function.update_self _ _ _⟩
    dsimp only
    rw [occupation_update, h1, h2, move_move hu]
  · rintro ⟨x, j⟩ hp
    obtain ⟨_, h2⟩ := (mem_filter.1 hp).2
    simp only [Function.update_idem, Prod.mk.injEq, and_true]
    rw [← h2, Function.update_eq_self]
  · rintro ⟨y, j⟩ hq
    obtain ⟨_, h2⟩ := (mem_filter.1 hq).2
    simp only [Function.update_idem, Prod.mk.injEq, and_true]
    rw [← h2, Function.update_eq_self]
  · rintro ⟨x, j⟩ _
    rfl

/-- **The free Hamiltonian on occupation sums.** Summed over a sector of occupation
numbers, `Σⱼ hⱼ` moves one particle from `u` to `w` with weight `h_{uw}` and the counting
factor of the target mode. -/
lemma occupationSum_freeHamiltonian (h : Matrix ι ι ℂ) (Ψ : (Fin N → ι) → ℂ) (n : ι → ℕ) :
    occupationSum ((freeHamiltonian h N).mulVec Ψ) n = ∑ u, ∑ w, h u w *
      if n u = 0 then 0 else (move n u w w : ℂ) * occupationSum Ψ (move n u w) := by
  have hx : ∀ x : Fin N → ι, (freeHamiltonian h N).mulVec Ψ x =
      ∑ u, ∑ w, h u w * ∑ j ∈ univ.filter (fun j => x j = u), Ψ (Function.update x j w) :=
    fun x => by
      rw [freeHamiltonian_mulVec, ← sum_fiberwise univ (fun j => x j)]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2]
  simp only [occupationSum, hx]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_sum, sum_move]
  rfl

/-!
## D. The Fock amplitude
-/

/-- The weight `√(Π_u n_u! / N!)` of the occupation numbers `n`. -/
def fockWeight (N : ℕ) (n : ι → ℕ) : ℝ :=
  Real.sqrt ((∏ v, (n v).factorial : ℕ) / (N.factorial : ℕ))

/-- The Fock amplitude `√(Π_u n_u! / N!) Σ_{occ x = n} Ψ(x)` of an `N`-particle amplitude. -/
def toFock (N : ℕ) (Ψ : (Fin N → ι) → ℂ) : Amplitude ι :=
  fun n => (fockWeight N n : ℂ) * occupationSum Ψ n

/-- The square-root weights turn the counting factor into `√(n_u) √(n'_w)`. -/
lemma sqrt_mul_fockWeight_move {n : ι → ℕ} {u : ι} (hu : n u ≠ 0) (w : ι) :
    Real.sqrt (n u) * (Real.sqrt ((Function.update n u (n u - 1) w : ℝ) + 1) *
        fockWeight N (move n u w)) = move n u w w * fockWeight N n := by
  have hmw : ((Function.update n u (n u - 1) w : ℝ) + 1) = (move n u w w : ℝ) := by
    simp [move]
  have key := congrArg (fun k : ℕ => (k : ℝ)) (mul_prod_factorial_move (n := n) hu w)
  simp only [Nat.cast_mul] at key
  have hN : (0 : ℝ) < (N.factorial : ℕ) := by exact_mod_cast Nat.factorial_pos N
  have hR : (move n u w w : ℝ) * fockWeight N n =
      Real.sqrt ((move n u w w : ℝ) ^ 2 * ((∏ v, (n v).factorial : ℕ) / (N.factorial : ℕ))) := by
    rw [fockWeight, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [hR, fockWeight, hmw, ← Real.sqrt_mul (Nat.cast_nonneg _),
    ← Real.sqrt_mul (Nat.cast_nonneg _)]
  congr 1
  field_simp
  linear_combination (move n u w w : ℝ) * key

/-- The second quantization evaluated on occupation numbers. -/
lemma secondQuantization_apply (h : Matrix ι ι ℂ) (c : Amplitude ι) (n : ι → ℕ) :
    secondQuantization h c n = ∑ u, ∑ w, h u w * create u (annihilate w c) n := by
  simp [secondQuantization, LinearMap.sum_apply, Finset.sum_apply, mul_apply_eq_comp]

/-- **Second quantization.** The Fock amplitude of `(Σⱼ hⱼ) Ψ` is `dΓ(h)` applied to the
Fock amplitude of `Ψ`. -/
theorem toFock_freeHamiltonian (h : Matrix ι ι ℂ) (Ψ : (Fin N → ι) → ℂ) :
    toFock N ((freeHamiltonian h N).mulVec Ψ) = secondQuantization h (toFock N Ψ) := by
  funext n
  rw [secondQuantization_apply]
  simp only [toFock, occupationSum_freeHamiltonian, mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
  rw [create_apply, annihilate_apply]
  simp only [toFock]
  by_cases hu : n u = 0
  · simp [hu]
  · rw [ite_eq_right hu]
    have hc : ((Real.sqrt (n u) : ℝ) : ℂ) * (((Real.sqrt
        ((Function.update n u (n u - 1) w : ℝ) + 1)) : ℂ) * (fockWeight N (move n u w) : ℂ)) =
        (move n u w w : ℂ) * (fockWeight N n : ℂ) := by
      exact_mod_cast sqrt_mul_fockWeight_move (N := N) hu w
    have hm : Function.update (Function.update n u (n u - 1)) w
        (Function.update n u (n u - 1) w + 1) = move n u w := rfl
    rw [hm]
    linear_combination (-(h u w * occupationSum Ψ (move n u w))) * hc

end ColdAtoms.FockCorrespondence
