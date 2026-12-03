/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.NoncommRing

/-!
# The bosonic Fock space of finitely many modes

Creation and annihilation operators obey the canonical commutation relations.

## i. Overview

A bosonic state of finitely many modes `ι` is a complex amplitude on the occupation numbers
`n : ι → ℕ`. The annihilation operator of mode `x` lowers the occupation of `x` and
multiplies by `√(n_x)`, and the creation operator raises it. Written on amplitudes,

`(a_x ψ)(n) = √(n_x + 1) ψ(n + e_x)`,  `(a_x† ψ)(n) = √(n_x) ψ(n - e_x)`.

These are linear maps on all amplitudes, so the relations below hold as identities of linear
maps without domain questions. They obey the canonical commutation relations
`[a_x, a_y†] = δ_{xy}`, `[a_x, a_y] = 0` and `[a_x†, a_y†] = 0`, and the vacuum is
annihilated by every `a_x`. The number operator `a_x† a_x` multiplies by `n_x`.

The second quantization of a one-particle matrix `h` is `dΓ(h) = Σ_{x,y} h_{xy} a_x† a_y`.
It moves one particle at a time, `[dΓ(h), a_z†] = Σ_x h_{xz} a_x†`, and it commutes with the
total number operator `𝒩 = dΓ(1)`, so it preserves the particle number.

## ii. Key results

- `FockSpace.annihilate_mul_create_sub` is the canonical commutation relation.
- `FockSpace.number_apply` shows that `a_x† a_x` counts the particles in mode `x`.
- `FockSpace.secondQuantization_mul_create_sub` moves a created particle with `h`.
- `FockSpace.commute_totalNumber_secondQuantization` is the conservation of the particle
  number.

## iii. Table of contents

- A. Creation and annihilation
- B. Canonical commutation relations
- C. Number operators
- D. Second quantization

## iv. References

- J. Dereziński and C. Gérard, *Mathematics of Quantization and Quantum Fields*, Cambridge
  University Press (2013), Chapter 3.
-/

@[expose] public noncomputable section

namespace ColdAtoms.FockSpace

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- Amplitudes on the occupation numbers of the modes `ι`. -/
abbrev Amplitude (ι : Type*) := (ι → ℕ) → ℂ

/-!
## A. Creation and annihilation
-/

/-- The annihilation operator `(a_x ψ)(n) = √(n_x + 1) ψ(n + e_x)`. -/
def annihilate (x : ι) : Module.End ℂ (Amplitude ι) where
  toFun ψ n := (Real.sqrt (n x + 1) : ℂ) * ψ (Function.update n x (n x + 1))
  map_add' ψ χ := by ext n; simp [mul_add]
  map_smul' c ψ := by ext n; simp; ring

/-- The creation operator `(a_x† ψ)(n) = √(n_x) ψ(n - e_x)`, which vanishes on an empty
mode. -/
def create (x : ι) : Module.End ℂ (Amplitude ι) where
  toFun ψ n := (Real.sqrt (n x) : ℂ) * ψ (Function.update n x (n x - 1))
  map_add' ψ χ := by ext n; simp [mul_add]
  map_smul' c ψ := by ext n; simp; ring

lemma annihilate_apply (x : ι) (ψ : Amplitude ι) (n : ι → ℕ) :
    annihilate x ψ n = (Real.sqrt (n x + 1) : ℂ) * ψ (Function.update n x (n x + 1)) := rfl

lemma create_apply (x : ι) (ψ : Amplitude ι) (n : ι → ℕ) :
    create x ψ n = (Real.sqrt (n x) : ℂ) * ψ (Function.update n x (n x - 1)) := rfl

/-!
## B. Canonical commutation relations
-/

lemma sqrt_mul_self_cast (k : ℕ) : (Real.sqrt k : ℂ) * (Real.sqrt k : ℂ) = k := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg k), Complex.ofReal_natCast]

/-- `a_x a_x† = n_x + 1` on amplitudes. -/
lemma annihilate_create_self_apply (x : ι) (ψ : Amplitude ι) (n : ι → ℕ) :
    annihilate x (create x ψ) n = ((n x : ℂ) + 1) * ψ n := by
  rw [annihilate_apply, create_apply]
  simp only [Function.update_self, Function.update_idem, add_tsub_cancel_right,
    Function.update_eq_self]
  rw [← mul_assoc, show (n x : ℝ) + 1 = ((n x + 1 : ℕ) : ℝ) by push_cast; ring,
    sqrt_mul_self_cast]
  push_cast
  ring

/-- `a_x† a_x = n_x` on amplitudes. -/
lemma create_annihilate_self_apply (x : ι) (ψ : Amplitude ι) (n : ι → ℕ) :
    create x (annihilate x ψ) n = (n x : ℂ) * ψ n := by
  rw [create_apply, annihilate_apply]
  simp only [Function.update_self, Function.update_idem]
  rcases Nat.eq_zero_or_pos (n x) with h | h
  · simp [h]
  · have hk : n x - 1 + 1 = n x := Nat.sub_add_cancel h
    rw [hk, Function.update_eq_self, ← mul_assoc,
      show ((n x - 1 : ℕ) : ℝ) + 1 = ((n x : ℕ) : ℝ) by
        rw [← Nat.cast_succ, Nat.succ_eq_add_one, hk],
      sqrt_mul_self_cast]

lemma update_update_comm {x y : ι} (hxy : x ≠ y) (n : ι → ℕ) (a b : ℕ) :
    Function.update (Function.update n x a) y b = Function.update (Function.update n y b) x a :=
  Function.update_comm hxy a b n

/-- Operators on different modes commute: `a_x a_y† = a_y† a_x` for `x ≠ y`. -/
lemma annihilate_create_comm {x y : ι} (hxy : x ≠ y) :
    annihilate x * create y = create y * annihilate x := by
  ext ψ n
  simp only [mul_apply_eq_comp, annihilate_apply, create_apply, Function.update_of_ne hxy,
    Function.update_of_ne hxy.symm]
  rw [update_update_comm hxy]
  ring

/-- **Canonical commutation relation.** `[a_x, a_y†] = δ_{xy}`. -/
theorem annihilate_mul_create_sub (x y : ι) :
    annihilate x * create y - create y * annihilate x = if x = y then 1 else 0 := by
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl]
    ext ψ n
    simp only [LinearMap.sub_apply, Pi.sub_apply, mul_apply_eq_comp, annihilate_create_self_apply,
      create_annihilate_self_apply, one_apply_eq_self]
    ring
  · rw [ite_eq_right hxy, annihilate_create_comm hxy, sub_self]

/-- Annihilation operators commute. -/
lemma commute_annihilate (x y : ι) : Commute (annihilate (ι := ι) x) (annihilate y) := by
  by_cases hxy : x = y
  · subst hxy; exact Commute.refl _
  ext ψ n
  simp only [mul_apply_eq_comp, annihilate_apply, Function.update_of_ne hxy,
    Function.update_of_ne (Ne.symm hxy)]
  rw [update_update_comm hxy]
  ring

/-- Creation operators commute. -/
lemma commute_create (x y : ι) : Commute (create (ι := ι) x) (create y) := by
  by_cases hxy : x = y
  · subst hxy; exact Commute.refl _
  ext ψ n
  simp only [mul_apply_eq_comp, create_apply, Function.update_of_ne hxy,
    Function.update_of_ne (Ne.symm hxy)]
  rw [update_update_comm hxy]
  ring

/-!
## C. Number operators
-/

/-- The number operator `a_x† a_x` of mode `x`. -/
def number (x : ι) : Module.End ℂ (Amplitude ι) := create x * annihilate x

/-- The number operator multiplies by the occupation of the mode. -/
lemma number_apply (x : ι) (ψ : Amplitude ι) (n : ι → ℕ) : number x ψ n = (n x : ℂ) * ψ n :=
  create_annihilate_self_apply x ψ n

variable [Fintype ι]

/-- The vacuum, the amplitude concentrated on the empty occupation. -/
def vacuum : Amplitude ι := fun n => if n = 0 then 1 else 0

/-- Every annihilation operator kills the vacuum. -/
lemma annihilate_vacuum (x : ι) : annihilate x (vacuum (ι := ι)) = 0 := by
  ext n
  rw [annihilate_apply, vacuum, ite_eq_right]
  · simp
  · intro h
    have := congrFun h x
    simp at this


/-- The total number operator `𝒩 = Σ_x a_x† a_x`. -/
def totalNumber : Module.End ℂ (Amplitude ι) := ∑ x, number x

lemma totalNumber_apply (ψ : Amplitude ι) (n : ι → ℕ) :
    totalNumber ψ n = (∑ x, (n x : ℂ)) * ψ n := by
  simp [totalNumber, LinearMap.sum_apply, number_apply, Finset.sum_mul]

/-- Creating a particle raises the total number by one: `[𝒩, a_x†] = a_x†`. -/
lemma totalNumber_mul_create_sub (x : ι) :
    totalNumber * create x - create x * totalNumber = create (ι := ι) x := by
  ext ψ n
  simp only [LinearMap.sub_apply, Pi.sub_apply, mul_apply_eq_comp, totalNumber_apply, create_apply]
  rcases Nat.eq_zero_or_pos (n x) with h | h
  · simp [h]
  · have hs : ∑ y, (Function.update n x (n x - 1) y : ℂ) = (∑ y, (n y : ℂ)) - 1 := by
      rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ _ (mem_univ x),
        Function.update_self, sum_congr rfl fun y hy => by
          rw [Function.update_of_ne (ne_of_mem_erase hy)], Nat.cast_sub h]
      push_cast
      ring
    rw [hs]
    ring

/-- Annihilating a particle lowers the total number by one: `[𝒩, a_x] = -a_x`. -/
lemma totalNumber_mul_annihilate_sub (x : ι) :
    totalNumber * annihilate x - annihilate x * totalNumber = -annihilate (ι := ι) x := by
  ext ψ n
  simp only [LinearMap.sub_apply, Pi.sub_apply, LinearMap.neg_apply, Pi.neg_apply,
    mul_apply_eq_comp, totalNumber_apply,
    annihilate_apply]
  have hs : ∑ y, (Function.update n x (n x + 1) y : ℂ) = (∑ y, (n y : ℂ)) + 1 := by
    rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ _ (mem_univ x),
      Function.update_self, sum_congr rfl fun y hy => by
        rw [Function.update_of_ne (ne_of_mem_erase hy)]]
    push_cast
    ring
  rw [hs]
  ring

/-!
## D. Second quantization
-/

/-- The second quantization `dΓ(h) = Σ_{x,y} h_{xy} a_x† a_y` of a one-particle matrix. -/
def secondQuantization (h : Matrix ι ι ℂ) : Module.End ℂ (Amplitude ι) :=
  ∑ x, ∑ y, h x y • (create x * annihilate y)

/-- The total number operator is the second quantization of the identity. -/
lemma secondQuantization_one : secondQuantization (1 : Matrix ι ι ℂ) = totalNumber := by
  simp [secondQuantization, totalNumber, number, Matrix.one_apply, ite_smul]

/-- `dΓ(h)` moves a created particle with `h`: `[dΓ(h), a_z†] = Σ_x h_{xz} a_x†`. -/
lemma secondQuantization_mul_create_sub (h : Matrix ι ι ℂ) (z : ι) :
    secondQuantization h * create z - create z * secondQuantization h =
      ∑ x, h x z • create x := by
  have key : ∀ x y, create x * annihilate y * create z - create z * (create x * annihilate y) =
      create x * (annihilate y * create z - create z * annihilate y) := fun x y => by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, (commute_create z x).eq, mul_assoc (create x)]
    noncomm_ring
  rw [secondQuantization, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hy : ∀ y, h x y • (create x * annihilate y) * create z -
      create z * (h x y • (create x * annihilate y)) =
        if y = z then h x y • create x else 0 := fun y => by
    rw [smul_mul_assoc, mul_smul_comm]
    calc h x y • (create x * annihilate y * create z) -
          h x y • (create z * (create x * annihilate y))
        = h x y • (create x * annihilate y * create z - create z * (create x * annihilate y)) :=
          (smul_sub _ _ _).symm
      _ = h x y • (create x * if y = z then 1 else 0) := by
          rw [key, annihilate_mul_create_sub]
      _ = _ := by split_ifs <;> simp
  rw [sum_congr rfl fun y _ => hy y, Finset.sum_ite_eq']
  simp

/-- **Conservation of the particle number.** The second quantization of every one-particle
matrix commutes with the total number operator. -/
lemma commute_totalNumber_secondQuantization (h : Matrix ι ι ℂ) :
    Commute (totalNumber (ι := ι)) (secondQuantization h) := by
  have key : ∀ x y, totalNumber * (create x * annihilate y) =
      create x * annihilate y * totalNumber := fun x y => by
    have h1 := sub_eq_iff_eq_add.1 (totalNumber_mul_create_sub (ι := ι) x)
    have h2 : totalNumber * annihilate y + annihilate y = annihilate (ι := ι) y * totalNumber := by
      rw [← sub_eq_zero]
      have := totalNumber_mul_annihilate_sub (ι := ι) y
      rw [show totalNumber * annihilate y + annihilate y - annihilate y * totalNumber =
        (totalNumber * annihilate y - annihilate y * totalNumber) + annihilate (ι := ι) y by abel,
        this, neg_add_cancel]
    calc totalNumber * (create x * annihilate y) = totalNumber * create x * annihilate y :=
          (mul_assoc _ _ _).symm
      _ = create x * (totalNumber * annihilate y + annihilate y) := by
          rw [h1, add_mul, mul_assoc, mul_add, add_comm]
      _ = create x * annihilate y * totalNumber := by rw [h2, mul_assoc]
  simp only [Commute, SemiconjBy, secondQuantization, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc, key]

end ColdAtoms.FockSpace
