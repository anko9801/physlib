/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The finite de Finetti theorem for exchangeable laws

The first `k` of `N` exchangeable variables are close to a mixture of independent ones.

## i. Overview

Let `P` be a probability law of `N` random variables with values in a finite set `ι`,
invariant under every permutation of the variables. This is the diagonal, commuting case of a
bosonic `N`-particle state. The law of the first `k` variables is the same as the law of the
values at any `k` distinct indices, so it equals the average over `x ~ P` of the law of `k`
draws without replacement from the urn `x`. Drawing with replacement instead gives
independent variables with the empirical frequencies `#{j | x_j = u} / N`, so the iid mixture
`Σ_x P(x) Π_i #{j | x_j = y_i} / N` approximates the marginal.

Both urn laws are averages over maps `f : Fin k → Fin N` of the configuration `x ∘ f`: over
the injective maps without replacement, over all maps with replacement. Their `ℓ¹` distance is
at most twice the fraction of non-injective maps, which is
`1 - N (N-1) ⋯ (N-k+1) / N^k ≤ k (k-1) / (2N)`. This gives the bound `k (k-1) / N` of
Diaconis and Freedman, uniform in the number of values. The quantum de Finetti theorem for
non-commuting states needs the resolution of the identity on the symmetric subspace by
coherent states and is not proved here.

## ii. Key results

- `ClassicalDeFinetti.drawLaw_eq` shows that every `k` distinct indices have the same law.
- `ClassicalDeFinetti.marginal_eq_sum` writes the marginal as drawing without replacement.
- `ClassicalDeFinetti.one_sub_le` bounds the fraction of non-injective draws.
- `ClassicalDeFinetti.sum_abs_marginal_sub_iidMixture_le` is the finite de Finetti theorem.

## iii. Table of contents

- A. Exchangeable laws and their marginals
- B. Drawing from an urn
- C. Injective draws
- D. The finite de Finetti theorem

## iv. References

- P. Diaconis and D. Freedman, *Finite exchangeable sequences*, Ann. Probab. 8, 745–764
  (1980), https://doi.org/10.1214/aop/1176994663.
- D. Freedman, *A remark on the difference between sampling with and without replacement*,
  J. Amer. Statist. Assoc. 72, 681 (1977).
-/

@[expose] public noncomputable section

namespace ColdAtoms.ClassicalDeFinetti

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N k : ℕ}

/-!
## A. Exchangeable laws and their marginals
-/

/-- A law of `N` variables is exchangeable if relabeling the variables does not change it. -/
def IsExchangeable (P : (Fin N → ι) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) x, P (x ∘ σ) = P x

/-- The law of the values `x ∘ f` at the indices `f`. -/
def drawLaw (P : (Fin N → ι) → ℝ) (f : Fin k → Fin N) (y : Fin k → ι) : ℝ :=
  ∑ x, P x * if x ∘ f = y then 1 else 0

/-- The marginal law of the first `k` variables. -/
def marginal (P : (Fin N → ι) → ℝ) (hk : k ≤ N) (y : Fin k → ι) : ℝ :=
  drawLaw P (Fin.castLE hk) y

/-- The mixture of independent variables with the empirical frequencies of `x ~ P`. -/
def iidMixture (P : (Fin N → ι) → ℝ) (y : Fin k → ι) : ℝ :=
  ∑ x, P x * ∏ i, ((univ.filter fun j => x j = y i).card : ℝ) / N

/-- Two injective index maps differ by a permutation of the indices. -/
lemma exists_perm {f g : Fin k → Fin N} (hf : Function.Injective f)
    (hg : Function.Injective g) : ∃ σ : Equiv.Perm (Fin N), ∀ i, σ (f i) = g i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨Equiv.refl _, fun i => i.elim0⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set F : Fin N → Fin N := fun j => g (Function.invFun f j)
  have hF : ∀ i, F (f i) = g i := fun i => by
    simp only [F, Function.leftInverse_invFun hf i]
  have hinj : Set.InjOn F (univ.image f : Finset (Fin N)) := by
    intro a ha b hb hab
    simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    rw [hF, hF] at hab
    rw [hg hab]
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq (t := (univ : Finset (Fin N)))
    (by simp) (subset_univ _) hinj
  refine ⟨e.trans (Equiv.subtypeUnivEquiv mem_univ), fun i => ?_⟩
  rw [Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply, he _ (mem_image_of_mem f (mem_univ i)),
    hF]

/-- **Exchangeability.** Every `k` distinct indices carry the same law. -/
lemma drawLaw_eq {P : (Fin N → ι) → ℝ} (hP : IsExchangeable P) {f g : Fin k → Fin N}
    (hf : Function.Injective f) (hg : Function.Injective g) : drawLaw P f = drawLaw P g := by
  obtain ⟨σ, hσ⟩ := exists_perm hf hg
  funext y
  have hg' : g = σ ∘ f := funext fun i => (hσ i).symm
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl ι)) _ _ fun x => ?_
  have hx : (Equiv.arrowCongr σ (Equiv.refl ι)) x = x ∘ σ.symm := rfl
  have hc : (x ∘ σ.symm) ∘ g = x ∘ f := by
    funext i; simp [hg']
  rw [hx, hP, hc]

/-!
## B. Drawing from an urn
-/

/-- The number of index maps in `S` that read the values `y` from the configuration `x`. -/
def countDraws (x : Fin N → ι) (S : Finset (Fin k → Fin N)) (y : Fin k → ι) : ℝ :=
  ((S.filter fun f => x ∘ f = y).card : ℝ)

omit [Fintype ι] in
lemma countDraws_nonneg (x : Fin N → ι) (S : Finset (Fin k → Fin N)) (y : Fin k → ι) :
    0 ≤ countDraws x S y := Nat.cast_nonneg _

lemma sum_countDraws (x : Fin N → ι) (S : Finset (Fin k → Fin N)) :
    ∑ y, countDraws x S y = S.card := by
  simp only [countDraws]
  exact_mod_cast (card_eq_sum_card_fiberwise (s := S) (t := (univ : Finset (Fin k → ι)))
    (f := fun f => x ∘ f) (fun _ _ => mem_univ _)).symm

omit [Fintype ι] in
/-- Drawing with replacement gives independent values with the empirical frequencies. -/
lemma countDraws_univ (x : Fin N → ι) (y : Fin k → ι) :
    countDraws x univ y = ∏ i, ((univ.filter fun j => x j = y i).card : ℝ) := by
  have h : (univ.filter fun f : Fin k → Fin N => x ∘ f = y) =
      Fintype.piFinset fun i => univ.filter fun j => x j = y i := by
    ext f
    simp [funext_iff]
  rw [countDraws, h, Fintype.card_piFinset, Nat.cast_prod]

omit [Fintype ι] in
lemma countDraws_add (x : Fin N → ι) (y : Fin k → ι) (p : (Fin k → Fin N) → Prop)
    [DecidablePred p] :
    countDraws x (univ.filter p) y + countDraws x (univ.filter fun f => ¬ p f) y =
      countDraws x univ y := by
  simp only [countDraws, filter_filter]
  rw [← Nat.cast_add]
  congr 1
  rw [← card_filter_add_card_filter_not (s := univ.filter fun f => x ∘ f = y) (p := p),
    filter_filter, filter_filter]
  congr 2 <;> ext f <;> simp [and_comm]

/-!
## C. Injective draws
-/

/-- The injective index maps, the draws without replacement. -/
def injective (N k : ℕ) : Finset (Fin k → Fin N) := univ.filter Function.Injective

lemma card_injective (N k : ℕ) : (injective N k).card = N.descFactorial k := by
  rw [injective, ← Fintype.card_subtype,
    Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _), Fintype.card_embedding_eq]
  simp

/-- The descending factorial is at least `N^k - k (k-1)/2 N^(k-1)`. -/
lemma descFactorial_ge {N : ℕ} : ∀ {k : ℕ}, k ≤ N →
    (N : ℝ) ^ k - k * (k - 1) / 2 * N ^ (k - 1) ≤ N.descFactorial k
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := descFactorial_ge (N := N) (k := k) (by omega)
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (show k ≤ N by omega)]
    have hNk : (k : ℝ) ≤ N := by exact_mod_cast (by omega : k ≤ N)
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    have hpow : (N : ℝ) ^ k = N * N ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk0]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hp : (0 : ℝ) ≤ N ^ (k - 1) := by positivity
    have hdf : (0 : ℝ) ≤ N.descFactorial k := Nat.cast_nonneg _
    have hpow2 : (N : ℝ) ^ (k + 1) = N * (N * N ^ (k - 1)) := by rw [pow_succ', hpow]
    rw [hpow] at ih
    rw [hpow2]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    have hmul := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hNk)
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (k : ℝ)) (sub_nonneg.2 hk1)) hp]

/-- The fraction of non-injective draws is at most `k (k-1) / (2N)`. -/
lemma one_sub_le {N k : ℕ} (hk : k ≤ N) (hN : 0 < N) :
    1 - (injective N k).card / (N : ℝ) ^ k ≤ k * (k - 1) / (2 * N) := by
  have hpos : (0 : ℝ) < (N : ℝ) ^ k := by positivity
  rw [card_injective, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hpos]
  have h := descFactorial_ge (N := N) hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  have hpow : (N : ℝ) ^ k = N * N ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk0]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  calc (1 - k * (k - 1) / (2 * N)) * (N : ℝ) ^ k
      = (N : ℝ) ^ k - k * (k - 1) / 2 * N ^ (k - 1) := by
        rw [hpow]; field_simp
    _ ≤ _ := h

/-!
## D. The finite de Finetti theorem
-/

/-- **Drawing without replacement.** The marginal of an exchangeable law is the average over
`x ~ P` of the law of `k` draws without replacement from `x`. -/
lemma marginal_eq_sum {P : (Fin N → ι) → ℝ} (hP : IsExchangeable P) (hk : k ≤ N)
    (y : Fin k → ι) :
    marginal P hk y = ∑ x, P x * (countDraws x (injective N k) y / (injective N k).card) := by
  have hpos : (0 : ℝ) < (injective N k).card := by
    rw [card_injective]; exact_mod_cast Nat.descFactorial_pos.2 hk
  have hsum : ((injective N k).card : ℝ) * marginal P hk y =
      ∑ x, P x * countDraws x (injective N k) y := by
    calc ((injective N k).card : ℝ) * marginal P hk y
        = ∑ _f ∈ injective N k, marginal P hk y := by rw [sum_const, nsmul_eq_mul]
      _ = ∑ f ∈ injective N k, drawLaw P f y := sum_congr rfl fun f hf =>
          congrFun (drawLaw_eq hP (Fin.castLE_injective hk) (mem_filter.1 hf).2) y
      _ = _ := ?_
    simp only [drawLaw]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum, sum_boole]
    rfl
  have e : ∑ x, P x * (countDraws x (injective N k) y / (injective N k).card) =
      (∑ x, P x * countDraws x (injective N k) y) / (injective N k).card := by
    rw [Finset.sum_div]
    exact sum_congr rfl fun x _ => by ring
  rw [e, ← hsum, mul_div_cancel_left₀ _ hpos.ne']

/-- The `ℓ¹` distance between drawing without and with replacement from one urn. -/
lemma sum_abs_sub_le (x : Fin N → ι) (hk : k ≤ N) (hN : 0 < N) :
    ∑ y, |countDraws x (injective N k) y / (injective N k).card -
        countDraws x univ y / (N : ℝ) ^ k| ≤
      2 * (1 - (injective N k).card / (N : ℝ) ^ k) := by
  have hI : (0 : ℝ) < (injective N k).card := by
    rw [card_injective]; exact_mod_cast Nat.descFactorial_pos.2 hk
  have hM : (0 : ℝ) < (N : ℝ) ^ k := by positivity
  have hIM : ((injective N k).card : ℝ) ≤ (N : ℝ) ^ k := by
    have := card_le_univ (injective N k)
    simp only [Fintype.card_fun, Fintype.card_fin] at this
    exact_mod_cast this
  have hJ : ((univ.filter fun f : Fin k → Fin N => ¬ Function.Injective f).card : ℝ) =
      (N : ℝ) ^ k - (injective N k).card := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin k → Fin N)))
      (p := Function.Injective)
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin] at this
    rw [eq_sub_iff_add_eq, add_comm, injective]
    exact_mod_cast this
  have hd : 0 ≤ 1 / ((injective N k).card : ℝ) - 1 / (N : ℝ) ^ k := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hI hIM
  have hterm : ∀ y, |countDraws x (injective N k) y / (injective N k).card -
      countDraws x univ y / (N : ℝ) ^ k| ≤
        countDraws x (injective N k) y * (1 / (injective N k).card - 1 / (N : ℝ) ^ k) +
          countDraws x (univ.filter fun f => ¬ Function.Injective f) y / (N : ℝ) ^ k :=
    fun y => by
      have e : countDraws x univ y = countDraws x (injective N k) y +
          countDraws x (univ.filter fun f => ¬ Function.Injective f) y :=
        (countDraws_add x y Function.Injective).symm
      have h1 := countDraws_nonneg x (injective N k) y
      have h2 := countDraws_nonneg x (univ.filter fun f => ¬ Function.Injective f) y
      rw [e, show ∀ a b I M : ℝ, a / I - (a + b) / M = a * (1 / I - 1 / M) - b / M from
        fun a b I M => by ring]
      refine (abs_sub _ _).trans (le_of_eq ?_)
      rw [abs_of_nonneg (mul_nonneg h1 hd), abs_of_nonneg (div_nonneg h2 hM.le)]
  refine (sum_le_sum fun y _ => hterm y).trans_eq ?_
  rw [sum_add_distrib, ← sum_mul, ← Finset.sum_div, sum_countDraws, sum_countDraws, hJ]
  field_simp
  ring

/-- **The finite de Finetti theorem** (Diaconis–Freedman). For an exchangeable probability
law of `N` variables and `k ≤ N`, the law of the first `k` variables is within `k (k-1) / N`
in `ℓ¹` of the mixture of independent variables with the empirical frequencies. -/
theorem sum_abs_marginal_sub_iidMixture_le {P : (Fin N → ι) → ℝ} (hP : IsExchangeable P)
    (hnn : ∀ x, 0 ≤ P x) (hsum : ∑ x, P x = 1) (hk : k ≤ N) (hN : 0 < N) :
    ∑ y, |marginal P hk y - iidMixture P y| ≤ k * (k - 1) / N := by
  have hiid : ∀ y, iidMixture P y = ∑ x, P x * (countDraws x univ y / (N : ℝ) ^ k) := fun y => by
    refine sum_congr rfl fun x _ => ?_
    rw [countDraws_univ, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  have hd : ∀ y, |marginal P hk y - iidMixture P y| ≤ ∑ x, P x *
      |countDraws x (injective N k) y / (injective N k).card -
        countDraws x univ y / (N : ℝ) ^ k| := fun y => by
    rw [marginal_eq_sum hP hk, hiid, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hnn x)]
  refine (sum_le_sum fun y _ => hd y).trans ?_
  rw [sum_comm]
  calc ∑ x, ∑ y, P x * |countDraws x (injective N k) y / (injective N k).card -
          countDraws x univ y / (N : ℝ) ^ k|
      ≤ ∑ x, P x * (k * (k - 1) / N) := sum_le_sum fun x _ => by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (hnn x)
        refine (sum_abs_sub_le x hk hN).trans ?_
        have := one_sub_le hk hN
        have hN' : (0 : ℝ) < N := by exact_mod_cast hN
        calc 2 * (1 - (injective N k).card / (N : ℝ) ^ k) ≤ 2 * (k * (k - 1) / (2 * N)) := by
              linarith
          _ = k * (k - 1) / N := by field_simp
    _ = k * (k - 1) / N := by rw [← sum_mul, hsum, one_mul]

end ColdAtoms.ClassicalDeFinetti
