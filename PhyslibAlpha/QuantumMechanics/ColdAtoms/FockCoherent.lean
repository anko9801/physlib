/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.CoherentAverage
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.FockSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Coherent product states in the Fock space

The product states `z^{⊗M}` resolve the identity on the `M`-particle sector.

## i. Overview

The `M`-particle sector of the bosonic Fock space of the modes `ι` is spanned by the
occupation numbers `n` with `Σ_j n_j = M`. The product state `z^{⊗M}` of a vector `z ∈ ℂ^ι`
has the Fock amplitude `c_z(n) = √(M! / Π_j n_j!) Π_j z_j^{n_j}`. Annihilating one particle
in mode `x` gives `a_x c^{M+1}_z = √(M+1) z_x c^M_z`.

Averaging over the random vector of `ColdAtoms.CoherentAverage`, whose moments are those of a
complex Gaussian up to the degree `L - 1`, the amplitudes are orthogonal with the common norm
`M!`, `E[c̄_z(n) c_z(n')] = M! δ_{nn'}`, as long as `M < L`. Therefore every pair of
amplitudes on the sector satisfies `E[⟨c_z, f⟩‾ ⟨c_z, g⟩] = M! ⟨f, g⟩`: the coherent product
states resolve the identity on the sector.

## ii. Key results

- `FockCoherent.annihilate_cohAmp` lowers a coherent amplitude by one particle.
- `FockCoherent.average_star_cohAmp_mul` is the orthogonality of the coherent amplitudes.
- `FockCoherent.average_star_inner_mul_inner` is the resolution of the identity.

## iii. Table of contents

- A. The sectors of the Fock space
- B. Coherent amplitudes
- C. The resolution of the identity

## iv. References

- J. R. Klauder and B.-S. Skagerstam, *Coherent States*, World Scientific (1985).
- M. Lewin, P. T. Nam and N. Rougerie, *Remarks on the quantum de Finetti theorem for
  bosonic systems*, Appl. Math. Res. Express 2015, 48–63,
  https://doi.org/10.1093/amrx/abu006.
-/

@[expose] public noncomputable section

namespace ColdAtoms.FockCoherent

open Finset Set ColdAtoms.FockSpace ColdAtoms.CoherentAverage
open MeasureTheory hiding average

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-!
## A. The sectors of the Fock space
-/

/-- The occupation numbers of `M` particles. -/
def sector (ι : Type*) [Fintype ι] [DecidableEq ι] (M : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ => range (M + 1)).filter fun n => ∑ j, n j = M

lemma mem_sector {M : ℕ} {n : ι → ℕ} : n ∈ sector ι M ↔ ∑ j, n j = M := by
  refine ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨?_, h⟩⟩
  refine Fintype.mem_piFinset.2 fun j => mem_range.2 (Nat.lt_succ_of_le ?_)
  rw [← h]
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)

lemma le_of_mem_sector {M : ℕ} {n : ι → ℕ} (h : n ∈ sector ι M) (j : ι) : n j ≤ M := by
  rw [← mem_sector.1 h]
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)

/-- The inner product of two amplitudes on the `M`-particle sector. -/
def inner (M : ℕ) (f g : Amplitude ι) : ℂ := ∑ n ∈ sector ι M, star (f n) * g n

/-!
## B. Coherent amplitudes
-/

/-- The product of factorials `Π_j n_j!`. -/
def factorialProd (n : ι → ℕ) : ℕ := ∏ j, (n j).factorial

omit [DecidableEq ι] in
lemma factorialProd_pos (n : ι → ℕ) : 0 < factorialProd n :=
  prod_pos fun _ _ => Nat.factorial_pos _

/-- The Fock amplitude `√(M! / Π_j n_j!) Π_j z_j^{n_j}` of the product state `z^{⊗M}`. -/
def cohAmp (M : ℕ) (z : ι → ℂ) : Amplitude ι := fun n =>
  if ∑ j, n j = M then
    (Real.sqrt ((M.factorial : ℝ) / factorialProd n) : ℂ) * ∏ j, z j ^ n j
  else 0

lemma factorialProd_update (n : ι → ℕ) (x : ι) :
    factorialProd (Function.update n x (n x + 1)) = factorialProd n * (n x + 1) := by
  unfold factorialProd
  rw [← mul_prod_erase _ _ (mem_univ x), ← mul_prod_erase _ _ (mem_univ x),
    Function.update_self, Nat.factorial_succ]
  rw [prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]]
  ring

lemma sum_update (n : ι → ℕ) (x : ι) :
    ∑ j, Function.update n x (n x + 1) j = ∑ j, n j + 1 := by
  rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ _ (mem_univ x),
    Function.update_self]
  rw [sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]]
  ring

/-- **Annihilating a coherent product state.** `a_x c^{M+1}_z = √(M+1) z_x c^M_z`. -/
lemma annihilate_cohAmp (M : ℕ) (z : ι → ℂ) (x : ι) :
    annihilate x (cohAmp (M + 1) z) =
      ((Real.sqrt (M + 1) : ℂ) * z x) • cohAmp M z := by
  funext n
  rw [annihilate_apply, Pi.smul_apply, smul_eq_mul, cohAmp, cohAmp, sum_update]
  by_cases hn : ∑ j, n j = M
  · rw [ite_eq_left (by rw [hn]), ite_eq_left hn, factorialProd_update]
    have hprod : ∏ j, z j ^ Function.update n x (n x + 1) j = z x * ∏ j, z j ^ n j := by
      rw [← mul_prod_erase _ _ (mem_univ x), ← mul_prod_erase _ _ (mem_univ x),
        Function.update_self, prod_congr rfl fun j hj => by
          rw [Function.update_of_ne (ne_of_mem_erase hj)], pow_succ]
      ring
    rw [hprod]
    have hp : (0 : ℝ) < factorialProd n := by exact_mod_cast factorialProd_pos n
    have hsq : Real.sqrt (n x + 1) * Real.sqrt (((M + 1).factorial : ℝ) /
        ((factorialProd n * (n x + 1) : ℕ) : ℝ)) =
        Real.sqrt (M + 1) * Real.sqrt ((M.factorial : ℝ) / factorialProd n) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1
      push_cast
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    have hsq' : ((Real.sqrt (n x + 1) : ℝ) : ℂ) * ((Real.sqrt (((M + 1).factorial : ℝ) /
        ((factorialProd n * (n x + 1) : ℕ) : ℝ)) : ℝ) : ℂ) =
        ((Real.sqrt (M + 1) : ℝ) : ℂ) * ((Real.sqrt ((M.factorial : ℝ) / factorialProd n) : ℝ) :
          ℂ) := by
      exact_mod_cast hsq
    linear_combination (z x * ∏ j, z j ^ n j) * hsq'
  · rw [ite_eq_right (by omega), ite_eq_right hn]
    ring

/-!
## C. The resolution of the identity
-/

lemma average_const_mul (L : ℕ) (c : ℂ) (F : (ι → Fin L) → (ι → ℝ) → ℂ) :
    average L (fun ω r => c * F ω r) = c * average L F := by
  unfold average
  simp only [mul_left_comm _ c, integral_const_mul, ← mul_sum]

/-- The average is additive over finite sums of integrable functions. -/
lemma average_finset_sum {κ : Type*} (L : ℕ) (s : Finset κ)
    (F : κ → (ι → Fin L) → (ι → ℝ) → ℂ)
    (hF : ∀ i ∈ s, ∀ ω, Integrable (fun r : ι → ℝ => (∏ j, (Real.exp (-r j) : ℂ)) * F i ω r)
      (Measure.pi fun _ => volume.restrict (Ioi 0))) :
    average L (fun ω r => ∑ i ∈ s, F i ω r) = ∑ i ∈ s, average L (F i) := by
  have h : ∀ ω, ∫ r, (∏ j, (Real.exp (-r j) : ℂ)) * ∑ i ∈ s, F i ω r
      ∂(Measure.pi fun _ => volume.restrict (Ioi 0)) =
      ∑ i ∈ s, ∫ r, (∏ j, (Real.exp (-r j) : ℂ)) * F i ω r
        ∂(Measure.pi fun _ => volume.restrict (Ioi 0)) := fun ω => by
    simp only [mul_sum]
    exact MeasureTheory.integral_finsetSum s fun i hi => hF i hi ω
  unfold average
  simp only [h]
  simp only [mul_sum]
  rw [sum_comm]

/-- A product of two coherent amplitudes on the sector is a constant times a monomial. -/
lemma star_cohAmp_mul_cohAmp {M : ℕ} {n n' : ι → ℕ} (hn : n ∈ sector ι M)
    (hn' : n' ∈ sector ι M) (z : ι → ℂ) :
    star (cohAmp M z n) * cohAmp M z n' =
      ((Real.sqrt ((M.factorial : ℝ) / factorialProd n) : ℂ) *
        (Real.sqrt ((M.factorial : ℝ) / factorialProd n') : ℂ)) *
        ∏ j, z j ^ n' j * star (z j) ^ n j := by
  simp only [cohAmp, ite_eq_left (mem_sector.1 hn), ite_eq_left (mem_sector.1 hn'), star_mul',
    star_prod,
    star_pow, Complex.star_def, Complex.conj_ofReal]
  rw [prod_mul_distrib]
  ring

/-- **Orthogonality of the coherent amplitudes.** For `M < L`,
`E[c̄_z(n) c_z(n')] = M! δ_{nn'}` on the `M`-particle sector. -/
lemma average_star_cohAmp_mul {L M : ℕ} (hML : M < L) {n n' : ι → ℕ}
    (hn : n ∈ sector ι M) (hn' : n' ∈ sector ι M) :
    average L (fun ω r => star (cohAmp M (coherent L ω r) n) * cohAmp M (coherent L ω r) n') =
      if n = n' then (M.factorial : ℂ) else 0 := by
  have hs := mem_sector.1 hn
  have hs' := mem_sector.1 hn'
  set c := (Real.sqrt ((M.factorial : ℝ) / factorialProd n) : ℂ)
  set c' := (Real.sqrt ((M.factorial : ℝ) / factorialProd n') : ℂ)
  simp only [star_cohAmp_mul_cohAmp hn hn']
  rw [average_const_mul, average_monomial (by omega) n' n
    (fun j => (le_of_mem_sector hn' j).trans_lt hML)
    (fun j => (le_of_mem_sector hn j).trans_lt hML)]
  by_cases h : n = n'
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hp : (0 : ℝ) < factorialProd n := by exact_mod_cast factorialProd_pos n
    have : c * c = ((M.factorial : ℝ) / factorialProd n : ℝ) := by
      simp only [c]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    rw [this]
    push_cast
    unfold factorialProd at hp ⊢
    push_cast at hp ⊢
    have hp' : (∏ i, ((n i).factorial : ℂ)) ≠ 0 :=
      prod_ne_zero_iff.2 fun i _ => by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]

omit [DecidableEq ι] in
/-- The amplitudes of finitely many monomials are integrable against the random vector. -/
lemma integrable_monomial (L : ℕ) (a b : ι → ℕ) (ω : ι → Fin L) :
    Integrable (fun r : ι → ℝ => (∏ j, (Real.exp (-r j) : ℂ)) *
      ∏ j, coherent L ω r j ^ a j * star (coherent L ω r j) ^ b j)
      (Measure.pi fun _ => volume.restrict (Ioi 0)) := by
  have hpt : (fun r : ι → ℝ => (∏ j, (Real.exp (-r j) : ℂ)) *
      ∏ j, coherent L ω r j ^ a j * star (coherent L ω r j) ^ b j) =
      fun r => ∏ j, ((Real.exp (-r j) : ℂ) * (((Real.sqrt (r j) : ℂ) * root L ^ (ω j : ℕ)) ^ a j *
        star ((Real.sqrt (r j) : ℂ) * root L ^ (ω j : ℕ)) ^ b j)) := by
    funext r
    rw [← prod_mul_distrib]
    rfl
  rw [hpt]
  refine Integrable.fintype_prod (μ := fun _ => volume.restrict (Ioi (0 : ℝ)))
    (f := fun j t => (Real.exp (-t) : ℂ) * (((Real.sqrt t : ℂ) * root L ^ (ω j : ℕ)) ^ a j *
      star ((Real.sqrt t : ℂ) * root L ^ (ω j : ℕ)) ^ b j)) fun j => ?_
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (((a j : ℝ) + b j) / 2 + 1 - 1))
      (Ioi 0) := Real.GammaIntegral_convergent (by positivity)
  have hint' : Integrable (fun t : ℝ => ((Real.exp (-t) * t ^ (((a j : ℝ) + b j) / 2) : ℝ) :
      ℂ) * ((root L ^ (ω j : ℕ)) ^ a j * star (root L ^ (ω j : ℕ)) ^ b j))
      (volume.restrict (Ioi 0)) := by
    refine Integrable.mul_const ?_ _
    simp only [add_sub_cancel_right] at hint
    exact hint.ofReal
  refine hint'.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : (0 : ℝ) ≤ t := le_of_lt ht
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_pow, mul_pow]
  have hs : ((t ^ (((a j : ℝ) + b j) / 2) : ℝ) : ℂ) =
      ((Real.sqrt t : ℂ)) ^ a j * (Real.sqrt t : ℂ) ^ b j := by
    rw [← pow_add, ← Complex.ofReal_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul ht']
    congr 2
    push_cast
    ring
  simp only [Complex.ofReal_mul]
  rw [hs]
  push_cast
  ring

/-- **The resolution of the identity.** For amplitudes on the `M`-particle sector and
`M < L`, `E[⟨c_z, f⟩‾ ⟨c_z, g⟩] = M! ⟨f, g⟩`. -/
theorem average_star_inner_mul_inner {L M : ℕ} (hML : M < L) (f g : Amplitude ι) :
    average L (fun ω r => star (inner M (cohAmp M (coherent L ω r)) f) *
      inner M (cohAmp M (coherent L ω r)) g) = (M.factorial : ℂ) * inner M f g := by
  have hexp : ∀ ω r, star (inner M (cohAmp M (coherent L ω r)) f) *
      inner M (cohAmp M (coherent L ω r)) g =
      ∑ n ∈ sector ι M, ∑ n' ∈ sector ι M, star (f n) * g n' *
        (star (cohAmp M (coherent L ω r) n') * cohAmp M (coherent L ω r) n) := fun ω r => by
    simp only [inner, star_sum, star_mul', star_star, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => sum_congr rfl fun n' _ => ?_
    ring
  have hint : ∀ n ∈ sector ι M, ∀ n' ∈ sector ι M, ∀ ω : ι → Fin L,
      Integrable (fun r : ι → ℝ => (∏ j, (Real.exp (-r j) : ℂ)) * (star (f n) * g n' *
        (star (cohAmp M (coherent L ω r) n') * cohAmp M (coherent L ω r) n)))
        (Measure.pi fun _ => volume.restrict (Ioi 0)) := fun n hn n' hn' ω => by
    simp only [star_cohAmp_mul_cohAmp hn' hn]
    have := (integrable_monomial L n n' ω).const_mul (star (f n) * g n' *
      ((Real.sqrt ((M.factorial : ℝ) / factorialProd n') : ℂ) *
        (Real.sqrt ((M.factorial : ℝ) / factorialProd n) : ℂ)))
    refine this.congr (Filter.Eventually.of_forall fun r => ?_)
    simp only
    ring
  simp only [hexp]
  rw [average_finset_sum L _ _ fun n hn ω => by
    have := MeasureTheory.integrable_finsetSum (sector ι M) fun n' hn' => hint n hn n' hn' ω
    refine this.congr (Filter.Eventually.of_forall fun r => ?_)
    simp only [mul_sum]]
  rw [inner, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [average_finset_sum L _ _ fun n' hn' ω => hint n hn n' hn' ω]
  rw [sum_congr rfl fun n' hn' => by rw [average_const_mul, average_star_cohAmp_mul hML hn' hn]]
  simp only [mul_ite, mul_zero, sum_ite_eq', ite_eq_left hn]
  ring

end ColdAtoms.FockCoherent
