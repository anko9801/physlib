/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.FockCoherent
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The quantum de Finetti theorem in Fock space

The `k`-body density matrix of `N` bosons is close to a mixture of product states.

## i. Overview

Let `Ψ` be a normalized state of `N` bosons in `d` modes, written as an amplitude on the
`N`-particle sector of `ColdAtoms.FockSpace`. Its `k`-body density matrix is the normally
ordered Gram matrix `γ(x, y) = ⟨a_y Ψ, a_x Ψ⟩`, where `a_x = a_{x_{k-1}} ⋯ a_{x_0}` for a
multi-index `x ∈ ι^k`. Its lower symbol is the anti-normally ordered matrix
`α(x, y) = ⟨a_x† Ψ, a_y† Ψ⟩`. The traces are `Tr γ = N (N-1) ⋯ (N-k+1)` and
`Tr α = (N+d) ⋯ (N+d+k-1)`.

The coherent product states of `ColdAtoms.FockCoherent` turn `a_x†` into a multiplication:
`⟨c_z^{N+k}, a_x† Ψ⟩ = κ z̄_x ⟨c_z^N, Ψ⟩`. Hence
`α(x, y) = E[|⟨c_z^N, Ψ⟩|² z_x z̄_y] / N!`, a probability mixture of the product states
`|u^{⊗k}⟩⟨u^{⊗k}|` with `u = z / ‖z‖`.

The key inequality is `γ ≤ α`, that is `‖B Ψ‖² ≤ ‖B† Ψ‖²` for every polynomial
`B = Σ_x f(x) a_x` in the annihilation operators. Instead of a Wick expansion it follows from
the Cauchy–Schwarz inequality for the coherent average, as for Toeplitz operators: in the
coherent representation `B†` multiplies by the conjugate symbol `φ̄`, so
`⟨B Ψ, B Ψ⟩ = ⟨B† B Ψ, Ψ⟩ = E[φ ⟨c_z, B Ψ⟩‾ ⟨c_z, Ψ⟩] · const ≤ ‖B Ψ‖ ‖B† Ψ‖`.

With the weight `w = Tr γ / Tr α`, the normalized matrices satisfy `α̂ - w γ̂ ⪰ 0`. Therefore
`γ̂ - α̂ = (1 - w) γ̂ - P` with `P ⪰ 0` and `Tr P = 1 - w`, and the trace norm of `γ̂ - α̂` is
at most `2 (1 - w) ≤ 2 k (d + k - 1) / N`. For `k ≤ d + 1` this is the bound `4 k d / N` of
Christandl, König, Mitchison and Renner. The constant matches the anti-Wick route of
Lewin, Nam and Rougerie, Remark 2.3; their sharper `2 k d / (N - k d)` uses the uniform
measure on the sphere instead.

## ii. Key results

- `QuantumDeFinetti.normSq_average_le` is the Cauchy–Schwarz inequality for the coherent
  average.
- `QuantumDeFinetti.inner_annihilationPoly_le` is `B† B ≤ B B†` on a sector.
- `QuantumDeFinetti.posSemidef_antiMatrix_sub` is `α - γ ⪰ 0`.
- `QuantumDeFinetti.trace_densityMatrix` and `QuantumDeFinetti.trace_antiMatrix` give the
  traces.
- `QuantumDeFinetti.lowerSymbolState_eq_mixture` writes `α̂` as a mixture of product states.
- `QuantumDeFinetti.quantum_deFinetti` is the quantum de Finetti theorem.

## iii. Table of contents

- A. Functions of polynomial growth and the Cauchy–Schwarz inequality
- B. Products of creation and annihilation operators
- C. Anti-normal order dominates normal order
- D. Reduced density matrices and their traces
- E. The coherent representation of the anti-normally ordered matrix
- F. The error decomposition
- G. The lower symbol and the quantum de Finetti theorem

## iv. References

- M. Christandl, R. König, G. Mitchison and R. Renner, *One-and-a-half quantum de Finetti
  theorems*, Commun. Math. Phys. 273, 473–498 (2007),
  https://doi.org/10.1007/s00220-007-0189-3.
- M. Lewin, P. T. Nam and N. Rougerie, *Remarks on the quantum de Finetti theorem for
  bosonic systems*, Appl. Math. Res. Express 2015, 48–63,
  https://doi.org/10.1093/amrx/abu006.
-/

@[expose] public noncomputable section

namespace ColdAtoms.QuantumDeFinetti

open Finset Set ColdAtoms.FockSpace ColdAtoms.CoherentAverage ColdAtoms.FockCoherent
open MeasureTheory hiding average
open scoped Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-!
## A. Functions of polynomial growth and the Cauchy–Schwarz inequality
-/

/-- A continuous function of the intensities with polynomial growth. -/
def Tame (F : (ι → ℝ) → ℂ) : Prop :=
  Continuous F ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ, ∀ r, ‖F r‖ ≤ C * ∏ j, (1 + |r j|) ^ D

omit [DecidableEq ι] in
lemma one_le_prod_pow (r : ι → ℝ) (D : ℕ) : 1 ≤ ∏ j, (1 + |r j|) ^ D := by
  calc (1 : ℝ) = ∏ _j : ι, (1 : ℝ) := by simp
    _ ≤ ∏ j, (1 + |r j|) ^ D := by
        gcongr with j
        exact one_le_pow₀ (by linarith [abs_nonneg (r j)])

omit [DecidableEq ι] in
lemma prod_pow_le_prod_pow (r : ι → ℝ) {D E : ℕ} (h : D ≤ E) :
    ∏ j, (1 + |r j|) ^ D ≤ ∏ j, (1 + |r j|) ^ E := by
  gcongr with j
  · linarith [abs_nonneg (r j)]

omit [DecidableEq ι] in
lemma tame_const (c : ℂ) : Tame (ι := ι) fun _ => c :=
  ⟨continuous_const, ‖c‖, norm_nonneg _, 0, fun r => by simp⟩

omit [DecidableEq ι] in
lemma Tame.add {F G : (ι → ℝ) → ℂ} (hF : Tame F) (hG : Tame G) : Tame fun r => F r + G r := by
  obtain ⟨hFc, C, hC, D, hD⟩ := hF
  obtain ⟨hGc, C', hC', D', hD'⟩ := hG
  refine ⟨hFc.add hGc, C + C', by positivity, D + D', fun r => ?_⟩
  have h1 := prod_pow_le_prod_pow r (Nat.le_add_right D D')
  have h2 := prod_pow_le_prod_pow r (Nat.le_add_left D' D)
  calc ‖F r + G r‖ ≤ ‖F r‖ + ‖G r‖ := norm_add_le _ _
    _ ≤ C * ∏ j, (1 + |r j|) ^ D + C' * ∏ j, (1 + |r j|) ^ D' := add_le_add (hD r) (hD' r)
    _ ≤ C * ∏ j, (1 + |r j|) ^ (D + D') + C' * ∏ j, (1 + |r j|) ^ (D + D') :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hC) (mul_le_mul_of_nonneg_left h2 hC')
    _ = (C + C') * ∏ j, (1 + |r j|) ^ (D + D') := by ring

omit [DecidableEq ι] in
lemma Tame.mul {F G : (ι → ℝ) → ℂ} (hF : Tame F) (hG : Tame G) : Tame fun r => F r * G r := by
  obtain ⟨hFc, C, hC, D, hD⟩ := hF
  obtain ⟨hGc, C', hC', D', hD'⟩ := hG
  refine ⟨hFc.mul hGc, C * C', by positivity, D + D', fun r => ?_⟩
  rw [norm_mul]
  calc ‖F r‖ * ‖G r‖ ≤ (C * ∏ j, (1 + |r j|) ^ D) * (C' * ∏ j, (1 + |r j|) ^ D') :=
        mul_le_mul (hD r) (hD' r) (norm_nonneg _) (by positivity)
    _ = C * C' * ∏ j, (1 + |r j|) ^ (D + D') := by
        simp only [pow_add, prod_mul_distrib]; ring

omit [DecidableEq ι] in
lemma Tame.star {F : (ι → ℝ) → ℂ} (hF : Tame F) : Tame fun r => star (F r) := by
  obtain ⟨hFc, C, hC, D, hD⟩ := hF
  exact ⟨continuous_star.comp hFc, C, hC, D, fun r => by rw [norm_star]; exact hD r⟩

omit [DecidableEq ι] in
lemma tame_sum {κ : Type*} (s : Finset κ) {F : κ → (ι → ℝ) → ℂ} (hF : ∀ i ∈ s, Tame (F i)) :
    Tame fun r => ∑ i ∈ s, F i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tame_const (ι := ι) 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hF a (mem_insert_self a s)).add (ih fun i hi => hF i (mem_insert_of_mem hi))

omit [DecidableEq ι] in
lemma tame_prod {κ : Type*} (s : Finset κ) {F : κ → (ι → ℝ) → ℂ} (hF : ∀ i ∈ s, Tame (F i)) :
    Tame fun r => ∏ i ∈ s, F i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tame_const (ι := ι) 1
  | insert a s ha ih =>
    simp only [prod_insert ha]
    exact (hF a (mem_insert_self a s)).mul (ih fun i hi => hF i (mem_insert_of_mem hi))

omit [DecidableEq ι] in
lemma Tame.pow {F : (ι → ℝ) → ℂ} (hF : Tame F) (n : ℕ) : Tame fun r => F r ^ n := by
  simpa using tame_prod (range n) (F := fun _ => F) fun _ _ => hF

lemma tame_sqrt (j : ι) : Tame (ι := ι) fun r => (Real.sqrt (r j) : ℂ) := by
  refine ⟨Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_apply j)),
    1, zero_le_one, 1, fun r => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul]
  have hs : Real.sqrt (r j) ≤ 1 + |r j| := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [le_abs_self (r j), abs_nonneg (r j)]⟩
  calc Real.sqrt (r j) ≤ 1 + |r j| := hs
    _ = (1 + |r j|) ^ 1 := (pow_one _).symm
    _ ≤ ∏ i, (1 + |r i|) ^ 1 := by
        rw [← mul_prod_erase _ _ (mem_univ j)]
        refine le_mul_of_one_le_right (by positivity) ?_
        calc (1 : ℝ) = ∏ _i ∈ univ.erase j, (1 : ℝ) := by simp
          _ ≤ ∏ i ∈ univ.erase j, (1 + |r i|) ^ 1 := by
              gcongr with i
              simp [abs_nonneg]

lemma tame_coherent (L : ℕ) (ω : ι → Fin L) (j : ι) :
    Tame fun r => coherent L ω r j :=
  (tame_sqrt j).mul (tame_const _)

omit [Fintype ι] [DecidableEq ι] in
lemma integrableOn_exp_mul_pow (D : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * (1 + |t|) ^ D) (Ioi 0) := by
  have hterm : ∀ m ∈ range (D + 1), IntegrableOn
      (fun t : ℝ => Real.exp (-t) * t ^ m * (D.choose m : ℝ)) (Ioi 0) := fun m _ => by
    have h := Real.GammaIntegral_convergent (s := (m : ℝ) + 1) (by positivity)
    simp only [add_sub_cancel_right, Real.rpow_natCast] at h
    exact h.mul_const _
  have hsum : IntegrableOn (fun t : ℝ => ∑ m ∈ range (D + 1),
      Real.exp (-t) * t ^ m * (D.choose m : ℝ)) (Ioi 0) := MeasureTheory.integrable_finsetSum _ hterm
  refine hsum.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp only [Set.mem_Ioi] at ht
  rw [abs_of_pos ht, add_comm 1 t, add_pow, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  ring

omit [DecidableEq ι] in
/-- A tame function is integrable against the exponential weights. -/
lemma Tame.integrable {F : (ι → ℝ) → ℂ} (hF : Tame F) :
    Integrable (fun r : ι → ℝ => (∏ j, (Real.exp (-r j) : ℂ)) * F r)
      (Measure.pi fun _ => volume.restrict (Ioi 0)) := by
  obtain ⟨hFc, C, hC, D, hD⟩ := hF
  have hg : Integrable (fun r : ι → ℝ => C * ∏ j, (Real.exp (-r j) * (1 + |r j|) ^ D))
      (Measure.pi fun _ => volume.restrict (Ioi 0)) :=
    (Integrable.fintype_prod (f := fun _ t => Real.exp (-t) * (1 + |t|) ^ D)
      fun _ => integrableOn_exp_mul_pow D).const_mul C
  refine hg.mono' ?_ (Filter.Eventually.of_forall fun r => ?_)
  · have hw : Continuous fun r : ι → ℝ => ∏ j, (Real.exp (-r j) : ℂ) := by fun_prop
    exact (hw.mul hFc).aestronglyMeasurable
  · rw [norm_mul, norm_prod]
    simp only [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc (∏ j, Real.exp (-r j)) * ‖F r‖ ≤ (∏ j, Real.exp (-r j)) * (C * ∏ j, (1 + |r j|) ^ D) :=
          mul_le_mul_of_nonneg_left (hD r) (by positivity)
      _ = C * ∏ j, (Real.exp (-r j) * (1 + |r j|) ^ D) := by rw [prod_mul_distrib]; ring

lemma average_add (L : ℕ) {F G : (ι → Fin L) → (ι → ℝ) → ℂ} (hF : ∀ ω, Tame (F ω))
    (hG : ∀ ω, Tame (G ω)) :
    average L (fun ω r => F ω r + G ω r) = average L F + average L G := by
  unfold average
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun ω _ => ?_
  simp only [mul_add]
  exact integral_add (hF ω).integrable (hG ω).integrable

lemma average_star (L : ℕ) (F : (ι → Fin L) → (ι → ℝ) → ℂ) :
    average L (fun ω r => star (F ω r)) = star (average L F) := by
  unfold average
  rw [star_mul', star_sum]
  congr 1
  · simp
  · refine sum_congr rfl fun ω _ => ?_
    rw [Complex.star_def, ← integral_conj]
    congr 1
    funext r
    rw [map_mul, map_prod]
    simp only [Complex.conj_ofReal]

/-- The average of a nonnegative function is a nonnegative real number. -/
lemma average_ofReal (L : ℕ) (g : (ι → Fin L) → (ι → ℝ) → ℝ) (hg : ∀ ω r, 0 ≤ g ω r) :
    ∃ x : ℝ, 0 ≤ x ∧ average L (fun ω r => (g ω r : ℂ)) = x := by
  refine ⟨((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ ω, ∫ r, (∏ j, Real.exp (-r j)) * g ω r
    ∂(Measure.pi fun _ => volume.restrict (Ioi 0)), ?_, ?_⟩
  · exact mul_nonneg (by positivity) (sum_nonneg fun ω _ =>
      integral_nonneg fun r => mul_nonneg (by positivity) (hg ω r))
  · unfold average
    push_cast
    congr 1
    refine sum_congr rfl fun ω _ => ?_
    rw [← integral_complex_ofReal]
    push_cast
    rfl

lemma average_star_mul_self (L : ℕ) (F : (ι → Fin L) → (ι → ℝ) → ℂ) :
    ∃ x : ℝ, 0 ≤ x ∧ average L (fun ω r => star (F ω r) * F ω r) = x := by
  obtain ⟨x, hx, h⟩ := average_ofReal L (fun ω r => Complex.normSq (F ω r))
    fun ω r => Complex.normSq_nonneg _
  refine ⟨x, hx, ?_⟩
  rw [← h]
  congr 1
  funext ω r
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]

/-- **The Cauchy–Schwarz inequality for the coherent average.** -/
lemma normSq_average_le (L : ℕ) {u v : (ι → Fin L) → (ι → ℝ) → ℂ} (hu : ∀ ω, Tame (u ω))
    (hv : ∀ ω, Tame (v ω)) :
    Complex.normSq (average L fun ω r => star (u ω r) * v ω r) ≤
      (average L fun ω r => star (u ω r) * u ω r).re *
        (average L fun ω r => star (v ω r) * v ω r).re := by
  obtain ⟨a, ha, hau⟩ := average_star_mul_self L u
  obtain ⟨c, hc, hcv⟩ := average_star_mul_self L v
  set b := average L fun ω r => star (u ω r) * v ω r
  rw [hau, hcv, Complex.ofReal_re, Complex.ofReal_re]
  -- the norm of `u + μ v` for every complex `μ`
  have hq : ∀ μ : ℂ, 0 ≤ a + 2 * (μ * b).re + Complex.normSq μ * c := fun μ => by
    obtain ⟨x, hx, hxe⟩ := average_star_mul_self L fun ω r => u ω r + μ * v ω r
    have hexp : (fun ω r => star (u ω r + μ * v ω r) * (u ω r + μ * v ω r)) =
        fun ω r => (star (u ω r) * u ω r + μ * (star (u ω r) * v ω r)) +
          (star μ * star (star (u ω r) * v ω r) + (star μ * μ) * (star (v ω r) * v ω r)) := by
      funext ω r
      simp only [star_add, star_mul', star_star]
      ring
    have tuu : ∀ ω, Tame fun r => star (u ω r) * u ω r := fun ω => (hu ω).star.mul (hu ω)
    have tuv : ∀ ω, Tame fun r => star (u ω r) * v ω r := fun ω => (hu ω).star.mul (hv ω)
    have tvv : ∀ ω, Tame fun r => star (v ω r) * v ω r := fun ω => (hv ω).star.mul (hv ω)
    rw [hexp, average_add L (fun ω => (tuu ω).add ((tame_const μ).mul (tuv ω)))
      (fun ω => ((tame_const _).mul (tuv ω).star).add ((tame_const _).mul (tvv ω))),
      average_add L tuu (fun ω => (tame_const μ).mul (tuv ω)),
      average_add L (fun ω => (tame_const _).mul (tuv ω).star)
        (fun ω => (tame_const _).mul (tvv ω)),
      FockCoherent.average_const_mul, FockCoherent.average_const_mul,
      FockCoherent.average_const_mul, average_star, hau, hcv] at hxe
    have hre := congrArg Complex.re hxe
    simp only [Complex.add_re, Complex.ofReal_re] at hre
    have h1 : (star μ * star b).re = (μ * b).re := by
      rw [← star_mul', Complex.star_def, Complex.conj_re, mul_comm]
    have h2 : (star μ * μ * (c : ℂ)).re = Complex.normSq μ * c := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
      simp
    rw [h1, h2] at hre
    linarith
  by_cases hc0 : c = 0
  · subst hc0
    by_contra hneg
    push Not at hneg
    have hb : 0 < Complex.normSq b := by nlinarith
    have := hq (-(((a + 1) / (2 * Complex.normSq b) : ℝ) : ℂ) * star b)
    have hmb : (-(((a + 1) / (2 * Complex.normSq b) : ℝ) : ℂ) * star b * b).re =
        -((a + 1) / (2 * Complex.normSq b)) * Complex.normSq b := by
      rw [mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hmb] at this
    field_simp at this
    nlinarith
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have := hq (-((c⁻¹ : ℝ) : ℂ) * star b)
    have hmb : (-((c⁻¹ : ℝ) : ℂ) * star b * b).re = -c⁻¹ * Complex.normSq b := by
      rw [mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hnm : Complex.normSq (-((c⁻¹ : ℝ) : ℂ) * star b) = c⁻¹ ^ 2 * Complex.normSq b := by
      rw [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofReal, Complex.star_def,
        Complex.normSq_conj]
      ring
    rw [hmb, hnm] at this
    have : 0 ≤ a * c - Complex.normSq b := by
      have h := mul_nonneg this hcpos.le
      field_simp at h
      nlinarith [h]
    linarith

/-!
## B. Products of creation and annihilation operators
-/

/-- The product of annihilation operators `a_{x_{k-1}} ⋯ a_{x_0}`. -/
def annihilates : {k : ℕ} → (Fin k → ι) → Module.End ℂ (Amplitude ι)
  | 0, _ => 1
  | _ + 1, x => annihilates (Fin.tail x) * annihilate (x 0)

/-- The product of creation operators `a_{x_0}† ⋯ a_{x_{k-1}}†`. -/
def creates : {k : ℕ} → (Fin k → ι) → Module.End ℂ (Amplitude ι)
  | 0, _ => 1
  | _ + 1, x => create (x 0) * creates (Fin.tail x)

lemma star_inner (M : ℕ) (f g : Amplitude ι) : star (FockCoherent.inner M f g) = FockCoherent.inner M g f := by
  simp only [FockCoherent.inner, star_sum, star_mul', star_star]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma inner_sum_right {κ : Type*} (M : ℕ) (s : Finset κ) (f : Amplitude ι)
    (g : κ → Amplitude ι) : FockCoherent.inner M f (∑ i ∈ s, g i) = ∑ i ∈ s, FockCoherent.inner M f (g i) := by
  simp only [FockCoherent.inner, Finset.sum_apply, mul_sum]
  exact sum_comm

lemma inner_sum_left {κ : Type*} (M : ℕ) (s : Finset κ) (f : κ → Amplitude ι)
    (g : Amplitude ι) : FockCoherent.inner M (∑ i ∈ s, f i) g = ∑ i ∈ s, FockCoherent.inner M (f i) g := by
  simp only [FockCoherent.inner, Finset.sum_apply, star_sum, sum_mul]
  exact sum_comm

lemma inner_smul_right (M : ℕ) (c : ℂ) (f g : Amplitude ι) :
    FockCoherent.inner M f (c • g) = c * FockCoherent.inner M f g := by
  simp only [FockCoherent.inner, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma inner_smul_left (M : ℕ) (c : ℂ) (f g : Amplitude ι) :
    FockCoherent.inner M (c • f) g = star c * FockCoherent.inner M f g := by
  simp only [FockCoherent.inner, Pi.smul_apply, smul_eq_mul, star_mul', mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The FockCoherent.inner product of an amplitude with itself is a nonnegative real number. -/
lemma inner_self (M : ℕ) (f : Amplitude ι) : ∃ q : ℝ, 0 ≤ q ∧ FockCoherent.inner M f f = q :=
  ⟨∑ n ∈ sector ι M, Complex.normSq (f n), sum_nonneg fun _ _ => Complex.normSq_nonneg _, by
    simp only [FockCoherent.inner, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
    rfl⟩

/-- Adding one particle to mode `y`. -/
lemma up_mem_sector {M : ℕ} {m : ι → ℕ} (hm : m ∈ sector ι M) (y : ι) :
    Function.update m y (m y + 1) ∈ sector ι (M + 1) :=
  mem_sector.2 (by rw [sum_update, mem_sector.1 hm])

omit [Fintype ι] in
lemma up_injective (y : ι) : Function.Injective fun m : ι → ℕ => Function.update m y (m y + 1) := by
  intro m m' h
  have hy := congrFun h y
  simp only [Function.update_self, add_left_inj] at hy
  funext j
  by_cases hj : j = y
  · subst hj; exact hy
  · have := congrFun h j
    simpa [Function.update_of_ne hj] using this

/-- **Adjointness of creation and annihilation between sectors.**
`⟨f, a_y† g⟩_{M+1} = ⟨a_y f, g⟩_M`. -/
lemma inner_create (M : ℕ) (y : ι) (f g : Amplitude ι) :
    FockCoherent.inner (M + 1) f (create y g) = FockCoherent.inner M (annihilate y f) g := by
  set h : (ι → ℕ) → ℂ := fun n => star (f n) * create y g n
  have himage : (sector ι M).image (fun m => Function.update m y (m y + 1)) ⊆ sector ι (M + 1) :=
    fun n hn => by
      obtain ⟨m, hm, rfl⟩ := mem_image.1 hn
      exact up_mem_sector hm y
  have hzero : ∀ n ∈ sector ι (M + 1),
      n ∉ (sector ι M).image (fun m => Function.update m y (m y + 1)) → h n = 0 := by
    intro n hn hni
    have hny : n y = 0 := by
      by_contra hne
      apply hni
      refine mem_image.2 ⟨Function.update n y (n y - 1), mem_sector.2 ?_, ?_⟩
      · have h1 := sum_update (Function.update n y (n y - 1)) y
        have h2 : Function.update (Function.update n y (n y - 1)) y
            ((Function.update n y (n y - 1)) y + 1) = n := by
          rw [Function.update_self, Function.update_idem, Nat.sub_add_cancel
            (Nat.pos_of_ne_zero hne), Function.update_eq_self]
        rw [h2, mem_sector.1 hn] at h1
        omega
      · rw [Function.update_self, Function.update_idem, Nat.sub_add_cancel
          (Nat.pos_of_ne_zero hne), Function.update_eq_self]
    simp [h, create_apply, hny]
  unfold FockCoherent.inner
  rw [← sum_subset himage hzero, sum_image fun m _ m' _ hmm => up_injective y hmm]
  refine sum_congr rfl fun m _ => ?_
  simp only [h, create_apply, annihilate_apply, Function.update_self, Function.update_idem,
    add_tsub_cancel_right, Function.update_eq_self, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  push_cast
  ring

/-- `⟨f, a_x† g⟩_{M+k} = ⟨a_x f, g⟩_M` for products of `k` operators. -/
lemma inner_creates (M : ℕ) {k : ℕ} (x : Fin k → ι) (f g : Amplitude ι) :
    FockCoherent.inner (M + k) f (creates x g) = FockCoherent.inner M (annihilates x f) g := by
  induction k generalizing M f with
  | zero => simp [creates, annihilates]
  | succ k ih =>
    show FockCoherent.inner ((M + k) + 1) f (create (x 0) (creates (Fin.tail x) g)) = _
    rw [inner_create, ih]
    rfl

/-- The constant `√((M+k)! / M!)`. -/
def kappa (M k : ℕ) : ℝ := Real.sqrt (((M + k).factorial : ℝ) / M.factorial)

lemma kappa_pos (M k : ℕ) : 0 < kappa M k :=
  Real.sqrt_pos.2 (div_pos (by exact_mod_cast Nat.factorial_pos _)
    (by exact_mod_cast Nat.factorial_pos _))

lemma kappa_zero (M : ℕ) : kappa M 0 = 1 := by
  simp [kappa, div_self (by positivity : (M.factorial : ℝ) ≠ 0)]

lemma kappa_sq (M k : ℕ) : kappa M k ^ 2 = ((M + k).factorial : ℝ) / M.factorial :=
  Real.sq_sqrt (by positivity)

lemma kappa_succ (M k : ℕ) : kappa M (k + 1) = Real.sqrt ((M + k : ℕ) + 1) * kappa M k := by
  unfold kappa
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  rw [show M + (k + 1) = (M + k) + 1 by ring, Nat.factorial_succ]
  push_cast
  ring

/-- **Annihilating `k` particles of a coherent product state.**
`a_x c_z^{M+k} = √((M+k)!/M!) z_{x_0} ⋯ z_{x_{k-1}} c_z^M`. -/
lemma annihilates_cohAmp (M : ℕ) {k : ℕ} (x : Fin k → ι) (z : ι → ℂ) :
    annihilates x (cohAmp (M + k) z) = ((kappa M k : ℂ) * ∏ i, z (x i)) • cohAmp M z := by
  induction k with
  | zero => simp [annihilates, kappa_zero]
  | succ k ih =>
    show annihilates (Fin.tail x) (annihilate (x 0) (cohAmp ((M + k) + 1) z)) = _
    rw [annihilate_cohAmp, map_smul, ih, smul_smul, kappa_succ, Fin.prod_univ_succ]
    congr 1
    simp only [Fin.tail]
    push_cast
    ring

/-!
## C. Anti-normal order dominates normal order
-/

/-- The annihilation polynomial `B = Σ_x f(x) a_x` of degree `k`. -/
def annihilationPoly {k : ℕ} (f : (Fin k → ι) → ℂ) : Module.End ℂ (Amplitude ι) :=
  ∑ x, f x • annihilates x

/-- The adjoint creation polynomial `B† = Σ_x f̄(x) a_x†`. -/
def creationPoly {k : ℕ} (f : (Fin k → ι) → ℂ) : Module.End ℂ (Amplitude ι) :=
  ∑ x, star (f x) • creates x

/-- The symbol `φ(z) = Σ_x f(x) z_{x_0} ⋯ z_{x_{k-1}}` of the annihilation polynomial. -/
def symbol {k : ℕ} (f : (Fin k → ι) → ℂ) (z : ι → ℂ) : ℂ := ∑ x, f x * ∏ i, z (x i)

lemma annihilationPoly_apply {k : ℕ} (f : (Fin k → ι) → ℂ) (Ψ : Amplitude ι) :
    annihilationPoly f Ψ = ∑ x, f x • annihilates x Ψ := by
  simp [annihilationPoly, LinearMap.sum_apply]

lemma creationPoly_apply {k : ℕ} (f : (Fin k → ι) → ℂ) (Ψ : Amplitude ι) :
    creationPoly f Ψ = ∑ x, star (f x) • creates x Ψ := by
  simp [creationPoly, LinearMap.sum_apply]

/-- In the coherent representation the creation polynomial multiplies by the conjugate
symbol: `⟨c_z^{N+k}, B† Ψ⟩ = κ φ̄(z) ⟨c_z^N, Ψ⟩`. -/
lemma inner_cohAmp_creationPoly (N : ℕ) {k : ℕ} (f : (Fin k → ι) → ℂ) (z : ι → ℂ)
    (Ψ : Amplitude ι) :
    FockCoherent.inner (N + k) (cohAmp (N + k) z) (creationPoly f Ψ) =
      (kappa N k : ℂ) * star (symbol f z) * FockCoherent.inner N (cohAmp N z) Ψ := by
  rw [creationPoly_apply, inner_sum_right]
  simp only [inner_smul_right, inner_creates, annihilates_cohAmp, inner_smul_left, symbol,
    star_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- `⟨B Ψ, B Ψ⟩_M = ⟨B† B Ψ, Ψ⟩_{M+k}`. -/
lemma inner_annihilationPoly_self (M : ℕ) {k : ℕ} (f : (Fin k → ι) → ℂ) (Ψ : Amplitude ι) :
    FockCoherent.inner M (annihilationPoly f Ψ) (annihilationPoly f Ψ) =
      FockCoherent.inner (M + k) (creationPoly f (annihilationPoly f Ψ)) Ψ := by
  nth_rw 2 [annihilationPoly_apply f Ψ]
  rw [inner_sum_right, creationPoly_apply, inner_sum_left]
  refine sum_congr rfl fun x _ => ?_
  rw [inner_smul_right, inner_smul_left, star_star, ← star_inner, ← inner_creates, star_inner]

lemma tame_cohAmp (L M : ℕ) (ω : ι → Fin L) (n : ι → ℕ) :
    Tame fun r => cohAmp M (coherent L ω r) n := by
  simp only [cohAmp]
  split_ifs
  · exact (tame_const _).mul (tame_prod _ fun j _ => (tame_coherent L ω j).pow _)
  · exact tame_const 0

lemma tame_inner_cohAmp (L M : ℕ) (ω : ι → Fin L) (f : Amplitude ι) :
    Tame fun r => FockCoherent.inner M (cohAmp M (coherent L ω r)) f :=
  tame_sum _ fun n _ => (tame_cohAmp L M ω n).star.mul (tame_const _)

lemma tame_symbol (L : ℕ) {k : ℕ} (f : (Fin k → ι) → ℂ) (ω : ι → Fin L) :
    Tame fun r => symbol f (coherent L ω r) :=
  tame_sum _ fun _ _ => (tame_const _).mul (tame_prod _ fun _ _ => tame_coherent L ω _)

/-- **Anti-normal order dominates normal order.** For every annihilation polynomial `B` of
degree `k` and every amplitude `Ψ` on the `(M+k)`-particle sector, `‖B Ψ‖² ≤ ‖B† Ψ‖²`,
that is `B† B ≤ B B†` as quadratic forms. The proof represents both sides by coherent
averages, where `B†` multiplies by the conjugate symbol `φ̄`, and applies the Cauchy–Schwarz
inequality to `⟨B Ψ, B Ψ⟩ = ⟨B† B Ψ, Ψ⟩`. -/
lemma inner_annihilationPoly_le (M : ℕ) {k : ℕ} (f : (Fin k → ι) → ℂ) (Ψ : Amplitude ι) :
    (FockCoherent.inner M (annihilationPoly f Ψ) (annihilationPoly f Ψ)).re ≤
      (FockCoherent.inner (M + k + k) (creationPoly f Ψ) (creationPoly f Ψ)).re := by
  set N := M + k with hN
  set G := annihilationPoly f Ψ
  set L := N + k + 1 with hL
  obtain ⟨q, hq, hqe⟩ := inner_self M G
  obtain ⟨p, hp, hpe⟩ := inner_self (N + k) (creationPoly f Ψ)
  rw [hqe, hpe, Complex.ofReal_re, Complex.ofReal_re]
  set u : (ι → Fin L) → (ι → ℝ) → ℂ := fun ω r =>
    FockCoherent.inner M (cohAmp M (coherent L ω r)) G
  set v : (ι → Fin L) → (ι → ℝ) → ℂ := fun ω r =>
    symbol f (coherent L ω r) * FockCoherent.inner N (cohAmp N (coherent L ω r)) Ψ
  have hu : ∀ ω, Tame (u ω) := fun ω => tame_inner_cohAmp L M ω G
  have hv : ∀ ω, Tame (v ω) := fun ω => (tame_symbol L f ω).mul (tame_inner_cohAmp L N ω Ψ)
  -- the three coherent averages
  have huu : average L (fun ω r => star (u ω r) * u ω r) = (M.factorial : ℂ) * q := by
    rw [← hqe]
    exact average_star_inner_mul_inner (L := L) (M := M) (by omega) G G
  have huv : (kappa M k : ℂ) * average L (fun ω r => star (u ω r) * v ω r) =
      (N.factorial : ℂ) * q := by
    rw [← hqe, inner_annihilationPoly_self, ← average_star_inner_mul_inner (L := L) (M := N)
      (by omega),
      ← FockCoherent.average_const_mul]
    congr 1
    funext ω r
    rw [inner_cohAmp_creationPoly]
    simp only [u, v, G, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj]
    ring
  have hvv : (kappa N k : ℂ) ^ 2 * average L (fun ω r => star (v ω r) * v ω r) =
      ((N + k).factorial : ℂ) * p := by
    rw [← hpe, ← average_star_inner_mul_inner (L := L) (M := N + k) (by omega),
      ← FockCoherent.average_const_mul]
    congr 1
    funext ω r
    rw [inner_cohAmp_creationPoly]
    simp only [v, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    ring
  have hcs := normSq_average_le L hu hv
  -- solve for the averages
  have hκ := kappa_pos M k
  have hκ' := kappa_pos N k
  have hM : (0 : ℝ) < M.factorial := by exact_mod_cast Nat.factorial_pos M
  have hNf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hb : average L (fun ω r => star (u ω r) * v ω r) =
      ((N.factorial * q / kappa M k : ℝ) : ℂ) := by
    have hκc : (kappa M k : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
    apply mul_left_cancel₀ hκc
    rw [huv]
    push_cast
    field_simp
  have hc : average L (fun ω r => star (v ω r) * v ω r) = ((N.factorial * p : ℝ) : ℂ) := by
    have h2 := kappa_sq N k
    have hκc : (kappa N k : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hκ' 2).ne'
    have hval : (kappa N k : ℂ) ^ 2 = (((N + k).factorial : ℝ) / N.factorial : ℝ) := by
      exact_mod_cast h2
    rw [hval] at hvv
    have hNk : ((N + k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hN0 : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    push_cast at hvv ⊢
    field_simp at hvv
    linear_combination hvv
  rw [hb, huu, hc, Complex.normSq_ofReal] at hcs
  have hre1 : ((M.factorial : ℂ) * q).re = M.factorial * q := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre1, Complex.ofReal_re] at hcs
  have hk2 := kappa_sq M k
  rw [← hN] at hk2
  -- `(N! q / κ)² ≤ M! q N! p` with `κ² = N!/M!`
  have key : q ^ 2 ≤ q * p := by
    have h := hcs
    rw [div_mul_div_comm, div_le_iff₀ (by positivity), ← sq (kappa M k), hk2] at h
    field_simp at h
    exact h
  rcases eq_or_lt_of_le hq with h0 | hpos
  · rw [← h0]; exact hp
  · by_contra hlt
    push Not at hlt
    nlinarith [mul_pos hpos (sub_pos.2 hlt)]

/-!
## D. Reduced density matrices and their traces
-/

/-- The `k`-body density matrix `γ(x, y) = ⟨Ψ, a_y† a_x Ψ⟩`, read on the `M`-particle sector
for an amplitude `Ψ` on the `(M+k)`-particle sector. -/
def densityMatrix (M k : ℕ) (Ψ : Amplitude ι) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  fun x y => FockCoherent.inner M (annihilates y Ψ) (annihilates x Ψ)

/-- The anti-normally ordered `k`-body matrix `α(x, y) = ⟨Ψ, a_x a_y† Ψ⟩` of an amplitude `Ψ`
on the `N`-particle sector. -/
def antiMatrix (N k : ℕ) (Ψ : Amplitude ι) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  fun x y => FockCoherent.inner (N + k) (creates x Ψ) (creates y Ψ)

lemma densityMatrix_quadratic (M k : ℕ) (Ψ : Amplitude ι) (v : (Fin k → ι) → ℂ) :
    star v ⬝ᵥ (densityMatrix M k Ψ *ᵥ v) =
      FockCoherent.inner M (annihilationPoly (fun x => star (v x)) Ψ)
        (annihilationPoly (fun x => star (v x)) Ψ) := by
  rw [annihilationPoly_apply, inner_sum_left]
  simp only [inner_sum_right, inner_smul_left, inner_smul_right, star_star, dotProduct, Matrix.mulVec,
    densityMatrix, Pi.star_apply, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma antiMatrix_quadratic (N k : ℕ) (Ψ : Amplitude ι) (v : (Fin k → ι) → ℂ) :
    star v ⬝ᵥ (antiMatrix N k Ψ *ᵥ v) =
      FockCoherent.inner (N + k) (creationPoly (fun x => star (v x)) Ψ)
        (creationPoly (fun x => star (v x)) Ψ) := by
  rw [creationPoly_apply, inner_sum_left]
  simp only [inner_sum_right, inner_smul_left, inner_smul_right, star_star, dotProduct, Matrix.mulVec,
    antiMatrix, Pi.star_apply, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma isHermitian_densityMatrix (M k : ℕ) (Ψ : Amplitude ι) :
    (densityMatrix M k Ψ).IsHermitian := by
  ext x y
  simp [densityMatrix, star_inner]

lemma isHermitian_antiMatrix (N k : ℕ) (Ψ : Amplitude ι) : (antiMatrix N k Ψ).IsHermitian := by
  ext x y
  simp [antiMatrix, star_inner]

lemma posSemidef_densityMatrix (M k : ℕ) (Ψ : Amplitude ι) :
    (densityMatrix M k Ψ).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨isHermitian_densityMatrix M k Ψ, fun v => ?_⟩
  obtain ⟨q, hq, hqe⟩ := inner_self M (annihilationPoly (fun x => star (v x)) Ψ)
  rw [densityMatrix_quadratic, hqe]
  exact_mod_cast hq

/-- **Anti-normal order dominates normal order**, as matrices: `α - γ ⪰ 0`. -/
lemma posSemidef_antiMatrix_sub (M k : ℕ) (Ψ : Amplitude ι) :
    (antiMatrix (M + k) k Ψ - densityMatrix M k Ψ).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.2
    ⟨(isHermitian_antiMatrix _ k Ψ).sub (isHermitian_densityMatrix M k Ψ), fun v => ?_⟩
  rw [Matrix.sub_mulVec, dotProduct_sub, densityMatrix_quadratic, antiMatrix_quadratic]
  have hle := inner_annihilationPoly_le M (fun x => star (v x)) Ψ
  obtain ⟨q, hq, hqe⟩ := inner_self M (annihilationPoly (fun x => star (v x)) Ψ)
  obtain ⟨p, hp, hpe⟩ := inner_self (M + k + k) (creationPoly (fun x => star (v x)) Ψ)
  rw [hqe, hpe, Complex.ofReal_re, Complex.ofReal_re] at hle
  rw [hqe, hpe, ← Complex.ofReal_sub]
  exact_mod_cast sub_nonneg.2 hle

/-- Removing one particle from every mode: `Σ_y ‖a_y f‖²_M = (M+1) ‖f‖²_{M+1}`. -/
lemma sum_inner_annihilate (M : ℕ) (f : Amplitude ι) :
    ∑ y, FockCoherent.inner M (annihilate y f) (annihilate y f) =
      ((M + 1 : ℕ) : ℂ) * FockCoherent.inner (M + 1) f f := by
  rw [sum_congr rfl fun y _ => (inner_create M y f (annihilate y f)).symm]
  simp only [FockCoherent.inner, create_annihilate_self_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [show ∑ x, star (f n) * ((n x : ℂ) * f n) = (∑ x, (n x : ℂ)) * (star (f n) * f n) by
    rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring, ← mem_sector.1 hn]
  push_cast
  ring

/-- Adding one particle to every mode: `Σ_y ‖a_y† f‖²_{M+1} = (M+d) ‖f‖²_M`. -/
lemma sum_inner_create (M : ℕ) (f : Amplitude ι) :
    ∑ y, FockCoherent.inner (M + 1) (create y f) (create y f) =
      ((M + Fintype.card ι : ℕ) : ℂ) * FockCoherent.inner M f f := by
  rw [sum_congr rfl fun y _ => inner_create M y (create y f) f]
  simp only [FockCoherent.inner, annihilate_create_self_apply, star_mul', mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have hs : ∑ y, star (((n y : ℂ) + 1)) = ((M + Fintype.card ι : ℕ) : ℂ) := by
    simp only [star_add, star_natCast, star_one, sum_add_distrib, sum_const, card_univ,
      nsmul_eq_mul, mul_one]
    rw [← mem_sector.1 hn]
    push_cast
    ring
  rw [← sum_mul, ← sum_mul, hs]
  ring

omit [Fintype ι] in
lemma annihilates_cons {k : ℕ} (x₀ : ι) (x : Fin k → ι) :
    annihilates (Fin.cons x₀ x : Fin (k + 1) → ι) = annihilates x * annihilate x₀ := by
  simp [annihilates]

omit [Fintype ι] in
lemma creates_cons {k : ℕ} (x₀ : ι) (x : Fin k → ι) :
    creates (Fin.cons x₀ x : Fin (k + 1) → ι) = create x₀ * creates x := by
  simp [creates]

omit [DecidableEq ι] in
lemma sum_fin_succ {k : ℕ} (F : (Fin (k + 1) → ι) → ℂ) :
    ∑ x, F x = ∑ x₀, ∑ x : Fin k → ι, F (Fin.cons x₀ x) := by
  rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
  rfl

/-- **The trace of the `k`-body density matrix.** `Tr γ = (M+1) ⋯ (M+k) ‖Ψ‖²`. -/
lemma trace_densityMatrix (M k : ℕ) (Ψ : Amplitude ι) :
    (densityMatrix M k Ψ).trace =
      (∏ j ∈ range k, ((M + 1 + j : ℕ) : ℂ)) * FockCoherent.inner (M + k) Ψ Ψ := by
  induction k generalizing Ψ with
  | zero => simp [Matrix.trace, densityMatrix, annihilates]
  | succ k ih =>
    simp only [Matrix.trace, Matrix.diag, densityMatrix] at ih ⊢
    rw [sum_fin_succ]
    simp only [annihilates_cons, mul_apply_eq_comp, ih, ← mul_sum]
    rw [show M + (k + 1) = (M + k) + 1 by ring, sum_inner_annihilate, prod_range_succ]
    push_cast
    ring

/-- **The trace of the anti-normally ordered matrix.** `Tr α = (N+d) ⋯ (N+d+k-1) ‖Ψ‖²`. -/
lemma trace_antiMatrix (N k : ℕ) (Ψ : Amplitude ι) :
    (antiMatrix N k Ψ).trace =
      (∏ j ∈ range k, ((N + Fintype.card ι + j : ℕ) : ℂ)) * FockCoherent.inner N Ψ Ψ := by
  induction k with
  | zero => simp [Matrix.trace, antiMatrix, creates]
  | succ k ih =>
    simp only [Matrix.trace, Matrix.diag, antiMatrix] at ih ⊢
    rw [sum_fin_succ, sum_comm]
    simp only [creates_cons, mul_apply_eq_comp]
    rw [show N + (k + 1) = (N + k) + 1 by ring]
    simp only [sum_inner_create, ← mul_sum, ih, prod_range_succ]
    push_cast
    ring

/-!
## E. The coherent representation of the anti-normally ordered matrix
-/

/-- The product vector `z^{⊗k}`, with the components `z_{x_0} ⋯ z_{x_{k-1}}`. -/
def prodVec {k : ℕ} (z : ι → ℂ) (x : Fin k → ι) : ℂ := ∏ i, z (x i)

/-- `α(x, y) = E[|⟨c_z^N, Ψ⟩|² z^{⊗k}(x) z̄^{⊗k}(y)] / N!`. -/
lemma antiMatrix_eq_average (N k : ℕ) (Ψ : Amplitude ι) (x y : Fin k → ι) :
    antiMatrix N k Ψ x y = ((N.factorial : ℂ))⁻¹ * average (N + k + 1) (fun ω r =>
      (Complex.normSq (FockCoherent.inner N (cohAmp N (coherent (N + k + 1) ω r)) Ψ) : ℂ) *
        (prodVec (coherent (N + k + 1) ω r) x *
          star (prodVec (coherent (N + k + 1) ω r) y))) := by
  have hres := average_star_inner_mul_inner (L := N + k + 1) (M := N + k) (by omega)
    (creates x Ψ) (creates y Ψ)
  have hpt : ∀ ω r, star (FockCoherent.inner (N + k) (cohAmp (N + k) (coherent (N + k + 1) ω r))
      (creates x Ψ)) * FockCoherent.inner (N + k) (cohAmp (N + k) (coherent (N + k + 1) ω r))
      (creates y Ψ) = (kappa N k : ℂ) ^ 2 *
        ((Complex.normSq (FockCoherent.inner N (cohAmp N (coherent (N + k + 1) ω r)) Ψ) : ℂ) *
        (prodVec (coherent (N + k + 1) ω r) x *
          star (prodVec (coherent (N + k + 1) ω r) y))) := fun ω r => by
    rw [inner_creates, inner_creates, annihilates_cohAmp, annihilates_cohAmp, inner_smul_left,
      inner_smul_left, Complex.normSq_eq_conj_mul_self]
    simp only [prodVec, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj]
    ring
  simp only [hpt, FockCoherent.average_const_mul] at hres
  have hκ := kappa_sq N k
  have hval : (kappa N k : ℂ) ^ 2 = (((N + k).factorial : ℝ) / N.factorial : ℝ) := by
    exact_mod_cast hκ
  rw [hval] at hres
  have hNk : ((N + k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hN0 : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  unfold antiMatrix
  push_cast at hres
  field_simp at hres ⊢
  linear_combination -hres

/-!
## F. The error decomposition
-/

/-- The falling product `N (N-1) ⋯ (N-k+1) = Tr γ` for a normalized `N`-particle state. -/
def fallingProd (N k : ℕ) : ℝ := ∏ j ∈ range k, ((N - k + 1 + j : ℕ) : ℝ)

/-- The rising product `(N+d) (N+d+1) ⋯ (N+d+k-1) = Tr α` for a normalized `N`-particle
state of `d` modes. -/
def risingProd (N d k : ℕ) : ℝ := ∏ j ∈ range k, ((N + d + j : ℕ) : ℝ)

lemma fallingProd_pos (N k : ℕ) : 0 < fallingProd N k :=
  prod_pos fun j _ => by positivity

lemma risingProd_pos (N d k : ℕ) (h : 0 < N + d) : 0 < risingProd N d k :=
  prod_pos fun j _ => by exact_mod_cast (show 0 < N + d + j by omega)

/-- The weight `w = Π_{j<k} (N-k+1+j) / (N+d+j)` of the de Finetti bound. -/
def deFinettiWeight (N d k : ℕ) : ℝ := fallingProd N k / risingProd N d k

/-- The normalized `k`-body density matrix `γ^{(k)} / Tr γ^{(k)}` of an `N`-particle state. -/
def reducedState (N k : ℕ) (Ψ : Amplitude ι) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  (((fallingProd N k)⁻¹ : ℝ) : ℂ) • densityMatrix (N - k) k Ψ

/-- The normalized anti-normally ordered matrix, the lower symbol of the state. -/
def lowerSymbolState (N k : ℕ) (Ψ : Amplitude ι) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  (((risingProd N (Fintype.card ι) k)⁻¹ : ℝ) : ℂ) • antiMatrix N k Ψ

lemma posSemidef_reducedState (N k : ℕ) (Ψ : Amplitude ι) : (reducedState N k Ψ).PosSemidef :=
  (posSemidef_densityMatrix _ k Ψ).smul
    (Complex.zero_le_real.2 (inv_nonneg.2 (fallingProd_pos N k).le))

lemma trace_reducedState {N k : ℕ} (hkN : k ≤ N) {Ψ : Amplitude ι}
    (hΨ : FockCoherent.inner N Ψ Ψ = 1) : (reducedState N k Ψ).trace = 1 := by
  rw [reducedState, Matrix.trace_smul, trace_densityMatrix, Nat.sub_add_cancel hkN, hΨ, mul_one,
    smul_eq_mul]
  have h := (fallingProd_pos N k).ne'
  unfold fallingProd at h ⊢
  push_cast at h ⊢
  exact inv_mul_cancel₀ (by exact_mod_cast h)

/-- **The error decomposition.** `γ̂ - α̂ = (1 - w) γ̂ - P` with `P ⪰ 0` of trace `1 - w`;
hence `‖γ̂ - α̂‖₁ ≤ 2 (1 - w)`. -/
lemma reducedState_sub_lowerSymbolState {N k : ℕ} (hkN : k ≤ N) (hN : 0 < N)
    {Ψ : Amplitude ι} (hΨ : FockCoherent.inner N Ψ Ψ = 1) :
    ∃ P : Matrix (Fin k → ι) (Fin k → ι) ℂ, P.PosSemidef ∧
      P.trace = ((1 - deFinettiWeight N (Fintype.card ι) k : ℝ) : ℂ) ∧
      reducedState N k Ψ - lowerSymbolState N k Ψ =
        ((1 - deFinettiWeight N (Fintype.card ι) k : ℝ) : ℂ) • reducedState N k Ψ - P := by
  have hα : 0 < risingProd N (Fintype.card ι) k := risingProd_pos N _ k (by omega)
  have hγ : 0 < fallingProd N k := fallingProd_pos N k
  have hα' : (risingProd N (Fintype.card ι) k : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hγ' : (fallingProd N k : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  have hw : ((1 - deFinettiWeight N (Fintype.card ι) k : ℝ) : ℂ) =
      1 - (fallingProd N k : ℂ) / (risingProd N (Fintype.card ι) k : ℂ) := by
    simp [deFinettiWeight]
  have hsub := posSemidef_antiMatrix_sub (N - k) k Ψ
  rw [Nat.sub_add_cancel hkN] at hsub
  refine ⟨(((risingProd N (Fintype.card ι) k)⁻¹ : ℝ) : ℂ) •
    (antiMatrix N k Ψ - densityMatrix (N - k) k Ψ),
    hsub.smul (Complex.zero_le_real.2 (inv_nonneg.2 hα.le)), ?_, ?_⟩
  · rw [Matrix.trace_smul, Matrix.trace_sub, trace_antiMatrix, trace_densityMatrix,
      Nat.sub_add_cancel hkN, hΨ, mul_one, mul_one, smul_eq_mul, hw]
    have e1 : (∏ j ∈ range k, ((N + Fintype.card ι + j : ℕ) : ℂ)) =
        (risingProd N (Fintype.card ι) k : ℂ) := by
      simp only [risingProd]; push_cast; rfl
    have e2 : (∏ j ∈ range k, ((N - k + 1 + j : ℕ) : ℂ)) = (fallingProd N k : ℂ) := by
      simp only [fallingProd]; push_cast; rfl
    rw [e1, e2, Complex.ofReal_inv]
    field_simp
  · ext x y
    simp only [reducedState, lowerSymbolState, hw, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_inv]
    field_simp
    ring

/-- `1 - Π_j a_j ≤ Σ_j (1 - a_j)` for factors in `[0, 1]`. -/
lemma one_sub_prod_le (a : ℕ → ℝ) (k : ℕ) (h0 : ∀ j < k, 0 ≤ a j) (h1 : ∀ j < k, a j ≤ 1) :
    1 - ∏ j ∈ range k, a j ≤ ∑ j ∈ range k, (1 - a j) ∧
      0 ≤ ∏ j ∈ range k, a j ∧ ∏ j ∈ range k, a j ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h, hp0, hp1⟩ := ih (fun j hj => h0 j (by omega)) (fun j hj => h1 j (by omega))
    have ha0 := h0 k (by omega)
    have ha1 := h1 k (by omega)
    rw [prod_range_succ, sum_range_succ]
    refine ⟨?_, mul_nonneg hp0 ha0, (mul_le_mul hp1 ha1 ha0 zero_le_one).trans (by norm_num)⟩
    nlinarith [mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 ha1)]

/-- **The size of the error.** `1 - w ≤ k (d + k - 1) / N`. In particular the trace-norm
error `2 (1 - w)` is at most `4 k d / N` whenever `k ≤ d + 1`. -/
lemma one_sub_deFinettiWeight_le {N k : ℕ} (d : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    1 - deFinettiWeight N d k ≤ (k : ℝ) * ((d : ℝ) + k - 1) / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hfac : deFinettiWeight N d k = ∏ j ∈ range k,
      (((N - k + 1 + j : ℕ) : ℝ) / ((N + d + j : ℕ) : ℝ)) := by
    rw [deFinettiWeight, fallingProd, risingProd, prod_div_distrib]
  have hcast : ∀ j, (((N - k + 1 + j : ℕ) : ℝ)) = N - k + 1 + j := fun j => by
    push_cast [Nat.cast_sub hkN]; ring
  have hden : ∀ j, (0 : ℝ) < ((N + d + j : ℕ) : ℝ) := fun j => by
    exact_mod_cast (show 0 < N + d + j by omega)
  obtain ⟨h, -, -⟩ := one_sub_prod_le
    (fun j => ((N - k + 1 + j : ℕ) : ℝ) / ((N + d + j : ℕ) : ℝ)) k
    (fun j _ => div_nonneg (by positivity) (hden j).le)
    (fun j _ => (div_le_one (hden j)).2 (by
      rw [hcast]; push_cast
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]))
  rw [hfac]
  refine h.trans ?_
  have hterm : ∀ j ∈ range k, 1 - ((N - k + 1 + j : ℕ) : ℝ) / ((N + d + j : ℕ) : ℝ) ≤
      ((d : ℝ) + k - 1) / N := fun j _ => by
    rw [one_sub_div (hden j).ne', hcast]
    push_cast
    have hnum : (0 : ℝ) ≤ d + k - 1 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    rw [show (N : ℝ) + d + j - (N - k + 1 + j) = d + k - 1 by ring]
    exact div_le_div_of_nonneg_left hnum hN (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d),
      (Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  calc ∑ j ∈ range k, (1 - ((N - k + 1 + j : ℕ) : ℝ) / ((N + d + j : ℕ) : ℝ))
      ≤ ∑ _j ∈ range k, ((d : ℝ) + k - 1) / N := sum_le_sum hterm
    _ = (k : ℝ) * ((d : ℝ) + k - 1) / N := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-!
## G. The lower symbol and the quantum de Finetti theorem
-/

/-- The squared length `s(z) = Σ_j |z_j|²`. -/
def normSqSum (z : ι → ℂ) : ℝ := ∑ j, Complex.normSq (z j)

/-- The unit vector `z / ‖z‖`, set to zero at `z = 0`. -/
def unitVec (z : ι → ℂ) : ι → ℂ := fun j => ((Real.sqrt (normSqSum z))⁻¹ : ℝ) * z j

omit [DecidableEq ι] in
lemma normSqSum_nonneg (z : ι → ℂ) : 0 ≤ normSqSum z :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

omit [DecidableEq ι] in
lemma normSqSum_unitVec {z : ι → ℂ} (h : normSqSum z ≠ 0) : normSqSum (unitVec z) = 1 := by
  have hs := normSqSum_nonneg z
  have hpos : 0 < normSqSum z := lt_of_le_of_ne hs (Ne.symm h)
  have hs' : 0 ≤ ∑ j, Complex.normSq (z j) := hs
  simp only [normSqSum, unitVec, Complex.normSq_mul, Complex.normSq_ofReal] at h ⊢
  rw [← mul_sum, ← mul_inv, Real.mul_self_sqrt hs']
  exact inv_mul_cancel₀ h

omit [DecidableEq ι] in
lemma mul_star_eq_unitVec (z : ι → ℂ) (a b : ι) :
    z a * star (z b) = (normSqSum z : ℂ) * (unitVec z a * star (unitVec z b)) := by
  have hs := normSqSum_nonneg z
  by_cases h : normSqSum z = 0
  · have hz : z a = 0 := by
      have := (sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg (z j)).1 h a
        (mem_univ a)
      exact Complex.normSq_eq_zero.1 this
    rw [hz, h]
    simp
  · have hpos : 0 < normSqSum z := lt_of_le_of_ne hs (Ne.symm h)
    have ht : (Real.sqrt (normSqSum z) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 hpos).ne'
    have hsq : (normSqSum z : ℂ) = (Real.sqrt (normSqSum z) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hs]
    simp only [unitVec, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [Complex.ofReal_inv, hsq]
    field_simp

omit [DecidableEq ι] in
lemma prodVec_mul_star {k : ℕ} (z : ι → ℂ) (x y : Fin k → ι) :
    prodVec z x * star (prodVec z y) =
      ((normSqSum z ^ k : ℝ) : ℂ) * (prodVec (unitVec z) x * star (prodVec (unitVec z) y)) := by
  simp only [prodVec, star_prod, ← prod_mul_distrib]
  rw [prod_congr rfl fun i _ => mul_star_eq_unitVec z (x i) (y i), prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin]
  push_cast
  rfl

omit [DecidableEq ι] in
lemma normSqSum_pow (k : ℕ) (z : ι → ℂ) :
    ((normSqSum z ^ k : ℝ) : ℂ) = ∑ x : Fin k → ι, prodVec z x * star (prodVec z x) := by
  have h : ((normSqSum z : ℝ) : ℂ) = ∑ j, z j * star (z j) := by
    simp only [normSqSum, Complex.ofReal_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Complex.normSq_eq_conj_mul_self, Complex.star_def, mul_comm]
  rw [Complex.ofReal_pow, h, ← Fin.prod_const, Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [prodVec, star_prod, prod_mul_distrib]

omit [DecidableEq ι] in
lemma tame_normSq {F : (ι → ℝ) → ℂ} (hF : Tame F) :
    Tame fun r => (Complex.normSq (F r) : ℂ) := by
  have h := hF.star.mul hF
  have he : (fun r => star (F r) * F r) = fun r => (Complex.normSq (F r) : ℂ) := by
    funext r
    rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
  rwa [he] at h

lemma tame_prodVec (L : ℕ) {k : ℕ} (ω : ι → Fin L) (x : Fin k → ι) :
    Tame fun r => prodVec (coherent L ω r) x :=
  tame_prod _ fun _ _ => tame_coherent L ω _

/-- **The lower symbol is a mixture of product states.** For a normalized `N`-particle state,
the normalized anti-normally ordered matrix is `E[ρ |u^{⊗k}⟩⟨u^{⊗k}|]`, with a probability
density `ρ ≥ 0`, `E[ρ] = 1`, and unit vectors `u` wherever `ρ ≠ 0`. -/
lemma lowerSymbolState_eq_mixture {N k : ℕ} (hk : 1 ≤ k) (hN : 0 < N) {Ψ : Amplitude ι}
    (hΨ : FockCoherent.inner N Ψ Ψ = 1) :
    ∃ ρ : (ι → Fin (N + k + 1)) → (ι → ℝ) → ℝ, (∀ ω r, 0 ≤ ρ ω r) ∧
      average (N + k + 1) (fun ω r => (ρ ω r : ℂ)) = 1 ∧
      (∀ ω r, ρ ω r ≠ 0 → normSqSum (unitVec (coherent (N + k + 1) ω r)) = 1) ∧
      ∀ x y, lowerSymbolState N k Ψ x y = average (N + k + 1) (fun ω r => (ρ ω r : ℂ) *
        (prodVec (unitVec (coherent (N + k + 1) ω r)) x *
          star (prodVec (unitVec (coherent (N + k + 1) ω r)) y))) := by
  set L := N + k + 1
  set T := risingProd N (Fintype.card ι) k
  have hT : 0 < T := risingProd_pos N _ k (by omega)
  have hNf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  set c : (ι → Fin L) → (ι → ℝ) → ℂ := fun ω r =>
    FockCoherent.inner N (cohAmp N (coherent L ω r)) Ψ
  refine ⟨fun ω r => (N.factorial * T)⁻¹ *
    (Complex.normSq (c ω r) * normSqSum (coherent L ω r) ^ k), fun ω r => ?_, ?_, ?_, ?_⟩
  · exact mul_nonneg (inv_nonneg.2 (by positivity))
      (mul_nonneg (Complex.normSq_nonneg _) (pow_nonneg (normSqSum_nonneg _) k))
  · -- the total mass
    have hpt : (fun ω r => (((N.factorial * T)⁻¹ *
        (Complex.normSq (c ω r) * normSqSum (coherent L ω r) ^ k) : ℝ) : ℂ)) =
        fun ω r => (((N.factorial * T)⁻¹ : ℝ) : ℂ) * ∑ x : Fin k → ι,
          (Complex.normSq (c ω r) : ℂ) * (prodVec (coherent L ω r) x *
            star (prodVec (coherent L ω r) x)) := by
      funext ω r
      rw [← mul_sum, ← normSqSum_pow]
      push_cast
      ring
    rw [hpt, FockCoherent.average_const_mul, average_finset_sum L _ _ fun x _ ω =>
      ((tame_normSq (tame_inner_cohAmp L N ω Ψ)).mul
        ((tame_prodVec L ω x).mul (tame_prodVec L ω x).star)).integrable]
    have hdiag : ∀ x : Fin k → ι, average L (fun ω r => (Complex.normSq (c ω r) : ℂ) *
        (prodVec (coherent L ω r) x * star (prodVec (coherent L ω r) x))) =
        (N.factorial : ℂ) * antiMatrix N k Ψ x x := fun x => by
      rw [antiMatrix_eq_average, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hNf.ne'),
        one_mul]
    rw [sum_congr rfl fun x _ => hdiag x, ← mul_sum]
    have htr : ∑ x, antiMatrix N k Ψ x x = (T : ℂ) := by
      have h := trace_antiMatrix N k Ψ
      rw [hΨ, mul_one] at h
      have htr' : (antiMatrix N k Ψ).trace = ∑ x, antiMatrix N k Ψ x x := rfl
      rw [← htr', h]
      show _ = ((risingProd N (Fintype.card ι) k : ℝ) : ℂ)
      unfold risingProd
      push_cast
      rfl
    rw [htr]
    push_cast
    field_simp
  · intro ω r hρ
    refine normSqSum_unitVec fun h0 => hρ ?_
    simp only
    rw [h0, zero_pow (by omega), mul_zero, mul_zero]
  · intro x y
    rw [lowerSymbolState, Matrix.smul_apply, antiMatrix_eq_average, smul_eq_mul]
    have hpt : (fun ω r => (Complex.normSq (FockCoherent.inner N (cohAmp N
        (coherent L ω r)) Ψ) : ℂ) * (prodVec (coherent L ω r) x *
          star (prodVec (coherent L ω r) y))) =
        fun ω r => ((N.factorial * T : ℝ) : ℂ) * ((((N.factorial * T)⁻¹ *
          (Complex.normSq (c ω r) * normSqSum (coherent L ω r) ^ k) : ℝ) : ℂ) *
          (prodVec (unitVec (coherent L ω r)) x *
            star (prodVec (unitVec (coherent L ω r)) y))) := by
      funext ω r
      simp only [c]
      rw [prodVec_mul_star]
      have h0 : ((N.factorial * T : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) <
        N.factorial * T).ne'
      push_cast
      field_simp
    rw [hpt, FockCoherent.average_const_mul, ← mul_assoc, ← mul_assoc]
    have h0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have h1 : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast hNf.ne'
    have hconst : (((risingProd N (Fintype.card ι) k)⁻¹ : ℝ) : ℂ) *
        (N.factorial : ℂ)⁻¹ * ((N.factorial * T : ℝ) : ℂ) = 1 := by
      show ((T⁻¹ : ℝ) : ℂ) * _ * _ = 1
      push_cast
      field_simp
    rw [hconst, one_mul]

/-- **The quantum de Finetti theorem with the Fock-space bound.** Let `Ψ` be a normalized
state of `N` bosons in `d` modes and `1 ≤ k ≤ N`. Its normalized `k`-body density matrix
`γ̂` is a density matrix, and the lower symbol `α̂` is a probability mixture of product states
`|u^{⊗k}⟩⟨u^{⊗k}|`. The difference splits as `γ̂ - α̂ = (1 - w) γ̂ - P` with `P ⪰ 0` and
`Tr P = 1 - w`, so `‖γ̂ - α̂‖₁ ≤ 2 (1 - w) ≤ 2 k (d + k - 1) / N`. For `k ≤ d + 1` this is
the bound `4 k d / N`. -/
theorem quantum_deFinetti {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) {Ψ : Amplitude ι}
    (hΨ : FockCoherent.inner N Ψ Ψ = 1) :
    (reducedState N k Ψ).PosSemidef ∧ (reducedState N k Ψ).trace = 1 ∧
      (∃ ρ : (ι → Fin (N + k + 1)) → (ι → ℝ) → ℝ, (∀ ω r, 0 ≤ ρ ω r) ∧
        average (N + k + 1) (fun ω r => (ρ ω r : ℂ)) = 1 ∧
        (∀ ω r, ρ ω r ≠ 0 → normSqSum (unitVec (coherent (N + k + 1) ω r)) = 1) ∧
        ∀ x y, lowerSymbolState N k Ψ x y = average (N + k + 1) (fun ω r => (ρ ω r : ℂ) *
          (prodVec (unitVec (coherent (N + k + 1) ω r)) x *
            star (prodVec (unitVec (coherent (N + k + 1) ω r)) y)))) ∧
      (∃ P : Matrix (Fin k → ι) (Fin k → ι) ℂ, P.PosSemidef ∧
        P.trace = ((1 - deFinettiWeight N (Fintype.card ι) k : ℝ) : ℂ) ∧
        reducedState N k Ψ - lowerSymbolState N k Ψ =
          ((1 - deFinettiWeight N (Fintype.card ι) k : ℝ) : ℂ) • reducedState N k Ψ - P) ∧
      1 - deFinettiWeight N (Fintype.card ι) k ≤
        (k : ℝ) * ((Fintype.card ι : ℝ) + k - 1) / N :=
  ⟨posSemidef_reducedState N k Ψ, trace_reducedState hkN hΨ,
    lowerSymbolState_eq_mixture hk (by omega) hΨ,
    reducedState_sub_lowerSymbolState hkN (by omega) hΨ,
    one_sub_deFinettiWeight_le _ hk hkN⟩

end ColdAtoms.QuantumDeFinetti
