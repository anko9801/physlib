/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Fixed axes of an analytic family of orthogonal matrices

## i. Overview

Near the identity, the antisymmetric part of a three-dimensional orthogonal matrix
determines its fixed vectors. At a degenerate parameter its first nonzero Taylor coefficient
determines which unit fixed vectors extend analytically. A locally constant identity
family admits every initial direction.

## ii. Key results

- `Matrix.exists_analytic_fixed_axis_iff` tests a prescribed axis using the trailing coefficient.

## iii. Table of contents

- A. Recovering the first nonzero coefficient
- B. Fixed vectors of one matrix
- C. Analytic continuation of an axis

## iv. References

None.
-/

@[expose] public noncomputable section

open Matrix Filter
open scoped Topology ContDiff

/-! ## A. Recovering the first nonzero coefficient -/

open scoped Classical in
/-- The first nonzero coefficient of a sequence, or zero for the zero sequence. -/
def firstNonzeroCoeff {E : Type*} [Zero E] (a : ℕ → E) : E :=
  if hn : ∃ n, a n ≠ 0 then a (Nat.find hn) else 0

/-- Test a predicate on the first nonzero coefficient without choosing a vanishing order. -/
lemma firstNonzeroCoeff_prop_iff {E : Type*} [Zero E] (a : ℕ → E) {Q : E → Prop} (h₀ : Q 0) :
    Q (firstNonzeroCoeff a) ↔ ∀ n, (∀ k < n, a k = 0) → Q (a n) := by
  classical
  unfold firstNonzeroCoeff
  split_ifs with hn
  · constructor
    · intro ha n hprev
      by_cases hz : a n = 0
      · simpa [hz] using h₀
      · have heq : Nat.find hn = n := le_antisymm (Nat.find_min' hn hz)
          (le_of_not_gt (fun hlt => Nat.find_spec hn (hprev _ hlt)))
        rwa [← heq]
    · intro hall
      exact hall _ fun k hk => not_not.mp (Nat.find_min hn hk)
  · push Not at hn
    simp [hn, h₀]

/-- Identify the trailing coefficient directly from finite expansions with analytic remainders.
The first nonzero coefficient is selected at any finite order, with zero for a flat germ. -/
lemma AnalyticAt.trailingCoeff_eq_first_of_remainders {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {a : ℕ → E} {p : 𝕜}
    (hf : AnalyticAt 𝕜 f p)
    (h : ∀ n, (∀ k < n, a k = 0) → ∃ g : 𝕜 → E, AnalyticAt 𝕜 g p ∧ g p = a n ∧
      ∀ᶠ r in 𝓝 p, f r = (r - p) ^ n • g r) :
    meromorphicTrailingCoeffAt f p = firstNonzeroCoeff a := by
  classical
  unfold firstNonzeroCoeff
  split_ifs with hn
  · obtain ⟨g, hg, h₀, he⟩ := h (Nat.find hn) fun k hk => not_not.mp (Nat.find_min hn hk)
    rw [← h₀]
    apply hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE (n := (Nat.find hn : ℤ))
      (h₀ ▸ Nat.find_spec hn)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with r hr
    simpa using hr
  · push Not at hn
    have hl (n : ℕ) : (n : ℕ∞) ≤ analyticOrderAt f p := by
      obtain ⟨g, hg, _, he⟩ := h n fun k _ => hn k
      exact (natCast_le_analyticOrderAt hf).mpr ⟨g, hg, he⟩
    have ht : analyticOrderAt f p = ⊤ := by
      by_contra hfin
      have heq := Nat.cast_analyticOrderNatAt hfin
      have hbad := hl (analyticOrderNatAt f p + 1)
      rw [← heq, ENat.natCast_le_natCast] at hbad
      omega
    apply MeromorphicAt.meromorphicTrailingCoeffAt_of_order_eq_top
    exact meromorphicOrderAt_eq_top_iff.mpr ((analyticOrderAt_eq_top.mp ht).filter_mono
      nhdsWithin_le_nhds)

namespace Matrix

private abbrev Vec := Fin 3 → ℝ
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-! ## B. Fixed vectors of one matrix -/

/-- The axial vector of the difference of a matrix and its transpose. -/
def skewAxis {R : Type*} [Sub R] (A : Matrix (Fin 3) (Fin 3) R) : Fin 3 → R :=
  ![A 2 1 - A 1 2, A 0 2 - A 2 0, A 1 0 - A 0 1]

@[simp]
lemma skewAxis_add {R : Type*} [AddCommGroup R] (A B : Matrix (Fin 3) (Fin 3) R) :
    skewAxis (A + B) = skewAxis A + skewAxis B := by
  ext i
  fin_cases i <;> simp [skewAxis] <;> abel

@[simp]
lemma skewAxis_smul {R : Type*} [Ring R] (r : R) (A : Matrix (Fin 3) (Fin 3) R) :
    skewAxis (r • A) = r • skewAxis A := by
  ext i
  fin_cases i <;> simp [skewAxis, mul_sub]

@[simp]
lemma skewAxis_sum {R ι : Type*} [AddCommGroup R] (s : Finset ι)
    (A : ι → Matrix (Fin 3) (Fin 3) R) : skewAxis (∑ k ∈ s, A k) = ∑ k ∈ s, skewAxis (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i; fin_cases i <;> simp [skewAxis]
  | insert _ _ h ih => simp [h, ih]

lemma cross_skewAxis {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) :
    crossProduct (skewAxis A) v = A *ᵥ v - Aᵀ *ᵥ v := by
  ext i
  fin_cases i <;> simp [skewAxis, cross_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Away from a minus-one eigenvalue, a fixed vector of an orthogonal matrix is exactly a
vector parallel to its skew axis. -/
lemma mulVec_eq_self_iff_cross_skewAxis {R : Type*} [Field R]
    {A : Matrix (Fin 3) (Fin 3) R} (hA : Aᵀ * A = 1) (hu : IsUnit (Aᵀ + 1))
    (v : Fin 3 → R) : A *ᵥ v = v ↔ crossProduct (skewAxis A) v = 0 := by
  have hi : Aᵀ *ᵥ (A *ᵥ v) = v := by rw [mulVec_mulVec, hA, one_mulVec]
  rw [cross_skewAxis, sub_eq_zero]
  constructor
  · intro h
    rw [h] at hi ⊢
    exact hi.symm
  · intro h
    apply mulVec_injective_of_isUnit hu
    simp only [add_mulVec, one_mulVec, hi]
    rw [← h, add_comm]

/-! ## C. Analytic continuation of an axis -/

lemma analyticAt_skewAxis {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {p : ℝ}
    (ha : ∀ i j, AnalyticAt ℝ (fun r => A r i j) p) :
    AnalyticAt ℝ (fun r => skewAxis (A r)) p := by
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i <;> exact (ha _ _).sub (ha _ _)

private lemma unit_normalization {w : ℝ → Vec} {p : ℝ} (hw : AnalyticAt ℝ w p)
    (hu : w p ⬝ᵥ w p = 1) :
    ∃ c : ℝ → ℝ, AnalyticAt ℝ c p ∧ c p = 1 ∧
      ∀ᶠ r in 𝓝 p, (c r • w r) ⬝ᵥ (c r • w r) = 1 := by
  let N := fun r => w r ⬝ᵥ w r
  have hn : AnalyticAt ℝ N p := Finset.univ.analyticAt_fun_sum fun i _ =>
    (analyticAt_pi_iff.mp hw i).mul (analyticAt_pi_iff.mp hw i)
  have hp : 0 < N p := by change 0 < w p ⬝ᵥ w p; rw [hu]; norm_num
  have hs := (Real.contDiffAt_sqrt (n := ω) hp.ne').analyticAt.comp hn
  refine ⟨fun r => (Real.sqrt (N r))⁻¹, hs.inv (Real.sqrt_pos.mpr hp).ne', by simp [N, hu], ?_⟩
  filter_upwards [hn.continuousAt (lt_mem_nhds hp)] with r hr
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
    Real.sq_sqrt hr.le, N, inv_mul_cancel₀ hr.ne']

/-- A unit vector extends to an analytic branch of fixed vectors through an identity matrix
exactly when it is parallel to the first nonzero coefficient of the skew axis. Mathlib's
trailing coefficient is zero for the identically zero germ, admitting every axis. -/
lemma exists_analytic_fixed_axis_iff {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {p : ℝ}
    (ha : ∀ i j, AnalyticAt ℝ (fun r => A r i j) p) (hp : A p = 1)
    (ho : ∀ᶠ r in 𝓝 p, (A r)ᵀ * A r = 1)
    {v₀ : Fin 3 → ℝ} (hu : v₀ ⬝ᵥ v₀ = 1) :
    (∃ v : ℝ → Fin 3 → ℝ, AnalyticAt ℝ v p ∧ v p = v₀ ∧
      ∀ᶠ r in 𝓝 p, v r ⬝ᵥ v r = 1 ∧ A r *ᵥ v r = v r) ↔
      crossProduct (meromorphicTrailingCoeffAt (fun r => skewAxis (A r)) p) v₀ = 0 := by
  let b := fun r => skewAxis (A r)
  have hb : AnalyticAt ℝ b p := analyticAt_skewAxis ha
  have hdet : ContinuousAt (fun r => ((A r)ᵀ + 1).det) p := by
    simp only [det_fin_three, Matrix.add_apply, transpose_apply]
    fun_prop (disch := exact (ha _ _).continuousAt)
  have hd : ((A p)ᵀ + 1).det ≠ 0 := by
    rw [hp, transpose_one, ← two_smul ℝ (1 : Mat), det_smul]
    norm_num
  have hfix : ∀ᶠ r in 𝓝 p, ∀ x, A r *ᵥ x = x ↔ crossProduct (b r) x = 0 := by
    filter_upwards [ho, hdet.eventually_ne hd] with r hr hr'
    exact mulVec_eq_self_iff_cross_skewAxis hr ((isUnit_iff_isUnit_det _).mpr hr'.isUnit)
  by_cases hz : ∀ᶠ r in 𝓝 p, b r = 0
  · have he : meromorphicTrailingCoeffAt b p = 0 :=
      MeromorphicAt.meromorphicTrailingCoeffAt_of_order_eq_top
        (meromorphicOrderAt_eq_top_iff.mpr (hz.filter_mono nhdsWithin_le_nhds))
    change _ ↔ crossProduct (meromorphicTrailingCoeffAt b p) v₀ = 0
    simp only [he, map_zero, LinearMap.zero_apply, iff_true]
    refine ⟨fun _ => v₀, analyticAt_const, rfl, ?_⟩
    filter_upwards [hfix, hz] with r hr hr'
    exact ⟨hu, (hr _).mpr (by simp [hr'])⟩
  obtain ⟨n, g, hg, hg₀, he⟩ := hb.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hz
  have ht : meromorphicTrailingCoeffAt b p = g p :=
    hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE (n := (n : ℤ)) hg₀
      (by filter_upwards [he.filter_mono nhdsWithin_le_nhds] with r hr; simpa using hr)
  change _ ↔ crossProduct (meromorphicTrailingCoeffAt b p) v₀ = 0
  rw [ht]
  constructor
  · rintro ⟨v, hv, rfl, hh⟩
    have hc : ContinuousAt (fun r => crossProduct (g r) (v r)) p := by
      apply continuousAt_pi.mpr
      intro i
      have h₁ := fun j => (analyticAt_pi_iff.mp hg j).continuousAt
      have h₂ := fun j => (analyticAt_pi_iff.mp hv j).continuousAt
      fin_cases i <;> simp [cross_apply] <;> exact ((h₁ _).mul (h₂ _)).sub ((h₁ _).mul (h₂ _))
    apply tendsto_nhds_unique (hc.tendsto.mono_left (show 𝓝[≠] p ≤ 𝓝 p from nhdsWithin_le_nhds))
    apply tendsto_const_nhds.congr'
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds, hfix.filter_mono nhdsWithin_le_nhds,
      he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hf he' hrp
    have hz' := (hf _).mp hr.2
    rw [he', map_smul, LinearMap.smul_apply] at hz'
    exact ((smul_eq_zero.mp hz').resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hrp))).symm
  · intro hh
    have hn := mt crossProduct_ne_zero_iff_linearIndependent.mpr (not_ne_iff.mpr hh)
    obtain ⟨a, ha'⟩ : ∃ a : ℝ, a • g p = v₀ := by simpa [LinearIndependent.pair_iff' hg₀] using hn
    have hw := (analyticAt_const (v := a)).smul hg
    obtain ⟨c, hc, hc₀, hunit⟩ := unit_normalization hw (by simpa [ha'] using hu)
    refine ⟨fun r => c r • a • g r, hc.smul hw, by simp [hc₀, ha'], ?_⟩
    filter_upwards [hfix, he, hunit] with r hr he' hu'
    exact ⟨hu', (hr _).mpr (by simp [he', map_smul])⟩

end Matrix
