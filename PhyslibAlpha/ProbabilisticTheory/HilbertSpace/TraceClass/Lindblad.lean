/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.TraceClass.Kraus

/-!
# Complete positivity of perturbed unitary evolutions

The forward trace-class semigroup preserves positivity at every finite amplification.

## i. Overview

A bounded Lindblad perturbation of a strongly continuous unitary conjugation group generates
a completely positive evolution on trace class. The gain can be any bounded completely
positive map. Its effect determines trace conservation separately.

## ii. Key results

- `isCompletelyPositive_masterPropagator` gives positivity at every finite amplification.

## iii. Table of contents

- A. Positive blocks
- B. Propagation

## iv. References

G. Lindblad, *On the generators of quantum dynamical semigroups* (1976).
https://doi.org/10.1007/BF01608499
-/

public noncomputable section

namespace PhyslibAlpha.ProbabilisticTheory.TraceClass

open Set ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace NNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. Positive blocks -/

lemma IsCompletelyPositive.smul_ofReal {Φ : TraceClass H →L[ℂ] TraceClass H}
    (hΦ : IsCompletelyPositive Φ) {r : ℝ} (hr : 0 ≤ r) :
    IsCompletelyPositive ((r : ℂ) • Φ) := by
  intro n T h v
  change 0 ≤ ∑ i, ∑ j, inner ℂ (v i) ((((r : ℂ) • (Φ (T i j)).1) : H →L[ℂ] H) (v j))
  simpa only [smul_apply, inner_smul_right, ← Finset.mul_sum] using
    (mul_nonneg (show (0 : ℂ) ≤ (r : ℂ) from Complex.nonneg_iff.mpr ⟨hr, rfl⟩) (hΦ n T h v))

/-- The closed cone tested by the finite matrix amplification of a trace-class map. -/
def positiveBlocks (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (n : ℕ) : Set (Fin n → Fin n → TraceClass H) :=
  {T | ∀ v : Fin n → H, 0 ≤ ∑ i, ∑ j, inner ℂ (v i) ((T i j).1 (v j))}

lemma isClosed_positiveBlocks (n : ℕ) : IsClosed (positiveBlocks H n) := by
  simp only [positiveBlocks, ← matrixElement_apply, ofPred_forall]
  apply isClosed_iInter
  intro v
  apply isClosed_le continuous_const
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (matrixElement (v i) (v j)).continuous.comp ((continuous_apply j).comp (continuous_apply i))

/-- Left multiplier in the drift part of the master equation. -/
private def drift (H₀ P : H →L[ℂ] H) : H →L[ℂ] H := (-Complex.I) • H₀ - (2 : ℂ)⁻¹ • P

private lemma master_eq_drift (H₀ P : H →L[ℂ] H) (hH : IsSelfAdjoint H₀) (hP : IsSelfAdjoint P)
    (J : TraceClass H →L[ℂ] TraceClass H) (T : TraceClass H) :
    (masterPerturbation H₀ P J T).1 =
      drift H₀ P * T.1 + T.1 * star (drift H₀ P) + (J T).1 := by
  rw [← operatorMap_apply (masterPerturbation H₀ P J T)]
  simp only [masterPerturbation, sub_apply, smul_apply, add_apply, map_sub, map_add, map_smul,
    operatorMap_apply, sandwich_apply, one_mul, mul_one, drift, star_sub, star_smul, hH.star_eq,
    hP.star_eq, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
  simp only [Complex.star_def, map_neg, Complex.conj_I, neg_neg, map_inv₀, map_ofNat]
  module

private lemma master_step (H₀ P : H →L[ℂ] H) (hH : IsSelfAdjoint H₀) (hP : IsSelfAdjoint P)
    (J : TraceClass H →L[ℂ] TraceClass H) (h : ℝ) (T : TraceClass H) :
    T + h • masterPerturbation H₀ P J T + h ^ 2 • kraus (drift H₀ P) T =
      ((kraus (1 + (h : ℂ) • drift H₀ P) + (h : ℂ) • J) : TraceClass H →L[ℂ] TraceClass H) T := by
  apply Subtype.ext
  rw [← operatorMap_apply, ← operatorMap_apply]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), add_apply, smul_apply, map_add, map_smul,
    operatorMap_apply, master_eq_drift H₀ P hH hP, kraus_apply, star_add, star_one, star_smul,
    Complex.star_def, Complex.conj_ofReal, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_smul]
  module

/-! ## B. Propagation -/

variable (U : ℝ → H →L[ℂ] H) (hu : ∀ t x, ‖U t x‖ = ‖x‖)
    (h₀ : U 0 = 1) (hm : ∀ s t, U (s + t) = U s * U t)
    (hc : ∀ x, Continuous (fun t => U t x))

/-- Complex-linear mild propagation on trace class under unitary transport and a bounded
complex-linear perturbation. -/
@[expose] def conjugationPropagator (D : TraceClass H →L[ℂ] TraceClass H) (t : ℝ≥0) :
    TraceClass H →L[ℂ] TraceClass H :=
  let p := conjugationEvolution U hu h₀ hm hc D
  { toFun := p.propagator t
    map_add' := map_add _
    map_smul' := fun c a =>
      (IsometricEvolution.map_orbit (p := p) (q := p) (ContinuousLinearMap.lsmul ℝ ℂ c)
        (fun s v => by simpa only [p, conjugationEvolution_free, lsmul_apply] using
          ((kraus (U s)).map_smul c v).symm)
        (fun v => by simpa only [p, conjugationEvolution_generator, lsmul_apply] using
          (D.map_smul c v).symm)
        t.2 (a := a)).symm
    cont := (p.propagator t).continuous }

lemma conjugationPropagator_apply (D : TraceClass H →L[ℂ] TraceClass H) (t : ℝ≥0)
    (a : TraceClass H) : conjugationPropagator U hu h₀ hm hc D t a =
      (conjugationEvolution U hu h₀ hm hc D).orbit a t := rfl

/-- Bounded Lindblad perturbations generate completely positive maps for all forward times,
including in the presence of an unbounded free Hamiltonian generating the unitary group. -/
lemma isCompletelyPositive_masterPropagator (H₀ P : H →L[ℂ] H)
    (hH : IsSelfAdjoint H₀) (hP : IsSelfAdjoint P) (J : TraceClass H →L[ℂ] TraceClass H)
    (hJ : IsCompletelyPositive J) (t : ℝ≥0) :
    IsCompletelyPositive (conjugationPropagator U hu h₀ hm hc (masterPerturbation H₀ P J) t) := by
  intro n T hT
  let p := conjugationEvolution U hu h₀ hm hc (masterPerturbation H₀ P J)
  let b := (p.pi (Fin n)).pi (Fin n)
  let Q := (kraus (drift H₀ P)).restrictScalars ℝ
  let Qb : (Fin n → Fin n → TraceClass H) →L[ℝ] (Fin n → Fin n → TraceClass H) :=
    ContinuousLinearMap.pi fun i => (ContinuousLinearMap.pi fun j =>
      Q ∘L ContinuousLinearMap.proj j) ∘L ContinuousLinearMap.proj i
  have hf (s : ℝ) : MapsTo (b.free s) (positiveBlocks H n) (positiveBlocks H n) :=
    fun x hx v => by
      simpa only [b, p, IsometricEvolution.pi_free_apply, conjugationEvolution_free] using
        isCompletelyPositive_kraus (U s) n x hx v
  have hq (s : ℝ) (hs : 0 ≤ s) : MapsTo (fun x => x + s • b.generator x + s ^ 2 • Qb x)
      (positiveBlocks H n) (positiveBlocks H n) := by
    intro x hx v
    have hQ (z : TraceClass H) : Q z = kraus (drift H₀ P) z := rfl
    change 0 ≤ ∑ i, ∑ j, inner ℂ (v i) ((x i j + s • (b.generator x i j) +
      s ^ 2 • Q (x i j)).1 (v j))
    simp only [b, p, IsometricEvolution.pi_generator_apply, conjugationEvolution_generator, hQ,
      master_step H₀ P hH hP]
    exact ((isCompletelyPositive_kraus _).add (hJ.smul_ofReal hs)) n x hx v
  have hb := b.orbit_mem_of_quadratic_step (isClosed_positiveBlocks n) hf Qb hq
    (show T ∈ positiveBlocks H n from hT) t.2
  intro v
  have he (i j : Fin n) : b.orbit T t i j = p.orbit (T i j) t := by
    exact (congrFun ((p.pi (Fin n)).pi_orbit_apply T t.2 i) j).trans
      (p.pi_orbit_apply (T i) t.2 j)
  change 0 ≤ ∑ i, ∑ j, inner ℂ (v i) ((p.orbit (T i j) t).1 (v j))
  simp only [← he]
  exact hb v

end PhyslibAlpha.ProbabilisticTheory.TraceClass
