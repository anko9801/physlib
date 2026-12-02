/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.Mathematics.Analysis.IsometricEvolution
public import PhyslibAlpha.ProbabilisticTheory.WStarAlgebra.TracePairingSurjectivity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Kraus operators on trace class

Bounded operators act on trace-class states by conjugation.

## i. Overview

A uniformly bounded, strongly continuous family of Kraus operators acts jointly continuously
in the parameter and the trace-class input. This uses density of rank-one spans in trace norm.

## ii. Key results

- `continuous_kraus_apply` gives trace-norm continuity from strong operator continuity.
- `isCompletelyPositive_krausIntegral` proves complete positivity of a continuum mixture.
- `tracePairing_conjugationOrbit` gives global trace conservation for mild trajectories.

## iii. Table of contents

- A. Conjugation on the trace class
- B. Strong continuity
- C. Averaging over a finite measure
- D. Complete positivity and instruments
- E. Evolution and trace conservation

## iv. References

None.
-/

public noncomputable section

namespace PhyslibAlpha.ProbabilisticTheory.TraceClass

open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology ComplexOrder InnerProductSpace NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. Conjugation on the trace class -/

/-- Two-sided multiplication on trace class, as a bounded operator in trace norm. -/
def sandwich (A B : H →L[ℂ] H) : TraceClass H →L[ℂ] TraceClass H :=
  LinearMap.mkContinuous
    { toFun := fun T => ofOperator (A * T.1 * B) (isTraceClass_mul_mul T.2)
      map_add' := fun T S => Subtype.ext <| show A * (T.1 + S.1) * B = _ by
        rw [mul_add, add_mul]; rfl
      map_smul' := fun c T => Subtype.ext <| show A * (c • T.1) * B = _ by
        rw [mul_smul_comm, smul_mul_assoc]; rfl }
    (‖A‖ * ‖B‖) (fun T => by
      change traceNorm (A * T.1 * B) _ ≤ ‖A‖ * ‖B‖ * ‖T‖
      simpa [norm_eq_traceNorm, mul_right_comm] using
        (traceNorm_mul_mul_le (A := A) (B := B) T.2 (isTraceClass_mul_mul T.2)))

lemma sandwich_apply (A B : H →L[ℂ] H) (T : TraceClass H) :
    (sandwich A B T).1 = A * T.1 * B := by rfl

lemma norm_sandwich_le (A B : H →L[ℂ] H) : ‖sandwich A B‖ ≤ ‖A‖ * ‖B‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- A single Kraus operation on a trace-class operator. -/
def kraus (A : H →L[ℂ] H) : TraceClass H →L[ℂ] TraceClass H := sandwich A (star A)

lemma kraus_apply (A : H →L[ℂ] H) (T : TraceClass H) :
    (kraus A T).1 = A * T.1 * star A := sandwich_apply _ _ _

lemma kraus_eq_sandwich (A : H →L[ℂ] H) : kraus A = sandwich A (star A) := by rfl

lemma norm_kraus_le (A : H →L[ℂ] H) : ‖kraus A‖ ≤ ‖A‖ ^ 2 := by
  simpa [kraus, sq] using norm_sandwich_le A (star A)

lemma kraus_nonneg (A : H →L[ℂ] H) {T : TraceClass H} (hT : 0 ≤ T.1) :
    0 ≤ (kraus A T).1 := by
  rw [kraus_apply]
  exact star_right_conjugate_nonneg hT A

/-- Moving both Kraus factors through the trace gives the effect on observables. -/
lemma tracePairing_kraus (A B : H →L[ℂ] H) (T : TraceClass H) :
    tracePairing B (kraus A T) = tracePairing (star A * B * A) T := by
  have hS := isTraceClass_mul_coe (B * A) T
  have h := (trace_mul_cycle (A := star A) hS).symm
  simpa only [tracePairing_apply, kraus_apply, mul_assoc] using h

/-! ## B. Strong continuity -/

lemma kraus_rankOne (A : H →L[ℂ] H) (x y : H) :
    kraus A (rankOneTraceClass x y) = rankOneTraceClass (A x) (A y) := by
  apply Subtype.ext
  rw [kraus_apply]
  ext v
  change A (inner ℂ y (A.adjoint v) • x) = inner ℂ (A y) v • A x
  rw [map_smul, A.adjoint_inner_right]

private lemma rankOne_sub (x y u v : H) :
    rankOneTraceClass x y - rankOneTraceClass u v =
      rankOneTraceClass (x - u) y + rankOneTraceClass u (y - v) := by
  apply Subtype.ext
  ext w
  change inner ℂ y w • x - inner ℂ v w • u =
    inner ℂ y w • (x - u) + inner ℂ (y - v) w • u
  rw [inner_sub_left, smul_sub, sub_smul]
  abel

/-- The rank-one operator depends jointly continuously on its two vectors in trace norm. -/
lemma continuous_rankOneTraceClass :
    Continuous (fun v : H × H => rankOneTraceClass v.1 v.2) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h : ∀ w : H × H, ‖rankOneTraceClass w.1 w.2 - rankOneTraceClass v.1 v.2‖ ≤
      ‖w.1 - v.1‖ * ‖w.2‖ + ‖v.1‖ * ‖w.2 - v.2‖ := by
    intro w
    rw [rankOne_sub]
    exact (norm_add_le ..).trans (add_le_add (rankOneTraceClass_norm_le ..)
      (rankOneTraceClass_norm_le ..))
  apply squeeze_zero (fun _ => norm_nonneg _) h
  convert (show Continuous (fun w : H × H =>
    ‖w.1 - v.1‖ * ‖w.2‖ + ‖v.1‖ * ‖w.2 - v.2‖) by fun_prop).continuousAt.tendsto using 1
  simp

/-- Strong operator continuity and a uniform norm bound imply joint trace-norm continuity
of conjugation. The adjoints need no separate continuity hypothesis. -/
lemma continuous_kraus_apply {Z : Type*} [TopologicalSpace Z] (A : Z → H →L[ℂ] H)
    (hA : ∀ x, Continuous (fun z => A z x)) {C : ℝ≥0} (hb : ∀ z, ‖A z‖ ≤ C) :
    Continuous (fun w : Z × TraceClass H => kraus (A w.1) w.2) := by
  apply continuous_prod_of_dense_continuous_lipschitzWith' _ (C ^ 2) rankOneSpan_dense
  · intro z
    apply (kraus (A z)).lipschitzWith.weaken
    change ‖kraus (A z)‖₊ ≤ C ^ 2
    exact_mod_cast (norm_kraus_le (A z)).trans (pow_le_pow_left₀ (norm_nonneg _) (hb z) 2)
  · intro T hT
    change T ∈ Submodule.span ℂ _ at hT
    induction hT using Submodule.span_induction with
    | mem S hS =>
      obtain ⟨x, y, h⟩ := hS
      have he : S = rankOneTraceClass x y := Subtype.ext h
      simpa only [he, kraus_rankOne, Function.comp_def] using
        continuous_rankOneTraceClass.comp ((hA x).prodMk (hA y))
    | zero => simpa only [map_zero] using (continuous_const (y := (0 : TraceClass H)))
    | add x y _ _ hx hy => simpa only [map_add, Pi.add_def] using hx.add hy
    | smul c x _ hx => simpa only [map_smul, Pi.smul_def] using hx.const_smul c

/-! ## C. Averaging over a finite measure -/

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
  [SecondCountableTopology Z] {μ : Measure Z} [IsFiniteMeasure μ]

/-- Each trace-class orbit of a bounded strongly continuous family is Bochner integrable. -/
lemma integrable_kraus (A : Z → H →L[ℂ] H) (hA : ∀ v, Continuous (fun z => A z v))
    {C : ℝ≥0} (hb : ∀ z, ‖A z‖ ≤ C) (T : TraceClass H) :
    Integrable (fun z => kraus (A z) T) μ := by
  have hc := (continuous_kraus_apply A hA hb).comp
    (continuous_id.prodMk (continuous_const (y := T)))
  refine Integrable.of_bound hc.aestronglyMeasurable ((C : ℝ) ^ 2 * ‖T‖) ?_
  exact ae_of_all _ fun z => ((kraus (A z)).le_opNorm T).trans
    (mul_le_mul_of_nonneg_right ((norm_kraus_le _).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hb z) 2)) (norm_nonneg _))

/-- A continuous family of Kraus operations averaged in trace norm. -/
def krausIntegral (μ : Measure Z) [IsFiniteMeasure μ] (A : Z → H →L[ℂ] H)
    (hA : ∀ v, Continuous (fun z => A z v)) {C : ℝ≥0} (hb : ∀ z, ‖A z‖ ≤ C) :
    TraceClass H →L[ℂ] TraceClass H :=
  LinearMap.mkContinuous
    { toFun := fun T => ∫ z, kraus (A z) T ∂μ
      map_add' := fun T S => by
        simp only [map_add, integral_add (integrable_kraus A hA hb T) (integrable_kraus A hA hb S)]
      map_smul' := fun c T => by simp only [map_smul, integral_smul, RingHom.id_apply] }
    (μ.real univ * (C : ℝ) ^ 2) (fun T => by
      change ‖∫ z, kraus (A z) T ∂μ‖ ≤ _
      calc
        _ ≤ ∫ _, (C : ℝ) ^ 2 * ‖T‖ ∂μ := by
          apply norm_integral_le_of_norm_le (integrable_const _)
          exact ae_of_all _ fun z => ((kraus (A z)).le_opNorm T).trans
            (mul_le_mul_of_nonneg_right ((norm_kraus_le _).trans
              (pow_le_pow_left₀ (norm_nonneg _) (hb z) 2)) (norm_nonneg _))
        _ = _ := by rw [integral_const, smul_eq_mul, mul_assoc])

lemma krausIntegral_apply (A : Z → H →L[ℂ] H) (hA : ∀ v, Continuous (fun z => A z v))
    {C : ℝ≥0} (hb : ∀ z, ‖A z‖ ≤ C) (T : TraceClass H) :
    krausIntegral μ A hA hb T = ∫ z, kraus (A z) T ∂μ := by rfl

/-- The canonical inclusion of trace-class operators into bounded operators. -/
def operatorMap : TraceClass H →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := fun T => T.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun T => by
      change ‖T.1‖ ≤ 1 * ‖T‖
      rw [one_mul]
      exact opNorm_le_traceNorm T.2

lemma operatorMap_apply (T : TraceClass H) : operatorMap T = T.1 := by rfl

/-- Two-sided multiplication distributes over a finite sum of left operators. -/
lemma sandwich_sum_left {I : Type*} [Fintype I] (A : I → H →L[ℂ] H) (D : H →L[ℂ] H)
    (T : TraceClass H) :
    sandwich (∑ i, A i) D T = ∑ i, sandwich (A i) D T := by
  apply Subtype.ext
  rw [← operatorMap_apply (∑ _, _), map_sum]
  simp only [sandwich_apply, operatorMap_apply, Finset.sum_mul]

/-- Two-sided multiplication distributes over a finite sum of right operators. -/
lemma sandwich_sum_right {I : Type*} [Fintype I] (A : H →L[ℂ] H) (D : I → H →L[ℂ] H)
    (T : TraceClass H) :
    sandwich A (∑ i, D i) T = ∑ i, sandwich A (D i) T := by
  apply Subtype.ext
  rw [← operatorMap_apply (∑ _, _), map_sum]
  simp only [sandwich_apply, operatorMap_apply, Finset.mul_sum]

/-- Averaging Kraus operations preserves positivity on the Hilbert space itself. -/
lemma krausIntegral_nonneg (A : Z → H →L[ℂ] H) (hA : ∀ v, Continuous (fun z => A z v))
    {C : ℝ≥0} (hb : ∀ z, ‖A z‖ ≤ C) {T : TraceClass H} (hT : 0 ≤ T.1) :
    0 ≤ (krausIntegral μ A hA hb T).1 := by
  rw [← operatorMap_apply, krausIntegral_apply, ← operatorMap.integral_comp_comm
    (integrable_kraus A hA hb T)]
  exact integral_nonneg fun z => by
    simpa only [Pi.zero_apply, operatorMap_apply] using kraus_nonneg (A z) hT

/-- The trace pairing of the averaged channel is the integral of the corresponding effects. -/
lemma tracePairing_krausIntegral (A : Z → H →L[ℂ] H) (hA : ∀ v, Continuous (fun z => A z v))
    {C : ℝ≥0} (hb : ∀ z, ‖A z‖ ≤ C) (B : H →L[ℂ] H) (T : TraceClass H) :
    tracePairing B (krausIntegral μ A hA hb T) =
      ∫ z, tracePairing (star (A z) * B * A z) T ∂μ := by
  rw [krausIntegral_apply, ← (tracePairing B).integral_comp_comm (integrable_kraus A hA hb T)]
  simp only [tracePairing_kraus]

/-- An arbitrary probability mixture of isometric Kraus operators preserves trace. -/
lemma trace_krausIntegral_of_isometry [IsProbabilityMeasure μ] (A : Z → H →L[ℂ] H)
    (hA : ∀ v, Continuous (fun z => A z v)) {C : ℝ≥0} (hb : ∀ z, ‖A z‖ ≤ C)
    (hiso : ∀ᵐ z ∂μ, star (A z) * A z = 1) (T : TraceClass H) :
    tracePairing 1 (krausIntegral μ A hA hb T) = tracePairing 1 T := by
  rw [tracePairing_krausIntegral]
  calc
    _ = ∫ _ : Z, tracePairing 1 T ∂μ := integral_congr_ae (hiso.mono fun z hz => by simp [hz])
    _ = _ := by simp

/-! ## D. Complete positivity and instruments -/

/-- Complete positivity on trace class, tested on quadratic forms of all finite block matrices. -/
@[expose] def IsCompletelyPositive (Φ : TraceClass H →L[ℂ] TraceClass H) : Prop :=
  ∀ (n : ℕ) (T : Fin n → Fin n → TraceClass H),
    (∀ v : Fin n → H, 0 ≤ ∑ i, ∑ j, inner ℂ (v i) ((T i j).1 (v j))) →
      ∀ v : Fin n → H, 0 ≤ ∑ i, ∑ j, inner ℂ (v i) ((Φ (T i j)).1 (v j))

/-- At amplification size one, complete positivity gives the usual operator order. -/
lemma IsCompletelyPositive.nonneg {Φ : TraceClass H →L[ℂ] TraceClass H}
    (hΦ : IsCompletelyPositive Φ) {T : TraceClass H} (hT : 0 ≤ T.1) : 0 ≤ (Φ T).1 := by
  have h (v : H) : 0 ≤ inner ℂ v ((Φ T).1 v) := by
    have hp := (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).inner_nonneg_right
    simpa using hΦ 1 (fun _ _ => T) (fun w => by simpa using hp (w 0)) (fun _ => v)
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
  intro x
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp (h x)
  rw [← inner_conj_symm]
  exact ⟨Complex.ext (by simp) (by
    simp only [Complex.ofReal_im, Complex.conj_im, ← hi, neg_zero]), hr⟩

/-- Pairing with the identity evaluates the unconditional operator trace. -/
lemma tracePairing_one_eq_trace (T : TraceClass H) : tracePairing 1 T = trace T.1 T.2 := by
  rw [tracePairing_apply]
  exact trace_transport (one_mul T.1) _


lemma isCompletelyPositive_kraus (A : H →L[ℂ] H) : IsCompletelyPositive (kraus A) := by
  intro n T h v
  simpa only [kraus_apply, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ← A.adjoint_inner_left] using h (fun i => A.adjoint (v i))

lemma IsCompletelyPositive.add {Φ Ψ : TraceClass H →L[ℂ] TraceClass H}
    (hΦ : IsCompletelyPositive Φ) (hΨ : IsCompletelyPositive Ψ) :
    IsCompletelyPositive (Φ + Ψ) := by
  intro n T h v
  change 0 ≤ ∑ i, ∑ j, inner ℂ (v i) (((Φ (T i j)).1 + (Ψ (T i j)).1) (v j))
  simpa only [add_apply, inner_add_right, Finset.sum_add_distrib] using
    add_nonneg (hΦ n T h v) (hΨ n T h v)

lemma IsCompletelyPositive.comp {Φ Ψ : TraceClass H →L[ℂ] TraceClass H}
    (hΦ : IsCompletelyPositive Φ) (hΨ : IsCompletelyPositive Ψ) :
    IsCompletelyPositive (Φ ∘L Ψ) := fun n T h => hΦ n _ (hΨ n T h)

/-- Matrix entries of a trace-class operator as bounded scalar functionals. -/
def matrixElement (x y : H) : TraceClass H →L[ℂ] ℂ :=
  innerSL ℂ x ∘L ContinuousLinearMap.apply ℂ H y ∘L operatorMap

lemma matrixElement_apply (x y : H) (T : TraceClass H) :
    matrixElement x y T = inner ℂ x (T.1 y) := by rfl

/-- The same continuum average preserves positivity at every finite amplification. -/
lemma isCompletelyPositive_krausIntegral (A : Z → H →L[ℂ] H)
    (hA : ∀ v, Continuous (fun z => A z v)) {C : ℝ≥0} (hb : ∀ z, ‖A z‖ ≤ C) :
    IsCompletelyPositive (krausIntegral μ A hA hb) := by
  intro n T h v
  let f := fun i j z => matrixElement (v i) (v j) (kraus (A z) (T i j))
  have hi (i j : Fin n) : Integrable (f i j) μ :=
    (matrixElement (v i) (v j)).integrable_comp (integrable_kraus A hA hb (T i j))
  have he (i j : Fin n) : inner ℂ (v i) ((krausIntegral μ A hA hb (T i j)).1 (v j)) =
      ∫ z, f i j z ∂μ := by
    rw [← matrixElement_apply, krausIntegral_apply,
      ← (matrixElement (v i) (v j)).integral_comp_comm (integrable_kraus A hA hb (T i j))]
  have hn := integral_nonneg (μ := μ) (fun z => isCompletelyPositive_kraus (A z) n T h v)
  change 0 ≤ ∫ z, ∑ i, ∑ j, f i j z ∂μ at hn
  simpa only [he, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    integral_finsetSum _ (fun j _ => hi _ j)] using hn

/-- Positivity at all matrix levels is stable under finite sums. -/
lemma isCompletelyPositive_sum {I : Type*} [Fintype I] (Φ : I → TraceClass H →L[ℂ] TraceClass H)
    (hΦ : ∀ i, IsCompletelyPositive (Φ i)) : IsCompletelyPositive (∑ i, Φ i) := by
  classical
  have h (s : Finset I) : IsCompletelyPositive (∑ i ∈ s, Φ i) := by
    induction s using Finset.induction_on with
    | empty =>
      intro n T h v
      simp [show (0 : TraceClass H).1 = 0 from rfl]
    | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hΦ a).add ih
  exact h _

/-- The trace of a finite instrument is determined by the sum of its effects, even when
a different trace-preserving channel follows each outcome. -/
lemma tracePairing_instrument {I : Type*} [Fintype I]
    (A : I → H →L[ℂ] H) (Φ : I → TraceClass H →L[ℂ] TraceClass H)
    (hΦ : ∀ i T, tracePairing 1 (Φ i T) = tracePairing 1 T) (T : TraceClass H) :
    tracePairing 1 (∑ i, Φ i (kraus (A i) T)) = tracePairing (∑ i, star (A i) * A i) T := by
  rw [map_sum]
  simp only [hΦ, tracePairing_kraus, mul_one]
  change _ = tracePairingLinear (∑ i, star (A i) * A i) T
  rw [map_sum]
  exact (sum_apply _ _ _).symm

/-! ## E. Evolution and trace conservation -/

/-- A bounded Hamiltonian commutator plus a gain and its anticommutator loss. -/
@[expose] def masterPerturbation (H₀ P : H →L[ℂ] H) (J : TraceClass H →L[ℂ] TraceClass H) :
    TraceClass H →L[ℂ] TraceClass H :=
  (-Complex.I) • (sandwich H₀ 1 - sandwich 1 H₀) + J -
    (2 : ℂ)⁻¹ • (sandwich P 1 + sandwich 1 P)

lemma tracePairing_sandwich (A B D : H →L[ℂ] H) (T : TraceClass H) :
    tracePairing D (sandwich A B T) = tracePairing (B * D * A) T := by
  have hS := isTraceClass_mul_coe (D * A) T
  simpa only [tracePairing_apply, sandwich_apply, mul_assoc] using
    (trace_mul_cycle (A := B) hS).symm

/-- The trace of the bounded perturbation vanishes when the gain has effect `P`. -/
lemma tracePairing_masterPerturbation (H₀ P : H →L[ℂ] H)
    (J : TraceClass H →L[ℂ] TraceClass H) (hJ : ∀ T, tracePairing 1 (J T) = tracePairing P T)
    (T : TraceClass H) : tracePairing 1 (masterPerturbation H₀ P J T) = 0 := by
  simp only [masterPerturbation, sub_apply, add_apply, smul_apply, map_sub, map_add, map_smul,
    tracePairing_sandwich, one_mul, mul_one, sub_self, hJ, smul_eq_mul]
  ring

/-- Lifting a strongly continuous isometric group on wave functions and perturbing its
trace-class action by a bounded generator. -/
def conjugationEvolution (U : ℝ → H →L[ℂ] H) (hu : ∀ t x, ‖U t x‖ = ‖x‖)
    (h₀ : U 0 = 1) (hm : ∀ s t, U (s + t) = U s * U t)
    (hc : ∀ x, Continuous (fun t => U t x)) (D : TraceClass H →L[ℂ] TraceClass H) :
    IsometricEvolution (TraceClass H) := by
  have hb (t : ℝ) : ‖U t‖ ≤ ((1 : ℝ≥0) : ℝ) :=
    (U t).opNorm_le_bound zero_le_one (fun x => by rw [hu, NNReal.coe_one, one_mul])
  have hle (t : ℝ) (T : TraceClass H) : ‖kraus (U t) T‖ ≤ ‖T‖ := by
    have h := ((kraus (U t)).le_opNorm T).trans (mul_le_mul_of_nonneg_right
      ((norm_kraus_le _).trans (pow_le_pow_left₀ (norm_nonneg _) (hb t) 2)) (norm_nonneg _))
    simpa only [NNReal.coe_one, one_pow, one_mul] using h
  have hzero (T : TraceClass H) : kraus (U 0) T = T := by
    apply Subtype.ext
    simp only [kraus_apply, h₀, star_one, one_mul, mul_one]
  have hsum (s t : ℝ) (T : TraceClass H) : kraus (U s) (kraus (U t) T) = kraus (U (s + t)) T := by
    apply Subtype.ext
    simp only [kraus_apply, hm, star_mul, mul_assoc]
  refine ⟨⟨fun t => (kraus (U t)).restrictScalars ℝ, ?_, hzero, hsum,
    continuous_kraus_apply U hc hb⟩, D.restrictScalars ℝ⟩
  intro t T
  change ‖kraus (U t) T‖ = ‖T‖
  refine le_antisymm (hle t T) ?_
  simpa only [hsum, neg_add_cancel, hzero] using hle (-t) (kraus (U t) T)

lemma conjugationEvolution_free (U : ℝ → H →L[ℂ] H) (hu h₀ hm hc D t T) :
    (conjugationEvolution U hu h₀ hm hc D).free t T = kraus (U t) T := by rfl

lemma conjugationEvolution_generator (U : ℝ → H →L[ℂ] H) (hu h₀ hm hc D T) :
    (conjugationEvolution U hu h₀ hm hc D).generator T = D T := by rfl

/-- On the whole positive time axis the mild solution preserves trace if the bounded
generator annihilates the trace functional. -/
lemma tracePairing_conjugationOrbit (U : ℝ → H →L[ℂ] H) (hu h₀ hm hc)
    (D : TraceClass H →L[ℂ] TraceClass H) (hD : ∀ S, tracePairing 1 (D S) = 0)
    (T : TraceClass H) {t : ℝ} (ht : 0 ≤ t) :
    tracePairing 1 ((conjugationEvolution U hu h₀ hm hc D).orbit T t) = tracePairing 1 T := by
  apply ((conjugationEvolution U hu h₀ hm hc D).isMildOn_orbit T).conserved
    ((tracePairing 1).restrictScalars ℝ) _ _ ht
  · intro s S
    change tracePairing 1 (kraus (U s) S) = _
    rw [tracePairing_kraus, mul_one]
    have hiso : star (U s) * U s = 1 := (U s).norm_map_iff_adjoint_comp_self.mp (hu s)
    rw [hiso]
    rfl
  · exact hD

end PhyslibAlpha.ProbabilisticTheory.TraceClass
