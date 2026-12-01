/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.QuantumPolarizationCooling
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.TraceClass.Lindblad
public import PhyslibAlpha.Mathematics.MeasureTheory.FiberAction
public import PhyslibAlpha.Mathematics.MeasureTheory.PhaseEvolution
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Photon recoil on trace-class states in free space

The measured recoil translates the axial momentum wave function on the full real line.

## i. Overview

Each emitted polarization gives a continuous mixture of unitary momentum kicks. The
polarization-dependent dipole distribution defines the mixing probability measure. Combining
the two optical couplings and the bounded dissipative generator with the free kinetic group
gives a conservative mild evolution on trace class.

## ii. Key results

- `traceChannel_density` preserves positive trace-one states under the full evolution.
- `spontaneousChannel_density` gives a positive trace-one output after spontaneous emission.
- `exists_unique_trace_mildSolution` proves global existence, uniqueness and trace conservation
  for the full momentum-space master equation including both coherent beams.

## iii. Table of contents

- A. Recoil probability
- B. Conditional momentum kicks
- C. Emission and the internal transition
- D. Optical and emission generator
- E. Full trace-class evolution

## iv. References

- K. Mølmer, Y. Castin and J. Dalibard, *Monte Carlo wave-function method in quantum optics*,
  Eqs. (67)–(74). https://doi.org/10.1364/JOSAB.10.000524
-/

public noncomputable section

namespace ColdAtoms.QuantumPolarizationCooling

open MeasureTheory PhyslibAlpha.ProbabilisticTheory PhyslibAlpha.ProbabilisticTheory.TraceClass
open scoped NNReal Topology ComplexOrder InnerProductSpace

/-! ## A. Recoil probability -/

/-- Probability measure of the axial projection of an emitted photon of polarization `q`. -/
def recoilMeasure (q : Polarization) : Measure ℝ :=
  (volume.restrict (Set.Ioc (-1 : ℝ) 1)).withDensity (fun z => ENNReal.ofReal (recoilDensity q z))

instance (q : Polarization) : IsProbabilityMeasure (recoilMeasure q) where
  measure_univ := by
    rw [recoilMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hi := (continuous_recoilDensity q).continuousOn.integrableOn_Icc
      (a := (-1 : ℝ)) (b := 1) (μ := volume)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.mono_set Set.Ioc_subset_Icc_self)]
    · rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), recoilDensity_mass]
      simp
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with z hz
      exact recoilDensity_nonneg q ⟨hz.1.le, hz.2⟩

/-- The cosine transform of this probability measure is the kernel multiplier of the master
equation. -/
lemma integral_cos_recoilMeasure (q : Polarization) (u : ℝ) :
    ∫ z, Real.cos (u * z) ∂recoilMeasure q = recoilProfile q u := by
  rw [recoilMeasure, integral_withDensity_eq_integral_toReal_smul
    (f := fun z => ENNReal.ofReal (recoilDensity q z))
    (ENNReal.measurable_ofReal.comp (continuous_recoilDensity q).measurable)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rw [recoilProfile, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with z hz
  rw [ENNReal.toReal_ofReal (recoilDensity_nonneg q ⟨hz.1.le, hz.2⟩), smul_eq_mul]

/-- The symmetric dipole pattern has zero sine transform. -/
lemma integral_sin_recoilMeasure (q : Polarization) (u : ℝ) :
    ∫ z, Real.sin (u * z) ∂recoilMeasure q = 0 := by
  rw [recoilMeasure, integral_withDensity_eq_integral_toReal_smul
    (f := fun z => ENNReal.ofReal (recoilDensity q z))
    (ENNReal.measurable_ofReal.comp (continuous_recoilDensity q).measurable)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  let f := fun z => recoilDensity q z * Real.sin (u * z)
  have he : (∫ z in Set.Ioc (-1 : ℝ) 1, (ENNReal.ofReal (recoilDensity q z)).toReal •
      Real.sin (u * z)) = ∫ z in (-1 : ℝ)..1, f z := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with z hz
    rw [ENNReal.toReal_ofReal (recoilDensity_nonneg q ⟨hz.1.le, hz.2⟩)]
    rfl
  rw [he]
  have hneg (z : ℝ) : f (-z) = -f z := by
    simp only [f, recoilDensity_neg, mul_neg, Real.sin_neg]
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
  simp only [hneg, intervalIntegral.integral_neg, neg_neg] at h
  linarith

/-- The characteristic function for a single emitted polarization is the real recoil profile. -/
lemma integral_exp_recoilMeasure (q : Polarization) (u : ℝ) :
    ∫ z : ℝ, Complex.exp ((u * z : ℝ) * Complex.I) ∂recoilMeasure q = (recoilProfile q u : ℂ) := by
  let f := fun z : ℝ => Complex.exp ((u * z : ℝ) * Complex.I)
  have hf : Integrable f (recoilMeasure q) := Integrable.of_bound
    (show Continuous f by dsimp [f]; fun_prop).aestronglyMeasurable 1
      (ae_of_all _ fun z => by simp [f, Complex.norm_exp])
  apply Complex.ext
  · change RCLike.re (∫ z, f z ∂recoilMeasure q) = recoilProfile q u
    rw [← integral_re hf]
    change (∫ z, (Complex.exp (↑(u * z) * Complex.I)).re ∂recoilMeasure q) = _
    simpa only [Complex.exp_ofReal_mul_I_re] using integral_cos_recoilMeasure q u
  · change RCLike.im (∫ z, f z ∂recoilMeasure q) = 0
    rw [← integral_im hf]
    change (∫ z, (Complex.exp (↑(u * z) * Complex.I)).im ∂recoilMeasure q) = _
    simpa only [Complex.exp_ofReal_mul_I_im] using integral_sin_recoilMeasure q u

/-! ## B. Conditional momentum kicks -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Axial momentum wave functions with Hilbert-valued internal states. -/
abbrev MomentumWave (E : Type*) [NormedAddCommGroup E] := ℝ →₂[(volume : Measure ℝ)] E

/-- Multiplication by a position-space recoil phase, represented by translation in momentum. -/
def momentumKick (k : ℝ) : MomentumWave E →ₗᵢ[ℂ] MomentumWave E :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun u : ℝ => k + u) (measurePreserving_add_left volume k)

lemma momentumKick_apply_ae (k : ℝ) (v : MomentumWave E) :
    ⇑(momentumKick k v) =ᵐ[volume] fun u => v (k + u) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_add_left volume k)

lemma continuous_momentumKick (v : MomentumWave E) :
    Continuous (fun k : ℝ => momentumKick k v) := by
  let g (k : ℝ) : C(ℝ, ℝ) := ⟨fun u => k + u, continuous_const.add continuous_id⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _ continuous_add
  exact continuous_const.compMeasurePreservingLp hg (fun k => measurePreserving_add_left volume k)
    (by norm_num : (2 : ENNReal) ≠ ⊤)

private lemma kick_bound (k z : ℝ) : ‖(momentumKick (E := E) (k * z)).toContinuousLinearMap‖ ≤
    ((1 : ℝ≥0) : ℝ) := (momentumKick (E := E) (k * z)).norm_toContinuousLinearMap_le

variable [CompleteSpace E]

/-- The trace-class recoil map conditional on an emission with a specified polarization. -/
def recoilChannel (q : Polarization) (k : ℝ) :
    TraceClass (MomentumWave E) →L[ℂ] TraceClass (MomentumWave E) :=
  krausIntegral (recoilMeasure q) (fun z => (momentumKick (k * z)).toContinuousLinearMap)
    (fun v => (continuous_momentumKick v).comp (continuous_const.mul continuous_id)) (kick_bound k)

lemma integrable_recoil_kraus (q : Polarization) (k : ℝ) (T : TraceClass (MomentumWave E)) :
    Integrable (fun z => kraus (momentumKick (k * z)).toContinuousLinearMap T) (recoilMeasure q) :=
  integrable_kraus (μ := recoilMeasure q)
    (fun z => (momentumKick (E := E) (k * z)).toContinuousLinearMap)
    (fun v => (continuous_momentumKick v).comp (continuous_const.mul continuous_id))
    (kick_bound k) T

lemma recoilChannel_apply (q : Polarization) (k : ℝ) (T : TraceClass (MomentumWave E)) :
    recoilChannel q k T = ∫ z, kraus (momentumKick (k * z)).toContinuousLinearMap T
      ∂recoilMeasure q :=
  krausIntegral_apply (fun z => (momentumKick (E := E) (k * z)).toContinuousLinearMap) _ _ T

lemma recoilChannel_cp (q : Polarization) (k : ℝ) :
    IsCompletelyPositive (recoilChannel (E := E) q k) :=
  isCompletelyPositive_krausIntegral _ _ _

lemma recoilChannel_trace (q : Polarization) (k : ℝ) (T : TraceClass (MomentumWave E)) :
    tracePairing 1 (recoilChannel q k T) = tracePairing 1 T :=
  trace_krausIntegral_of_isometry _ _ _ (ae_of_all _ fun z =>
    (momentumKick (E := E) (k * z)).adjoint_comp_self) T

/-! ## C. Emission and the internal transition -/

/-- Wave functions for the ground doublet and excited quartet. -/
abbrev AtomicWave := MomentumWave (EuclideanSpace ℂ Level)

/-- Internal matrices act pointwise on all momentum wave functions. -/
def spinAction : Matrix Level Level ℂ →⋆ₐ[ℂ] (AtomicWave →L[ℂ] AtomicWave) :=
  (L2.fiberAction volume).comp (Matrix.toEuclideanCLM (n := Level) (𝕜 := ℂ)).toStarAlgHom

/-- The four internal outcomes are no emission and the three emitted polarizations.
The parameters are the survival and emission amplitudes of an excited state. -/
def outcomeMatrix (r s : ℝ) : Option Polarization → Matrix Level Level ℂ
  | none => Matrix.diagonal (fun a => (noEmissionAmplitude r a : ℂ))
  | some q => Matrix.of fun a c => (s : ℂ) * (lowering q a c : ℂ)

private lemma lowering_effect (s : ℝ) (c d : Level) :
    (∑ q : Polarization, ∑ a : Level, ((lowering q a c : ℂ) * (s : ℂ)) *
      ((s : ℂ) * (lowering q a d : ℂ))) =
      (s : ℂ) ^ 2 * (if c = d then (excited c : ℂ) else 0) := by
  have he := congrArg Complex.ofReal (lowering_complete c d)
  push_cast at he
  rw [Finset.sum_comm]
  simp_rw [show ∀ u v : ℂ, (u * s) * (s * v) = (s : ℂ) ^ 2 * (u * v) from fun _ _ => by ring,
    ← Finset.mul_sum]
  rw [he]
  split <;> simp_all

/-- Normalization of the no-photon and emitted-photon alternatives as a matrix identity. -/
lemma outcomeMatrix_complete (r s : ℝ) (hrs : r ^ 2 + s ^ 2 = 1) :
    ∑ o, star (outcomeMatrix r s o) * outcomeMatrix r s o = 1 := by
  classical
  ext c d
  rw [Fintype.sum_option]
  simp only [Matrix.add_apply, Matrix.sum_apply, outcomeMatrix, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul, Complex.star_def, Complex.conj_ofReal,
    Pi.star_apply, Matrix.of_apply, lowering_effect, Matrix.one_apply]
  by_cases h : c = d
  · subst d
    cases c with
    | inl g => simp [noEmissionAmplitude, excited]
    | inr e => simpa [noEmissionAmplitude, excited, sq] using
        (show (r : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 by exact_mod_cast hrs)
  · simp [h]

/-- Conditional processing after an internal transition: an emitted photon kicks the momentum,
and the no-photon outcome leaves it in place. -/
def outcomeRecoil (k : ℝ) : Option Polarization → TraceClass AtomicWave →L[ℂ] TraceClass AtomicWave
  | none => ContinuousLinearMap.id ℂ _
  | some q => recoilChannel q k

/-- The unconditional trace-class update including spontaneous transitions and photon recoil. -/
def emissionChannel (k r s : ℝ) : TraceClass AtomicWave →L[ℂ] TraceClass AtomicWave :=
  ∑ o, outcomeRecoil k o ∘L kraus (spinAction (outcomeMatrix r s o))

lemma emissionChannel_cp (k r s : ℝ) : IsCompletelyPositive (emissionChannel k r s) := by
  apply isCompletelyPositive_sum
  intro o
  apply IsCompletelyPositive.comp _ (isCompletelyPositive_kraus _)
  cases o with
  | none => exact fun _ _ h => h
  | some q => exact recoilChannel_cp q k

lemma emissionChannel_trace (k r s : ℝ) (hrs : r ^ 2 + s ^ 2 = 1) (T : TraceClass AtomicWave) :
    tracePairing 1 (emissionChannel k r s T) = tracePairing 1 T := by
  have hn : ∑ o, star (spinAction (outcomeMatrix r s o)) *
      spinAction (outcomeMatrix r s o) = 1 := by
    simpa only [map_sum, map_mul, map_star, map_one] using congrArg spinAction
      (outcomeMatrix_complete r s hrs)
  have ht (o) (S : TraceClass AtomicWave) :
      tracePairing 1 (outcomeRecoil k o S) = tracePairing 1 S := by
    cases o with
    | none => rfl
    | some q => exact recoilChannel_trace q k S
  simp only [emissionChannel, sum_apply, ContinuousLinearMap.comp_apply,
    tracePairing_instrument _ _ ht, hn]

/-- Spontaneous emission over a nonnegative duration at the specified decay rate. -/
def spontaneousChannel (p : Parameters) (t : ℝ≥0) :
    TraceClass AtomicWave →L[ℂ] TraceClass AtomicWave :=
  let r := Real.exp (-(p.decay : ℝ) * t / 2)
  emissionChannel p.waveNumber r (Real.sqrt (1 - r ^ 2))

lemma spontaneousChannel_cp_trace (p : Parameters) (t : ℝ≥0) :
    IsCompletelyPositive (spontaneousChannel p t) ∧ ∀ T : TraceClass AtomicWave,
      tracePairing 1 (spontaneousChannel p t T) = tracePairing 1 T := by
  let r := Real.exp (-(p.decay : ℝ) * t / 2)
  have hr : r ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.decay.2) t.2) (by norm_num))
  have hr₀ : 0 ≤ r := (Real.exp_pos _).le
  have h : r ^ 2 + Real.sqrt (1 - r ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (add_nonneg hr₀ zero_le_one)])]
    ring
  exact ⟨emissionChannel_cp p.waveNumber r _, emissionChannel_trace _ _ _ h⟩

/-- A positive trace-one density operator stays positive and has trace one after the
unconditional spontaneous-emission update. -/
lemma spontaneousChannel_density (p : Parameters) (t : ℝ≥0) {T : TraceClass AtomicWave}
    (hT : 0 ≤ T.1) (h₁ : trace T.1 T.2 = 1) :
    0 ≤ (spontaneousChannel p t T).1 ∧
      trace (spontaneousChannel p t T).1 (spontaneousChannel p t T).2 = 1 := by
  obtain ⟨hc, ht⟩ := spontaneousChannel_cp_trace p t
  exact ⟨hc.nonneg hT, by rw [← tracePairing_one_eq_trace, ht, tracePairing_one_eq_trace, h₁]⟩

/-! ## D. Optical and emission generator -/

/-- The dipole lowering operator for one polarization, lifted to the full momentum space. -/
def lowerWave (q : Polarization) : AtomicWave →L[ℂ] AtomicWave :=
  spinAction (outcomeMatrix 0 1 (some q))

/-- Projection onto the electronically excited subspace at all momenta. -/
def excitedWave : AtomicWave →L[ℂ] AtomicWave :=
  spinAction (Matrix.diagonal (fun a => (excited a : ℂ)))

lemma spinAction_apply_ae (M : Matrix Level Level ℂ) (x : AtomicWave) :
    ⇑(spinAction M x) =ᵐ[volume] fun k => Matrix.toEuclideanCLM (𝕜 := ℂ) M (x k) :=
  L2.fiberAction_apply_ae volume _ _

lemma lowerWave_complete : ∑ q, star (lowerWave q) * lowerWave q = excitedWave := by
  let A := fun q => outcomeMatrix 0 1 (some q)
  have h : (∑ q, star (A q) * A q) = Matrix.diagonal (fun a => (excited a : ℂ)) := by
    ext c d
    simpa only [A, Matrix.sum_apply, outcomeMatrix, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, star_mul, Complex.star_def, Complex.conj_ofReal,
      Matrix.diagonal_apply, Complex.ofReal_one, mul_one, one_mul, one_pow] using
      lowering_effect 1 c d
  simpa only [lowerWave, excitedWave, A, map_sum, map_mul, map_star] using congrArg spinAction h

/-- Absorption from the two counterpropagating beams raises the internal state and gives it
the corresponding signed momentum kick. Momentum is expressed as angular wave number. -/
@[expose] def absorptionWave (p : Parameters) : AtomicWave →L[ℂ] AtomicWave :=
  (p.rabi : ℂ) • ((momentumKick (-p.waveNumber)).toContinuousLinearMap * star (lowerWave 2) +
    (momentumKick p.waveNumber).toContinuousLinearMap * star (lowerWave 0))

/-- Optical Hamiltonian including stimulated emission and detuning in the rotating frame. -/
@[expose] def opticalWave (p : Parameters) : AtomicWave →L[ℂ] AtomicWave :=
  absorptionWave p + star (absorptionWave p) - (p.detuning : ℂ) • excitedWave

lemma excitedWave_eq : excitedWave = spinAction (Matrix.diagonal fun a => (excited a : ℂ)) := by
  rfl

lemma excitedWave_selfAdjoint : IsSelfAdjoint excitedWave := by
  change star excitedWave = excitedWave
  rw [excitedWave, ← map_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 2
  ext a
  simp

lemma opticalWave_selfAdjoint (p : Parameters) : IsSelfAdjoint (opticalWave p) := by
  have hd : IsSelfAdjoint (p.detuning : ℂ) := Complex.conj_ofReal _
  exact (IsSelfAdjoint.add_star_self (absorptionWave p)).sub
    (hd.smul excitedWave_selfAdjoint)

/-- The photon gain including its physical rate. -/
def photonGain (p : Parameters) : TraceClass AtomicWave →L[ℂ] TraceClass AtomicWave :=
  ((p.decay : ℝ) : ℂ) • ∑ q : Polarization, recoilChannel q p.waveNumber ∘L kraus (lowerWave q)

lemma photonGain_apply (p : Parameters) (T : TraceClass AtomicWave) :
    photonGain p T = ((p.decay : ℝ) : ℂ) • ∑ q : Polarization,
      recoilChannel q p.waveNumber (kraus (lowerWave q) T) := by simp [photonGain]

lemma lowerWave_eq (q : Polarization) : lowerWave q = spinAction (outcomeMatrix 0 1 (some q)) := by
  rfl

lemma outcomeMatrix_lower (q : Polarization) (a c : Level) :
    outcomeMatrix 0 1 (some q) a c = (lowering q a c : ℂ) := by simp [outcomeMatrix]

lemma photonGain_cp (p : Parameters) : IsCompletelyPositive (photonGain p) :=
  (isCompletelyPositive_sum _ fun q =>
    (recoilChannel_cp q p.waveNumber).comp (isCompletelyPositive_kraus (lowerWave q))).smul_ofReal
      p.decay.2

lemma photonGain_trace (p : Parameters) (T : TraceClass AtomicWave) :
    tracePairing 1 (photonGain p T) = tracePairing (((p.decay : ℝ) : ℂ) • excitedWave) T := by
  have ht := tracePairing_instrument lowerWave (fun q => recoilChannel q p.waveNumber)
    (fun q => recoilChannel_trace q p.waveNumber) T
  simp only [photonGain, smul_apply, sum_apply, ContinuousLinearMap.comp_apply, map_smul,
    ht, lowerWave_complete]
  change _ = tracePairingLinear (((p.decay : ℝ) : ℂ) • excitedWave) T
  rw [map_smul]
  rfl

/-- The bounded part of the full optical and continuous-recoil master equation on trace class. -/
def atomicPerturbation (p : Parameters) : TraceClass AtomicWave →L[ℂ] TraceClass AtomicWave :=
  masterPerturbation (opticalWave p) (((p.decay : ℝ) : ℂ) • excitedWave) (photonGain p)

/-- The action of the bounded trace-class generator, with its scalar coefficients collected. -/
lemma atomicPerturbation_apply (p : Parameters) (T : TraceClass AtomicWave) :
    atomicPerturbation p T =
      (-Complex.I) • (sandwich (opticalWave p) 1 T - sandwich 1 (opticalWave p) T) +
      photonGain p T -
      (((p.decay : ℝ) : ℂ) / 2) • (sandwich excitedWave 1 T + sandwich 1 excitedWave T) := by
  let s := ((p.decay : ℝ) : ℂ)
  have hl : sandwich (s • excitedWave) 1 T = s • sandwich excitedWave 1 T := by
    apply Subtype.ext
    rw [← operatorMap_apply (s • _), map_smul, operatorMap_apply, sandwich_apply, sandwich_apply,
      smul_mul_assoc, smul_mul_assoc]
  have hr : sandwich 1 (s • excitedWave) T = s • sandwich 1 excitedWave T := by
    apply Subtype.ext
    rw [← operatorMap_apply (s • _), map_smul, operatorMap_apply, sandwich_apply, sandwich_apply,
      mul_smul_comm]
  change masterPerturbation _ (s • excitedWave) _ T = _
  simp only [masterPerturbation, sub_apply, add_apply, smul_apply, hl, hr, ← smul_add, smul_smul]
  rw [mul_comm (2 : ℂ)⁻¹, ← div_eq_mul_inv]

lemma atomicPerturbation_trace (p : Parameters) (T : TraceClass AtomicWave) :
    tracePairing 1 (atomicPerturbation p T) = 0 :=
  tracePairing_masterPerturbation _ _ _ (photonGain_trace p) T

/-! ## E. Full trace-class evolution -/

/-- Kinetic dispersion in angular wave number. The kernel model uses the Fourier convention
with spatial phase `2 π ξ x`, so its Fourier coordinate is angular wave number divided by `2 π`. -/
def kineticDispersion (p : Parameters) (u : ℝ) : ℝ := p.kinetic * (u / (2 * Real.pi)) ^ 2

/-- At the two angular wave numbers of a density kernel, the one-particle energy difference
is exactly its kinetic symbol. The right wave number changes sign under conjugation. -/
lemma kineticDispersion_sub (p : Parameters) (ξ : Coordinates) :
    kineticDispersion p (2 * Real.pi * ξ 0) - kineticDispersion p (-(2 * Real.pi * ξ 1)) =
      kernelDispersion p.kinetic ξ := by
  simp [kineticDispersion, kernelDispersion, neg_div, mul_div_cancel_left₀, Real.pi_ne_zero]
  ring

lemma measurable_dispersion (p : Parameters) : Measurable (kineticDispersion p) := by
  unfold kineticDispersion
  fun_prop

/-- Free kinetic propagation, coherent two-beam coupling and spontaneous recoil on trace class. -/
def traceDynamics (p : Parameters) : IsometricEvolution (TraceClass AtomicWave) :=
  conjugationEvolution (L2.phaseMul volume (measurable_dispersion p))
    (L2.norm_phaseMul_apply _) (L2.phaseMul_zero _) (L2.phaseMul_add _)
    (L2.continuous_phaseMul _) (atomicPerturbation p)

lemma traceDynamics_free (p : Parameters) (s : ℝ) (T : TraceClass AtomicWave) :
    (traceDynamics p).free s T = kraus (L2.phaseMul volume (measurable_dispersion p) s) T := by
  rw [traceDynamics, conjugationEvolution_free]

lemma traceDynamics_generator (p : Parameters) (T : TraceClass AtomicWave) :
    (traceDynamics p).generator T = atomicPerturbation p T := by
  rw [traceDynamics, conjugationEvolution_generator]

/-- The variation-of-constants equation in momentum space with its kinetic propagator
and bounded master-equation generator written explicitly. -/
lemma traceMild_iff (p : Parameters) (T : TraceClass AtomicWave) (S : Set ℝ)
    (u : ℝ → TraceClass AtomicWave) :
    (traceDynamics p).IsMildOn T S u ↔ ContinuousOn u S ∧ ∀ t ∈ S,
      u t = kraus (L2.phaseMul volume (measurable_dispersion p) t) T +
        ∫ s in 0..t, kraus (L2.phaseMul volume (measurable_dispersion p) (t - s))
          (atomicPerturbation p (u s)) := by
  rw [IsometricEvolution.IsMildOn]
  simp only [traceDynamics, conjugationEvolution_free, conjugationEvolution_generator]

/-- Every finite-trace initial operator has a unique forward mild trajectory. Its trace is
conserved at every nonnegative real time. -/
lemma exists_unique_trace_mildSolution (p : Parameters) (T : TraceClass AtomicWave) :
    ∃ u, (traceDynamics p).IsMildOn T (Set.Ici 0) u ∧
      (∀ w, (traceDynamics p).IsMildOn T (Set.Ici 0) w → Set.EqOn u w (Set.Ici 0)) ∧
      ∀ t, 0 ≤ t → trace (u t).1 (u t).2 = trace T.1 T.2 := by
  refine ⟨(traceDynamics p).orbit T, (traceDynamics p).isMildOn_orbit T,
    fun _ hw => IsometricEvolution.eqOn_orbit hw, fun t ht => ?_⟩
  rw [← tracePairing_one_eq_trace, ← tracePairing_one_eq_trace]
  exact tracePairing_conjugationOrbit _ _ _ _ _ _ (atomicPerturbation_trace p) T ht

/-- The full channel at time `t`, acting on momentum-space trace-class operators. -/
@[expose] def traceChannel (p : Parameters) (t : ℝ≥0) :
    TraceClass AtomicWave →L[ℂ] TraceClass AtomicWave :=
  conjugationPropagator (L2.phaseMul volume (measurable_dispersion p))
    (L2.norm_phaseMul_apply _) (L2.phaseMul_zero _) (L2.phaseMul_add _)
    (L2.continuous_phaseMul _) (atomicPerturbation p) t

@[simp] lemma traceChannel_apply (p : Parameters) (t : ℝ≥0) (T : TraceClass AtomicWave) :
    traceChannel p t T = (traceDynamics p).orbit T t := by
  exact conjugationPropagator_apply _ _ _ _ _ _ _ _

@[simp] lemma traceChannel_zero (p : Parameters) :
    traceChannel p 0 = ContinuousLinearMap.id ℂ _ := by ext T : 1; simp

lemma traceChannel_add (p : Parameters) (s t : ℝ≥0) :
    traceChannel p (s + t) = traceChannel p s ∘L traceChannel p t := by
  ext T : 1
  simpa [add_comm s t] using (traceDynamics p).orbit_add T t.2 s.2

lemma continuous_traceChannel_apply (p : Parameters) (T : TraceClass AtomicWave) :
    Continuous (fun t : ℝ≥0 => traceChannel p t T) :=
  (traceDynamics p).continuous_propagator_apply T

/-- Complete positivity and trace conservation of the full free-space recoil semigroup. -/
lemma traceChannel_cp_trace (p : Parameters) (t : ℝ≥0) :
    IsCompletelyPositive (traceChannel p t) ∧ ∀ T : TraceClass AtomicWave,
      tracePairing 1 (traceChannel p t T) = tracePairing 1 T := by
  have hγ : IsSelfAdjoint ((p.decay : ℝ) : ℂ) := Complex.conj_ofReal _
  exact ⟨isCompletelyPositive_masterPropagator _ _ _ _ _ _ _ (opticalWave_selfAdjoint p)
    (hγ.smul excitedWave_selfAdjoint) _ (photonGain_cp p) t, fun T =>
      tracePairing_conjugationOrbit _ _ _ _ _ _ (atomicPerturbation_trace p) T t.2⟩

/-- Every initial density operator remains a density operator under the full master equation. -/
lemma traceChannel_density (p : Parameters) (t : ℝ≥0) {T : TraceClass AtomicWave}
    (hT : 0 ≤ T.1) (h₁ : trace T.1 T.2 = 1) :
    0 ≤ (traceChannel p t T).1 ∧ trace (traceChannel p t T).1 (traceChannel p t T).2 = 1 := by
  obtain ⟨hc, ht⟩ := traceChannel_cp_trace p t
  exact ⟨hc.nonneg hT, by rw [← tracePairing_one_eq_trace, ht, tracePairing_one_eq_trace, h₁]⟩

end ColdAtoms.QuantumPolarizationCooling
