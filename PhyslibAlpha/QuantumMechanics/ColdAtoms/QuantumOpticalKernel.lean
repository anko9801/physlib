/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.QuantumKernelRepresentation

/-!
# Plane-wave optical operators on density kernels

A plane wave carries both a momentum translation and an arbitrary internal matrix.

## i. Overview

The signed translation convention in momentum space determines the position phase. Independent
waves on the two sides of a density operator act by left and right matrix multiplication with
opposite phases.

## ii. Key results

- `positionKernel_planeWaveSum_left` and `positionKernel_planeWaveSum_right` treat any finite
  matrix-valued trigonometric polynomial.
- `positionKernel_traceChannel` intertwines the full continuous-recoil evolutions.
- `existsUnique_density_positionKernel` recovers the unique physical density operator.

## iii. Table of contents

- A. Plane-wave operators
- B. The two-beam Hamiltonian
- C. The full master equation

## iv. References

None.
-/

public noncomputable section

namespace ColdAtoms.QuantumPolarizationCooling

open MeasureTheory PhyslibAlpha.ProbabilisticTheory PhyslibAlpha.ProbabilisticTheory.TraceClass
open ContinuousLinearMap
open scoped ComplexConjugate NNReal

/-! ## A. Plane-wave operators -/

/-- An internal transition accompanied by a translation in angular wave number. -/
def planeWave (l : ℝ) (M : Matrix Level Level ℂ) : AtomicWave →L[ℂ] AtomicWave :=
  (momentumKick l).toContinuousLinearMap * spinAction M

/-- Momentum translations form an additive one-parameter group of isometries. -/
lemma momentumKick_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (l r : ℝ) (v : MomentumWave E) :
    momentumKick (l + r) v = momentumKick l (momentumKick r v) := by
  apply Lp.ext
  filter_upwards [momentumKick_apply_ae (l + r) v, momentumKick_apply_ae l (momentumKick r v),
    (momentumKick_apply_ae r v).comp_tendsto
      (measurePreserving_add_left volume l).quasiMeasurePreserving.tendsto_ae] with u ha hb hc
  apply ha.trans
  simpa only [Function.comp_apply, add_left_comm, add_assoc] using (hb.trans hc).symm

/-- A zero kick is the identity for an arbitrary internal Hilbert space. -/
lemma momentumKick_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    (momentumKick (E := E) 0).toContinuousLinearMap = 1 := by
  ext v : 1
  apply Lp.ext
  change ⇑(momentumKick 0 v) =ᵐ[volume] ⇑v
  simpa only [zero_add] using momentumKick_apply_ae 0 v

lemma star_momentumKick {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (l : ℝ) : star (momentumKick (E := E) l).toContinuousLinearMap =
      (momentumKick (-l)).toContinuousLinearMap := by
  let A := (momentumKick (E := E) l).toContinuousLinearMap
  let D := (momentumKick (E := E) (-l)).toContinuousLinearMap
  have hu : A * D = 1 := by
    ext v : 1
    change momentumKick l (momentumKick (-l) v) = _
    rw [← momentumKick_add, add_neg_cancel]
    exact DFunLike.congr_fun momentumKick_zero v
  have hi : star A * A = 1 := (momentumKick (E := E) l).adjoint_comp_self
  change star A = D
  calc star A = star A * (A * D) := by rw [hu, mul_one]
       _ = D := by rw [← mul_assoc, hi, one_mul]

private lemma kick_spin_comm (l : ℝ) (M : Matrix Level Level ℂ) :
    spinAction M * (momentumKick l).toContinuousLinearMap =
      (momentumKick l).toContinuousLinearMap * spinAction M := by
  ext v : 1
  apply Lp.ext
  filter_upwards [spinAction_apply_ae M (momentumKick l v), momentumKick_apply_ae l v,
    momentumKick_apply_ae l (spinAction M v), (spinAction_apply_ae M v).comp_tendsto
      (measurePreserving_add_left volume l).quasiMeasurePreserving.tendsto_ae] with u ha hb hc hd
  exact (ha.trans (congrArg _ hb)).trans (hc.trans hd).symm

lemma star_planeWave (l : ℝ) (M : Matrix Level Level ℂ) :
    star (planeWave l M) = planeWave (-l) (star M) := by
  rw [planeWave, star_mul, ← map_star, star_momentumKick, kick_spin_comm, planeWave]

/-- On a position kernel, two independent plane waves give their phase difference and
ordinary matrix multiplication on the internal indices. -/
lemma positionKernel_planeWave (l r : ℝ) (M N : Matrix Level Level ℂ) (T : TraceClass AtomicWave)
    (a b : Level) : ⇑(positionKernel (sandwich (planeWave l M) (star (planeWave r N)) T) a b)
      =ᵐ[volume] fun ξ => Complex.exp (↑(r * ξ 1 - l * ξ 0) * Complex.I) *
        ∑ i, ∑ j, (M a i * conj (N b j)) * positionKernel T i j ξ := by
  let S := sandwich (spinAction M) (star (spinAction N)) T
  have h : sandwich (planeWave l M) (star (planeWave r N)) T =
      sandwich (momentumKick l).toContinuousLinearMap (star (momentumKick r).toContinuousLinearMap)
        S := by
    apply Subtype.ext
    simp only [S, sandwich_apply, planeWave, star_mul, mul_assoc]
  rw [h]
  apply (positionKernel_kicks_ae l r S a b).trans
  have hs : ⇑(positionKernel S a b) =ᵐ[volume]
      ∑ i, ∑ j, (fun ξ => (M a i * conj (N b j)) * positionKernel T i j ξ) := by
    rw [show positionKernel S a b = _ from positionKernel_spin M N T a b]
    refine (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun i _ => ?_)
    exact (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun j _ => Lp.coeFn_smul _ _)
  filter_upwards [hs] with ξ hξ
  simp only [hξ, Finset.sum_apply]

@[simp] lemma planeWave_zero_one : planeWave 0 1 = 1 := by
  rw [planeWave, momentumKick_zero, map_one, mul_one]

lemma positionKernel_planeWave_left (l : ℝ) (M : Matrix Level Level ℂ) (T : TraceClass AtomicWave)
    (a b : Level) : ⇑(positionKernel (sandwich (planeWave l M) 1 T) a b) =ᵐ[volume] fun ξ =>
      Complex.exp (↑(-(l * ξ 0)) * Complex.I) * ∑ i, M a i * positionKernel T i b ξ := by
  classical
  have h := positionKernel_planeWave l 0 M 1 T a b
  simp only [planeWave_zero_one, star_one, zero_mul, zero_sub] at h
  apply h.trans (ae_of_all _ fun ξ => ?_)
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single b]
  · simp
  · intro j _ hj
    simp [Matrix.one_apply_ne hj.symm]
  · simp

lemma positionKernel_planeWave_right (l : ℝ) (M : Matrix Level Level ℂ) (T : TraceClass AtomicWave)
    (a b : Level) : ⇑(positionKernel (sandwich 1 (star (planeWave l M)) T) a b) =ᵐ[volume] fun ξ =>
      Complex.exp (↑(l * ξ 1) * Complex.I) * ∑ j, conj (M b j) * positionKernel T a j ξ := by
  classical
  have h := positionKernel_planeWave 0 l 1 M T a b
  simp only [planeWave_zero_one, zero_mul, sub_zero] at h
  apply h.trans (ae_of_all _ fun ξ => ?_)
  dsimp only
  congr 1
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hi
    simp [Matrix.one_apply_ne hi.symm]
  · simp

/-- A finite superposition of plane waves with arbitrary internal matrices. -/
def planeWaveSum {I : Type*} [Fintype I] (l : I → ℝ) (M : I → Matrix Level Level ℂ) :
    AtomicWave →L[ℂ] AtomicWave := ∑ i, planeWave (l i) (M i)

/-- The matrix-valued trigonometric polynomial in the position representation. -/
def planeWaveSymbol {I : Type*} [Fintype I] (l : I → ℝ) (M : I → Matrix Level Level ℂ)
    (z : ℝ) (a b : Level) : ℂ := ∑ i, Complex.exp (↑(-(l i * z)) * Complex.I) * M i a b

/-- Left optical action for any finite set of frequencies, with arbitrary interference and
arbitrary complex coupling matrices. -/
lemma positionKernel_planeWaveSum_left {I : Type*} [Fintype I] (l : I → ℝ)
    (M : I → Matrix Level Level ℂ) (T : TraceClass AtomicWave) (a b : Level) :
    ⇑(positionKernel (sandwich (planeWaveSum l M) 1 T) a b) =ᵐ[volume] fun ξ =>
      ∑ c, planeWaveSymbol l M (ξ 0) a c * positionKernel T c b ξ := by
  rw [planeWaveSum, sandwich_sum_left, map_sum, Finset.sum_apply, Finset.sum_apply]
  apply (Lp.coeFn_finsetSum _ _).trans
  apply (eventuallyEq_sum fun i _ => positionKernel_planeWave_left (l i) (M i) T a b).trans
  exact ae_of_all _ fun ξ => by
    simp only [Finset.sum_apply, planeWaveSymbol, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]

/-- Right adjoint optical action for any finite matrix-valued trigonometric polynomial. -/
lemma positionKernel_planeWaveSum_right {I : Type*} [Fintype I] (l : I → ℝ)
    (M : I → Matrix Level Level ℂ) (T : TraceClass AtomicWave) (a b : Level) :
    ⇑(positionKernel (sandwich 1 (star (planeWaveSum l M)) T) a b) =ᵐ[volume] fun ξ =>
      ∑ d, conj (planeWaveSymbol l M (ξ 1) b d) * positionKernel T a d ξ := by
  rw [planeWaveSum, star_sum, sandwich_sum_right, map_sum, Finset.sum_apply, Finset.sum_apply]
  apply (Lp.coeFn_finsetSum _ _).trans
  apply (eventuallyEq_sum fun i _ => positionKernel_planeWave_right (l i) (M i) T a b).trans
  exact ae_of_all _ fun ξ => by
    simp only [Finset.sum_apply, planeWaveSymbol, map_sum, map_mul, ← Complex.exp_conj,
      map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, neg_mul_neg, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]

/-! ## B. The two-beam Hamiltonian -/

private def laserFrequency (p : Parameters) : Fin 5 → ℝ :=
  ![-p.waveNumber, p.waveNumber, p.waveNumber, -p.waveNumber, 0]

private def laserMatrix (p : Parameters) : Fin 5 → Matrix Level Level ℂ :=
  let A := fun q => outcomeMatrix 0 1 (some q)
  ![(p.rabi : ℂ) • star (A 2), (p.rabi : ℂ) • star (A 0),
    (p.rabi : ℂ) • A 2, (p.rabi : ℂ) • A 0,
    -(p.detuning : ℂ) • Matrix.diagonal (fun a => (excited a : ℂ))]

private lemma planeWave_smul (l : ℝ) (s : ℂ) (M : Matrix Level Level ℂ) :
    planeWave l (s • M) = s • planeWave l M := by simp [planeWave]

private lemma opticalWave_sum (p : Parameters) :
    opticalWave p = planeWaveSum (laserFrequency p) (laserMatrix p) := by
  let A := fun q => outcomeMatrix 0 1 (some q)
  have ha : absorptionWave p =
      (p.rabi : ℂ) • (planeWave (-p.waveNumber) (star (A 2)) +
        planeWave p.waveNumber (star (A 0))) := by
    simp only [A, absorptionWave, planeWave, lowerWave_eq, map_star]
  simp only [opticalWave, ha, planeWaveSum, Fin.sum_univ_succ, laserFrequency, laserMatrix,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    planeWave_smul, smul_add, A]
  rw [show planeWave 0 (Matrix.diagonal fun a => (excited a : ℂ)) = excitedWave by
    rw [planeWave, momentumKick_zero, one_mul, excitedWave_eq]]
  have hs (U V : AtomicWave →L[ℂ] AtomicWave) : star (U + V) = star U + star V := star_add U V
  have hr (U : AtomicWave →L[ℂ] AtomicWave) : star ((p.rabi : ℂ) • U) = (p.rabi : ℂ) • star U :=
    (star_smul ..).trans (congrArg (· • star U) (Complex.conj_ofReal p.rabi))
  simp only [hs, hr, star_planeWave, star_star, neg_neg]
  module

private lemma optical_symbol (p : Parameters) (z : ℝ) (a b : Level) :
    planeWaveSymbol (laserFrequency p) (laserMatrix p) z a b = optical p z a b := by
  classical
  rw [optical_eq_lowering]
  simp only [planeWaveSymbol, Fin.sum_univ_succ, laserFrequency, laserMatrix, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Matrix.smul_apply,
    smul_eq_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, outcomeMatrix_lower,
    Complex.star_def, Complex.conj_ofReal, neg_mul, neg_neg, zero_mul, neg_zero,
    Complex.ofReal_zero,
    Complex.exp_zero, one_mul, Matrix.diagonal_apply]
  ring

/-- The full coherent Hamiltonian acts on the first position argument by the optical matrix
of the master equation. -/
lemma positionKernel_optical_left (p : Parameters) (T : TraceClass AtomicWave) (a b : Level) :
    ⇑(positionKernel (sandwich (opticalWave p) 1 T) a b) =ᵐ[volume] fun ξ =>
      ∑ c, optical p (ξ 0) a c * positionKernel T c b ξ := by
  simpa only [← opticalWave_sum, optical_symbol] using
    positionKernel_planeWaveSum_left (laserFrequency p) (laserMatrix p) T a b

/-- On the second position argument the same Hamiltonian multiplies the kernel on the right. -/
lemma positionKernel_optical_right (p : Parameters) (T : TraceClass AtomicWave) (a b : Level) :
    ⇑(positionKernel (sandwich 1 (opticalWave p) T) a b) =ᵐ[volume] fun ξ =>
      ∑ d, optical p (ξ 1) d b * positionKernel T a d ξ := by
  simpa only [← opticalWave_sum, (opticalWave_selfAdjoint p).star_eq, optical_symbol, conj_optical]
    using positionKernel_planeWaveSum_right (laserFrequency p) (laserMatrix p) T a b

/-! ## C. The full master equation -/

/-- The complete bounded Lindblad generator intertwines through the injective position kernel
map for all trace-class inputs. -/
lemma positionKernel_generator (p : Parameters) (T : TraceClass AtomicWave) :
    positionKernel (atomicPerturbation p T) = generator p (positionKernel T) := by
  funext a b
  let P := ContinuousLinearMap.proj b ∘L ContinuousLinearMap.proj a ∘L positionKernel
  let L := P (sandwich (opticalWave p) 1 T)
  let R := P (sandwich 1 (opticalWave p) T)
  let G := P (photonGain p T)
  let K := positionKernel T a b
  let s := ((p.decay : ℝ) : ℂ) / 2
  let d := (excited a : ℂ) + (excited b : ℂ)
  have he : P (atomicPerturbation p T) = (-Complex.I) • (L - R) + G - (s * d) • K := by
    rw [atomicPerturbation_apply, map_sub, map_add, map_smul, map_sub, map_smul, map_add]
    change _ + G - s • (_ + _) = _
    rw [show P (sandwich excitedWave 1 T) = (excited a : ℂ) • K from
      positionKernel_excited_left T a b, show P (sandwich 1 excitedWave T) = (excited b : ℂ) • K
        from positionKernel_excited_right T a b, ← add_smul, smul_smul]
  apply Lp.ext
  change ⇑(P (atomicPerturbation p T)) =ᵐ[volume] _
  rw [he]
  filter_upwards [Lp.coeFn_sub ((-Complex.I) • (L - R) + G) ((s * d) • K),
    Lp.coeFn_add ((-Complex.I) • (L - R)) G, Lp.coeFn_smul (-Complex.I) (L - R),
    Lp.coeFn_sub L R, Lp.coeFn_smul (s * d) K, positionKernel_optical_left p T a b,
    positionKernel_optical_right p T a b, positionKernel_photonGain_ae p T a b,
    generator_apply_ae p (positionKernel T) a b] with ξ he ha hc hl hd hL hR hG hgen
  change L ξ = _ at hL
  change R ξ = _ at hR
  change G ξ = _ at hG
  rw [he, Pi.sub_apply, ha, Pi.add_apply, hc, Pi.smul_apply, hl, Pi.sub_apply, hd, Pi.smul_apply,
    hL, hR, hG, hgen, sum_generatorEntry p a b ξ (fun i j => positionKernel T i j ξ)]
  simp only [s, d, K, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_add]

/-- For every trace-class initial operator and every nonnegative time, the trace-preserving
completely positive evolution gives precisely the independently constructed Hilbert–Schmidt
position-kernel solution. -/
lemma positionKernel_traceChannel (p : Parameters) (t : ℝ≥0) (T : TraceClass AtomicWave) :
    positionKernel (traceChannel p t T) = propagator p t (positionKernel T) := by
  rw [traceChannel_apply, propagator_apply]
  apply IsometricEvolution.map_orbit (p := traceDynamics p) (q := dynamics p)
    (positionKernel.restrictScalars ℝ) _ _ t.2
  · intro s S
    rw [traceDynamics_free]
    exact positionKernel_free p S s
  · intro S
    rw [traceDynamics_generator]
    exact positionKernel_generator p S

open scoped ComplexOrder in
/-- Each Hilbert–Schmidt trajectory starting from a density operator has a unique positive
trace-one trace-class representative at every forward time. -/
lemma existsUnique_density_positionKernel (p : Parameters) (t : ℝ≥0) {T : TraceClass AtomicWave}
    (hT : 0 ≤ T.1) (h₁ : trace T.1 T.2 = 1) :
    ∃! S : TraceClass AtomicWave, (0 ≤ S.1 ∧ trace S.1 S.2 = 1) ∧
      positionKernel S = propagator p t (positionKernel T) := by
  exact ⟨traceChannel p t T, ⟨traceChannel_density p t hT h₁, positionKernel_traceChannel p t T⟩,
    fun S hS => positionKernel_injective (hS.2.trans (positionKernel_traceChannel p t T).symm)⟩

end ColdAtoms.QuantumPolarizationCooling
