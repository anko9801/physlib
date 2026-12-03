/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.Mathematics.Analysis.IsometricLaplace
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.TraceClass.Lindblad
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.TraceClass.SelfAdjoint

/-!
# The minimal resolvent of a bounded Lindblad generator

For bounded generators the minimal solution is the solution of the master equation.

## i. Overview

A bounded Lindblad perturbation `D = -i[H₀, ·] - ½{P, ·} + J` of a strongly continuous unitary
conjugation group has a unique mild solution on trace class, the propagator
`conjugationPropagator`. Its Laplace transform `R` at a rate `r > ‖D‖` restricts to self-adjoint
trace class. Removing the gain `J` gives the free resolvent `R⁰`, and the second resolvent
identity `R = R⁰ + R J R⁰` shows that `R` is a positive solution of the equation whose least
positive solution is the minimal resolvent `∑ R⁰ (J R⁰)ⁿ` of Davies and Fagnola. When the
effect of the gain is `P`, both are trace preserving, so they agree. In the bounded case the
minimal quantum dynamical semigroup is the solution of the master equation.

## ii. Key results

- `SelfAdjointTraceClass.masterResolvent` : the Laplace transform of the master propagator.
- `SelfAdjointTraceClass.coe_masterResolvent` : it is the Laplace transform on trace class.
- `SelfAdjointTraceClass.masterData` : the resolvent data of the master equation.
- `SelfAdjointTraceClass.masterResolvent_eq_minimalResolvent` : the Laplace transform of the
  master propagator is the minimal resolvent.

## iii. Table of contents

- A. Positivity of Laplace transforms
- B. The evolution on self-adjoint trace class
- C. The Lindblad generator
- D. The resolvent of the master equation
- E. Identification with the minimal resolvent

## iv. References

E. B. Davies, *Quantum dynamical semigroups and the neutron diffusion equation*,
Rep. Math. Phys. 11 (1977), 169–188.
https://doi.org/10.1016/0034-4877(77)90059-3

A. M. Chebotarev and F. Fagnola, *Sufficient conditions for conservativity of minimal quantum
dynamical semigroups*, J. Funct. Anal. 153 (1998), 382–404.
https://doi.org/10.1006/jfan.1997.3189
-/

public noncomputable section

namespace PhyslibAlpha.ProbabilisticTheory.TraceClass

open MeasureTheory Set ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma isCompletelyPositive_zero : IsCompletelyPositive (0 : TraceClass H →L[ℂ] TraceClass H) := by
  intro n T _ v
  simp [show (0 : TraceClass H).1 = 0 from rfl]

/-- A completely positive map preserves self-adjointness, since every self-adjoint operator is a
difference of positive ones. -/
lemma IsCompletelyPositive.isSelfAdjoint {Φ : TraceClass H →L[ℂ] TraceClass H}
    (hΦ : IsCompletelyPositive Φ) {T : TraceClass H} (hT : IsSelfAdjoint T.1) :
    IsSelfAdjoint (Φ T).1 := by
  obtain ⟨a, b, ha, hb, h⟩ := SelfAdjointTraceClass.exists_sub_eq ⟨T, hT⟩
  have hT' : T = a.1 - b.1 := congrArg Subtype.val h
  rw [hT', map_sub]
  exact (IsSelfAdjoint.of_nonneg (hΦ.nonneg (T := a.1) ha)).sub
    (IsSelfAdjoint.of_nonneg (hΦ.nonneg (T := b.1) hb))

lemma masterPerturbation_zero_add (H₀ P : H →L[ℂ] H) (J : TraceClass H →L[ℂ] TraceClass H) :
    masterPerturbation H₀ P 0 + J = masterPerturbation H₀ P J := by
  simp only [masterPerturbation, add_zero]
  abel

/-- The Lindblad generator preserves self-adjointness when its gain does. -/
lemma isSelfAdjoint_masterPerturbation (H₀ P : H →L[ℂ] H) (hH : IsSelfAdjoint H₀)
    (hP : IsSelfAdjoint P) (J : TraceClass H →L[ℂ] TraceClass H)
    (hJ : ∀ T : TraceClass H, IsSelfAdjoint T.1 → IsSelfAdjoint (J T).1) {T : TraceClass H}
    (hT : IsSelfAdjoint T.1) : IsSelfAdjoint (masterPerturbation H₀ P J T).1 := by
  have hJT := hJ T hT
  rw [← operatorMap_apply]
  simp only [masterPerturbation, sub_apply, smul_apply, add_apply, map_sub, map_add, map_smul,
    operatorMap_apply, sandwich_apply, one_mul, mul_one]
  unfold IsSelfAdjoint at *
  simp only [star_sub, star_add, star_smul, star_mul, hH, hP, hT, hJT,
    Complex.star_def, map_neg, Complex.conj_I, map_inv₀, map_ofNat]
  simp only [neg_neg, neg_smul, smul_sub, smul_add]
  abel

namespace SelfAdjointTraceClass

/-! ## A. Positivity of Laplace transforms -/

/-- The diagonal matrix element `x ↦ Re ⟪v, x v⟫` as a real functional. -/
@[expose] def diagonal (v : H) : SelfAdjointTraceClass H →L[ℝ] ℝ :=
  Complex.reCLM ∘L ((matrixElement v v).restrictScalars ℝ ∘L (selfAdjointSubmodule H).subtypeL)

lemma diagonal_apply (v : H) (x : SelfAdjointTraceClass H) :
    diagonal v x = (⟪v, op x v⟫_ℂ).re := by
  change (matrixElement v v x.1).re = _
  rw [matrixElement_apply]
  rfl

lemma nonneg_iff_diagonal (x : SelfAdjointTraceClass H) : 0 ≤ x ↔ ∀ v, 0 ≤ diagonal v x := by
  refine ⟨fun hx v => by rw [diagonal_apply]; exact real_inner_nonneg_of_nonneg (T := op x) hx v,
    fun h => ?_⟩
  change 0 ≤ op x
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_op x, fun v => ?_⟩
  have hv := h v
  rw [diagonal_apply, ← inner_conj_symm, Complex.conj_re] at hv
  exact hv

lemma smul_nonneg_of_nonneg {c : ℝ} (hc : 0 ≤ c) {x : SelfAdjointTraceClass H} (hx : 0 ≤ x) :
    0 ≤ c • x :=
  (nonneg_iff_diagonal _).2 fun v => by
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg hc ((nonneg_iff_diagonal _).1 hx v)

/-- The positive cone is stable under integration. -/
lemma integral_nonneg {f : ℝ → SelfAdjointTraceClass H} (hi : IntegrableOn f (Ioi 0))
    (hf : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t) : 0 ≤ ∫ t in Ioi 0, f t := by
  refine (nonneg_iff_diagonal _).2 fun v => ?_
  rw [← (diagonal v).integral_comp_comm hi]
  exact setIntegral_nonneg measurableSet_Ioi fun t ht => (nonneg_iff_diagonal _).1 (hf t ht) v

lemma norm_restrict_le (Φ : TraceClass H →L[ℂ] TraceClass H)
    (hΦ : ∀ T : TraceClass H, IsSelfAdjoint T.1 → IsSelfAdjoint (Φ T).1) :
    ‖restrict Φ hΦ‖ ≤ ‖Φ‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun x => Φ.le_opNorm x.1

lemma realTrace_restrict (Φ : TraceClass H →L[ℂ] TraceClass H)
    (hΦ : ∀ T : TraceClass H, IsSelfAdjoint T.1 → IsSelfAdjoint (Φ T).1)
    (x : SelfAdjointTraceClass H) : realTrace (restrict Φ hΦ x) = (tracePairing 1 (Φ x.1)).re :=
  rfl

/-! ## B. The evolution on self-adjoint trace class -/

variable (U : ℝ → H →L[ℂ] H) (hu : ∀ t x, ‖U t x‖ = ‖x‖)
    (h₀ : U 0 = 1) (hm : ∀ s t, U (s + t) = U s * U t)
    (hc : ∀ x, Continuous (fun t => U t x))

/-- The unitary conjugation group acting on self-adjoint trace class. -/
@[expose] def conjugationGroup : IsometricGroup (SelfAdjointTraceClass H) where
  free t := restrict (kraus (U t)) fun _ hT => isSelfAdjoint_kraus _ hT
  free_norm t x := by
    change ‖kraus (U t) x.1‖ = ‖x.1‖
    rw [← conjugationEvolution_free U hu h₀ hm hc 0]
    exact (conjugationEvolution U hu h₀ hm hc 0).free_norm t x.1
  free_zero x := Subtype.ext (by
    change kraus (U 0) x.1 = x.1
    rw [← conjugationEvolution_free U hu h₀ hm hc 0]
    exact (conjugationEvolution U hu h₀ hm hc 0).free_zero x.1)
  free_add s t x := Subtype.ext (by
    change kraus (U s) (kraus (U t) x.1) = kraus (U (s + t)) x.1
    simp only [← conjugationEvolution_free U hu h₀ hm hc 0]
    exact (conjugationEvolution U hu h₀ hm hc 0).free_add s t x.1)
  free_joint := by
    refine continuous_induced_rng.2 ?_
    change Continuous fun z : ℝ × SelfAdjointTraceClass H => kraus (U z.1) z.2.1
    have h := (conjugationEvolution U hu h₀ hm hc 0).free_joint
    simp only [conjugationEvolution_free] at h
    exact h.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

/-- The conjugation group perturbed by a bounded generator that preserves self-adjointness. -/
@[expose] def evolution (D : TraceClass H →L[ℂ] TraceClass H)
    (hD : ∀ T : TraceClass H, IsSelfAdjoint T.1 → IsSelfAdjoint (D T).1) :
    IsometricEvolution (SelfAdjointTraceClass H) :=
  { conjugationGroup U hu h₀ hm hc with generator := restrict D hD }

/-- The trace is invariant under unitary conjugation. -/
lemma realTrace_free (D : TraceClass H →L[ℂ] TraceClass H)
    (hD : ∀ T : TraceClass H, IsSelfAdjoint T.1 → IsSelfAdjoint (D T).1) (t : ℝ)
    (x : SelfAdjointTraceClass H) :
    realTrace ((evolution U hu h₀ hm hc D hD).free t x) = realTrace x := by
  change (tracePairing 1 (kraus (U t) x.1)).re = (tracePairing 1 x.1).re
  have hiso : star (U t) * U t = 1 := (U t).norm_map_iff_adjoint_comp_self.mp (hu t)
  rw [tracePairing_kraus, mul_one, hiso]

/-- The evolution on self-adjoint trace class is the restriction of the one on trace class. -/
lemma coe_orbit (D : TraceClass H →L[ℂ] TraceClass H)
    (hD : ∀ T : TraceClass H, IsSelfAdjoint T.1 → IsSelfAdjoint (D T).1)
    (x : SelfAdjointTraceClass H) {t : ℝ} (ht : 0 ≤ t) :
    ((evolution U hu h₀ hm hc D hD).orbit x t : TraceClass H) =
      (conjugationEvolution U hu h₀ hm hc D).orbit x.1 t :=
  IsometricEvolution.map_orbit (p := evolution U hu h₀ hm hc D hD)
    (q := conjugationEvolution U hu h₀ hm hc D) (selfAdjointSubmodule H).subtypeL
    (fun t y => (conjugationEvolution_free U hu h₀ hm hc D t y.1).symm)
    (fun y => (conjugationEvolution_generator U hu h₀ hm hc D y.1).symm) ht

/-! ## C. The Lindblad generator -/

variable (H₀ P : H →L[ℂ] H) (hH : IsSelfAdjoint H₀) (hP : IsSelfAdjoint P)

/-- The master evolution with Hamiltonian `H₀`, loss `P` and completely positive gain `J`, on
self-adjoint trace class. -/
@[expose] def masterEvolution (J : TraceClass H →L[ℂ] TraceClass H)
    (hJ : IsCompletelyPositive J) : IsometricEvolution (SelfAdjointTraceClass H) :=
  evolution U hu h₀ hm hc (masterPerturbation H₀ P J)
    fun _ hT => isSelfAdjoint_masterPerturbation H₀ P hH hP J (fun _ hS => hJ.isSelfAdjoint hS) hT

/-- The master evolution preserves the positive cone. -/
lemma masterEvolution_orbit_nonneg (J : TraceClass H →L[ℂ] TraceClass H)
    (hJ : IsCompletelyPositive J) {x : SelfAdjointTraceClass H} (hx : 0 ≤ x) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ (masterEvolution U hu h₀ hm hc H₀ P hH hP J hJ).orbit x t := by
  change 0 ≤ ((masterEvolution U hu h₀ hm hc H₀ P hH hP J hJ).orbit x t : TraceClass H).1
  rw [masterEvolution, coe_orbit U hu h₀ hm hc _ _ x ht]
  exact (isCompletelyPositive_masterPropagator U hu h₀ hm hc H₀ P hH hP J hJ ⟨t, ht⟩).nonneg
    (T := x.1) hx

lemma norm_masterEvolution_generator_lt (J : TraceClass H →L[ℂ] TraceClass H)
    (hJ : IsCompletelyPositive J) {r : ℝ} (hr : ‖masterPerturbation H₀ P J‖ < r) :
    ‖(masterEvolution U hu h₀ hm hc H₀ P hH hP J hJ).generator‖ < r := by
  refine lt_of_le_of_lt ?_ hr
  exact norm_restrict_le (masterPerturbation H₀ P J) fun _ hT =>
    isSelfAdjoint_masterPerturbation H₀ P hH hP J (fun _ hS => hJ.isSelfAdjoint hS) hT

/-! ## D. The resolvent of the master equation -/

/-- The Laplace transform `ρ ↦ ∫₀^∞ e^{-r t} ρ(t) dt` of the master-equation propagator, at a
rate `r` above the norm of the Lindblad generator. -/
@[expose] def masterResolvent (J : TraceClass H →L[ℂ] TraceClass H)
    (hJ : IsCompletelyPositive J) {r : ℝ} (hr : ‖masterPerturbation H₀ P J‖ < r) :
    SelfAdjointTraceClass H →L[ℝ] SelfAdjointTraceClass H :=
  (masterEvolution U hu h₀ hm hc H₀ P hH hP J hJ).resolvent
    (norm_masterEvolution_generator_lt U hu h₀ hm hc H₀ P hH hP J hJ hr)

/-- The resolvent is the Laplace transform of `conjugationPropagator` on trace class. -/
lemma coe_masterResolvent (J : TraceClass H →L[ℂ] TraceClass H)
    (hJ : IsCompletelyPositive J) {r : ℝ} (hr : ‖masterPerturbation H₀ P J‖ < r)
    (x : SelfAdjointTraceClass H) :
    (masterResolvent U hu h₀ hm hc H₀ P hH hP J hJ hr x : TraceClass H) =
      ∫ t in Ioi 0, Real.exp (-r * t) •
        conjugationPropagator U hu h₀ hm hc (masterPerturbation H₀ P J) t.toNNReal x.1 := by
  rw [masterResolvent, IsometricEvolution.resolvent_apply, IsometricEvolution.laplaceOrbit]
  refine ((selfAdjointSubmodule H).subtypeL.integral_comp_comm
    ((masterEvolution U hu h₀ hm hc H₀ P hH hP J hJ).integrableOn_laplaceOrbit
      (norm_masterEvolution_generator_lt U hu h₀ hm hc H₀ P hH hP J hJ hr) x)).symm.trans
    (setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
  rw [map_smul, conjugationPropagator_apply, Real.coe_toNNReal t (le_of_lt ht)]
  exact congrArg (Real.exp (-r * t) • ·) (coe_orbit U hu h₀ hm hc _ _ x (le_of_lt ht))

lemma masterResolvent_nonneg (J : TraceClass H →L[ℂ] TraceClass H)
    (hJ : IsCompletelyPositive J) {r : ℝ} (hr : ‖masterPerturbation H₀ P J‖ < r)
    {x : SelfAdjointTraceClass H} (hx : 0 ≤ x) :
    0 ≤ masterResolvent U hu h₀ hm hc H₀ P hH hP J hJ hr x := by
  rw [masterResolvent, IsometricEvolution.resolvent_apply, IsometricEvolution.laplaceOrbit]
  exact integral_nonneg ((masterEvolution U hu h₀ hm hc H₀ P hH hP J hJ).integrableOn_laplaceOrbit
      (norm_masterEvolution_generator_lt U hu h₀ hm hc H₀ P hH hP J hJ hr) x)
    fun t ht => smul_nonneg_of_nonneg (Real.exp_pos _).le
      (masterEvolution_orbit_nonneg U hu h₀ hm hc H₀ P hH hP J hJ hx (le_of_lt ht))

variable (J : TraceClass H →L[ℂ] TraceClass H) (hJ : IsCompletelyPositive J)
    (hJP : ∀ T, tracePairing 1 (J T) = tracePairing P T)

include hJP in
/-- When the effect of the gain is the loss `P`, the master resolvent conserves the trace. -/
lemma rate_mul_realTrace_masterResolvent {r : ℝ} (hr : ‖masterPerturbation H₀ P J‖ < r)
    (x : SelfAdjointTraceClass H) :
    r * realTrace (masterResolvent U hu h₀ hm hc H₀ P hH hP J hJ hr x) = realTrace x := by
  have h := (masterEvolution U hu h₀ hm hc H₀ P hH hP J hJ).rate_mul_map_resolvent realTrace
    (realTrace_free U hu h₀ hm hc _ _)
    (norm_masterEvolution_generator_lt U hu h₀ hm hc H₀ P hH hP J hJ hr) x
  rw [masterResolvent, h]
  change _ + (tracePairing 1 (masterPerturbation H₀ P J _)).re = _
  rw [tracePairing_masterPerturbation H₀ P J hJP, Complex.zero_re, add_zero]

include hJP in
/-- Without the gain, the trace lost by the free resolvent is the trace the gain returns. -/
lemma rate_mul_realTrace_freeResolvent {r : ℝ} (hr : ‖masterPerturbation H₀ P 0‖ < r)
    (x : SelfAdjointTraceClass H) :
    r * realTrace (masterResolvent U hu h₀ hm hc H₀ P hH hP 0 isCompletelyPositive_zero hr x) +
      realTrace (restrict J (fun _ hT => hJ.isSelfAdjoint hT)
        (masterResolvent U hu h₀ hm hc H₀ P hH hP 0 isCompletelyPositive_zero hr x)) =
      realTrace x := by
  have h := IsometricEvolution.rate_mul_map_resolvent
    (masterEvolution U hu h₀ hm hc H₀ P hH hP 0 isCompletelyPositive_zero) realTrace
    (realTrace_free U hu h₀ hm hc _ _)
    (norm_masterEvolution_generator_lt U hu h₀ hm hc H₀ P hH hP 0 _ hr) x
  set y := masterResolvent U hu h₀ hm hc H₀ P hH hP 0 isCompletelyPositive_zero hr x
  have h0 : (tracePairing 1 (masterPerturbation H₀ P 0 y.1)).re +
      (tracePairing 1 (J y.1)).re = 0 := by
    rw [← Complex.add_re, ← map_add,
      show masterPerturbation H₀ P 0 y.1 + J y.1 = (masterPerturbation H₀ P 0 + J) y.1 from rfl,
      masterPerturbation_zero_add, tracePairing_masterPerturbation H₀ P J hJP, Complex.zero_re]
  change r * realTrace y = realTrace x + (tracePairing 1 (masterPerturbation H₀ P 0 y.1)).re at h
  rw [h, realTrace_restrict]
  linarith

/-- The resolvent data of the master equation at the rate `r`: the free resolvent of the
evolution without gain, and the jump operator `J R⁰`. -/
@[expose] def masterData {r : ℝ} (hr : ‖masterPerturbation H₀ P 0‖ < r) :
    ResolventPerturbation (SelfAdjointTraceClass H) :=
  resolventPerturbation r ((norm_nonneg _).trans_lt hr)
    (masterResolvent U hu h₀ hm hc H₀ P hH hP 0 isCompletelyPositive_zero hr)
    ((restrict J fun _ hT => hJ.isSelfAdjoint hT) ∘L
      masterResolvent U hu h₀ hm hc H₀ P hH hP 0 isCompletelyPositive_zero hr)
    (fun _ hx => masterResolvent_nonneg U hu h₀ hm hc H₀ P hH hP 0 _ hr hx)
    (fun _ hx => restrict_nonneg (fun _ hT => hJ.isSelfAdjoint hT) hJ
      (masterResolvent_nonneg U hu h₀ hm hc H₀ P hH hP 0 _ hr hx))
    (fun x _ => (rate_mul_realTrace_freeResolvent U hu h₀ hm hc H₀ P hH hP J hJ hJP hr x).le)

/-! ## E. Identification with the minimal resolvent -/

/-- The second resolvent identity `R = R⁰ + R J R⁰` for the master equation. -/
lemma masterResolvent_eq_add {r : ℝ} (hr₀ : ‖masterPerturbation H₀ P 0‖ < r)
    (hr : ‖masterPerturbation H₀ P J‖ < r) (x : SelfAdjointTraceClass H) :
    masterResolvent U hu h₀ hm hc H₀ P hH hP J hJ hr x =
      masterResolvent U hu h₀ hm hc H₀ P hH hP 0 isCompletelyPositive_zero hr₀ x +
        masterResolvent U hu h₀ hm hc H₀ P hH hP J hJ hr
          (restrict J (fun _ hT => hJ.isSelfAdjoint hT)
            (masterResolvent U hu h₀ hm hc H₀ P hH hP 0 isCompletelyPositive_zero hr₀ x)) :=
  (masterEvolution U hu h₀ hm hc H₀ P hH hP 0 isCompletelyPositive_zero).resolvent_eq_add
    (q := masterEvolution U hu h₀ hm hc H₀ P hH hP J hJ) rfl
    (restrict J fun _ hT => hJ.isSelfAdjoint hT)
    (fun y => Subtype.ext (by
      change masterPerturbation H₀ P J y.1 = (masterPerturbation H₀ P 0 + J) y.1
      rw [masterPerturbation_zero_add]))
    _ _ x

/-- For a bounded Lindblad generator whose gain has effect `P`, the Laplace transform of the
master-equation propagator is the minimal resolvent `∑ R⁰ (J R⁰)ⁿ`: the minimal quantum
dynamical semigroup is the solution of the master equation. -/
lemma masterResolvent_eq_minimalResolvent {r : ℝ} (hr₀ : ‖masterPerturbation H₀ P 0‖ < r)
    (hr : ‖masterPerturbation H₀ P J‖ < r) (x : SelfAdjointTraceClass H) :
    masterResolvent U hu h₀ hm hc H₀ P hH hP J hJ hr x =
      (masterData U hu h₀ hm hc H₀ P hH hP J hJ hJP hr₀).minimalResolvent x := by
  set d := masterData U hu h₀ hm hc H₀ P hH hP J hJ hJP hr₀
  set R := masterResolvent U hu h₀ hm hc H₀ P hH hP J hJ hr
  have hF : d.IsFormallyConservative := fun y =>
    rate_mul_realTrace_freeResolvent U hu h₀ hm hc H₀ P hH hP J hJ hJP hr₀ y
  have hC : d.IsConservative :=
    d.isConservative_of_jump_eq hF (restrict J fun _ hT => hJ.isSelfAdjoint hT) fun _ => rfl
  have hpos : ∀ y, 0 ≤ y → R y = d.minimalResolvent y := fun y hy => by
    have hle : d.minimalResolvent y ≤ R y :=
      d.minimalResolvent_le (fun z hz => masterResolvent_nonneg U hu h₀ hm hc H₀ P hH hP J hJ hr hz)
        (fun z _ => (masterResolvent_eq_add U hu h₀ hm hc H₀ P hH hP J hJ hr₀ hr z).ge) hy
    have htr : realTrace (R y - d.minimalResolvent y) = 0 := by
      have h1 := rate_mul_realTrace_masterResolvent U hu h₀ hm hc H₀ P hH hP J hJ hJP hr y
      have h2 : r * realTrace (d.minimalResolvent y) = realTrace y := hC y hy
      have hr0 : (0 : ℝ) < r := (norm_nonneg _).trans_lt hr
      rw [map_sub, sub_eq_zero]
      exact mul_left_cancel₀ hr0.ne' (h1.trans h2.symm)
    rw [← norm_eq_realTrace (sub_nonneg.2 hle), norm_eq_zero, sub_eq_zero] at htr
    exact htr
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_sub_eq x
  rw [map_sub, map_sub, hpos a ha, hpos b hb]

end SelfAdjointTraceClass

end PhyslibAlpha.ProbabilisticTheory.TraceClass
