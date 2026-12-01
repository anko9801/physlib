/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.QuantumRecoilChannel
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.TraceClass.Kernel
public import PhyslibAlpha.Mathematics.MeasureTheory.Dilation
public import PhyslibAlpha.Mathematics.MeasureTheory.MultiplierIntegral
public import PhyslibAlpha.Mathematics.Fourier.L2Translation
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Position kernels of atomic trace-class states

An atomic trace-class operator on the momentum line defines a square-integrable position kernel.

## i. Overview

Taking internal components, converting angular to cyclic wave numbers and reversing the
right frequency gives the Fourier representation of the kernel. The inverse Fourier transform
recovers its two position arguments. The change of representation is injective.

## ii. Key results

- `positionKernel_injective` shows that the position kernel determines the trace-class state.
- `positionKernel_free` intertwines kinetic propagation in the two representations.
- `positionKernel_recoilChannel_ae` gives the exact kernel of the continuous recoil average.
- `positionKernel_spin` intertwines pairs of internal matrices.

## iii. Table of contents

- A. The kernel representation
- B. Kinetic propagation
- C. Momentum kicks
- D. Internal matrix actions

## iv. References

None.
-/

public noncomputable section

namespace ColdAtoms.QuantumPolarizationCooling

open MeasureTheory PhyslibAlpha.ProbabilisticTheory PhyslibAlpha.ProbabilisticTheory.TraceClass
open ContinuousLinearMap FourierTransform
open scoped ComplexConjugate InnerProductSpace FourierTransform

/-! ## A. The kernel representation -/

/-- Extraction of an internal component of a wave function. -/
private def component (a : Level) : AtomicWave →L[ℂ] MomentumWave ℂ :=
  (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Level => ℂ) a).compLpL 2 volume

private lemma component_ae (a : Level) (f : AtomicWave) :
    ⇑(component a f) =ᵐ[volume] fun k => f k a :=
  (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Level => ℂ) a).coeFn_compLpL f

/-- Observation of one component at a signed change of wave-number scale. -/
private def frequencyComponent {c : ℝ} (hc : c ≠ 0) (a : Level) :
    AtomicWave →L[ℂ] MomentumWave ℂ := (L2.dilation hc).toContinuousLinearMap ∘L component a

private lemma frequencyComponent_ae {c : ℝ} (hc : c ≠ 0) (a : Level) (f : AtomicWave) :
    ⇑(frequencyComponent hc a f) =ᵐ[volume] fun k => (Real.sqrt |c| : ℂ) * f (c * k) a := by
  filter_upwards [L2.dilation_apply_ae hc (component a f),
    (component_ae a f).comp_tendsto (Measure.quasiMeasurePreserving_smul
      (volume : Measure ℝ) hc).tendsto_ae] with x hx hy
  exact hx.trans (congrArg ((Real.sqrt |c| : ℂ) * ·) hy)

private lemma frequencyComponent_injective {c : ℝ} (hc : c ≠ 0) :
    Function.Injective (fun (x : AtomicWave) i => frequencyComponent hc i x) := by
  intro f g h
  have hi (i : Level) : component i f = component i g :=
    (L2.dilation hc).injective (congrFun h i)
  apply Lp.ext
  have he (i : Level) : ∀ᵐ x ∂volume, f x i = g x i :=
    ((component_ae i f).symm.trans ((hi i) ▸ (component_ae i g)))
  filter_upwards [ae_all_iff.2 he] with x hx
  ext i
  exact hx i

private lemma angular_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero

/-- The coordinate identification from a Euclidean plane to its two real axes. -/
private lemma axes_preserving : MeasurePreserving (fun ξ : Coordinates => (ξ 0, ξ 1))
    volume ((volume : Measure ℝ).prod volume) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

/-- Product-measure kernels viewed in Euclidean coordinates. -/
private def axes : Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) →ₗᵢ[ℂ] Entry :=
  Lp.compMeasurePreservingₗᵢ ℂ _ axes_preserving

/-- The two-frequency kernel of an atomic state, with both Fourier axes in cycles per length. -/
def frequencyKernel (T : TraceClass AtomicWave) (a b : Level) : Entry :=
  axes (kernelEntry (frequencyComponent angular_ne a)
    (frequencyComponent (neg_ne_zero.mpr angular_ne) b) T)

/-- The position kernel of a trace-class state, as a bounded linear map on the trace class. -/
def positionKernel : TraceClass AtomicWave →L[ℂ] State :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b =>
    (Lp.fourierTransformₗᵢ Coordinates ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      axes.toContinuousLinearMap ∘L
        kernelEntry (frequencyComponent angular_ne a)
          (frequencyComponent (neg_ne_zero.mpr angular_ne) b)

lemma fourier_positionKernel (T : TraceClass AtomicWave) (a b : Level) :
    Lp.fourierTransformₗᵢ Coordinates ℂ (positionKernel T a b) = frequencyKernel T a b := by
  exact (Lp.fourierTransformₗᵢ Coordinates ℂ).apply_symm_apply _

lemma positionKernel_injective : Function.Injective positionKernel := by
  intro T S h
  apply kernelEntry_family_injective _ _ (frequencyComponent_injective angular_ne)
    (frequencyComponent_injective (neg_ne_zero.mpr angular_ne))
  funext a b
  apply axes.injective
  change frequencyKernel T a b = frequencyKernel S a b
  rw [← fourier_positionKernel, ← fourier_positionKernel, h]

/-! ## B. Kinetic propagation -/

private lemma frequencyComponent_phase (p : Parameters) {c : ℝ} (hc : c ≠ 0) (a : Level)
    (t : ℝ) (x : AtomicWave) :
    frequencyComponent hc a (L2.phaseMul volume (measurable_dispersion p) t x) =
      L2.phaseMul volume ((measurable_dispersion p).comp (measurable_const.mul measurable_id)) t
        (frequencyComponent hc a x) (ω := fun u => kineticDispersion p (c * u)) := by
  apply Lp.ext
  filter_upwards [frequencyComponent_ae hc a (L2.phaseMul volume (measurable_dispersion p) t x),
    (L2.phaseMul_apply_ae (measurable_dispersion p) t x).comp_tendsto
      (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc).tendsto_ae,
    L2.phaseMul_apply_ae ((measurable_dispersion p).comp
      ((measurable_const (a := c)).mul measurable_id)) t (frequencyComponent hc a x),
    frequencyComponent_ae hc a x] with u hl hx hr hu
  change L2.phaseMul volume (measurable_dispersion p) t x (c * u) = _ at hx
  rw [hl, hx, hr, hu]
  exact mul_left_comm _ _ _

private lemma frequencyKernel_free_ae (p : Parameters) (T : TraceClass AtomicWave) (t : ℝ)
    (a b : Level) :
    ⇑(frequencyKernel (kraus (L2.phaseMul volume (measurable_dispersion p) t) T) a b) =ᵐ[volume]
      fun ξ => Complex.exp (-Complex.I * (t * kernelDispersion p.kinetic ξ)) *
        frequencyKernel T a b ξ := by
  let c := 2 * Real.pi
  let ω := fun k : ℝ => kineticDispersion p (c * k)
  let η := fun k : ℝ => kineticDispersion p (-c * k)
  have hω : Measurable ω := (measurable_dispersion p).comp (measurable_const.mul measurable_id)
  have hη : Measurable η := (measurable_dispersion p).comp (measurable_const.mul measurable_id)
  let L := frequencyComponent angular_ne a
  let R := frequencyComponent (neg_ne_zero.mpr angular_ne) b
  let T' := kraus (L2.phaseMul volume (measurable_dispersion p) t) T
  have h := kernelEntry_kraus_phaseMul L R hω hη t _ (frequencyComponent_phase p _ a t)
    (frequencyComponent_phase p _ b t) T
  have he := L2.phaseMul_apply_ae ((hω.comp measurable_fst).sub (hη.comp measurable_snd)) t
    (kernelEntry L R T)
  have ht : kernelEntry L R T' = _ := h
  rw [← ht] at he
  filter_upwards [Lp.coeFn_compMeasurePreserving (kernelEntry L R T') axes_preserving,
    he.comp_tendsto axes_preserving.quasiMeasurePreserving.tendsto_ae,
    Lp.coeFn_compMeasurePreserving (kernelEntry L R T) axes_preserving] with ξ h₁ h₂ h₃
  change frequencyKernel T' a b ξ = _
  have hs : ω (ξ 0) - η (ξ 1) = kernelDispersion p.kinetic ξ := by
    simpa only [ω, η, c, neg_mul] using kineticDispersion_sub p ξ
  change kernelEntry L R T' (ξ 0, ξ 1) =
    Complex.exp (-Complex.I * (t * ((ω (ξ 0) - η (ξ 1) : ℝ) : ℂ))) *
      kernelEntry L R T (ξ 0, ξ 1) at h₂
  change frequencyKernel T a b ξ = kernelEntry L R T (ξ 0, ξ 1) at h₃
  rw [hs, ← h₃] at h₂
  exact h₁.trans h₂

/-- The exact kinetic group commutes with conversion from trace-class momentum states to
position kernels at every real time. -/
lemma positionKernel_free (p : Parameters) (T : TraceClass AtomicWave) (t : ℝ) :
    positionKernel (kraus (L2.phaseMul volume (measurable_dispersion p) t) T) =
      free p.kinetic t (positionKernel T) := by
  funext a b
  apply (Lp.fourierTransformₗᵢ Coordinates ℂ).injective
  rw [fourier_positionKernel, free_apply_entry]
  apply Lp.ext
  exact (frequencyKernel_free_ae p T t a b).trans
    (by simpa only [fourier_positionKernel] using
      (fourier_freeEntry_apply_ae p.kinetic t (positionKernel T a b)).symm)

/-! ## C. Momentum kicks -/

/-- Two independent jumps in angular momentum, in the signed Fourier coordinates of the kernel. -/
def jumpVector (l r : ℝ) : Coordinates :=
  WithLp.toLp 2 ![l / (2 * Real.pi), r / -(2 * Real.pi)]

lemma frequencyKernel_rankOne_ae (x y : AtomicWave) (a b : Level) :
    ⇑(frequencyKernel (rankOneTraceClass x y) a b) =ᵐ[volume] fun ξ =>
      (Real.sqrt |2 * Real.pi| : ℂ) * x ((2 * Real.pi) * ξ 0) a *
        conj ((Real.sqrt |-(2 * Real.pi)| : ℂ) * y (-(2 * Real.pi) * ξ 1) b) := by
  let L := frequencyComponent angular_ne a
  let R := frequencyComponent (neg_ne_zero.mpr angular_ne) b
  have hl := (frequencyComponent_ae angular_ne a x).comp_tendsto
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure ℝ))).tendsto_ae
  have hr := (frequencyComponent_ae (neg_ne_zero.mpr angular_ne) b y).comp_tendsto
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).tendsto_ae
  unfold frequencyKernel
  rw [kernelEntry_rankOne]
  filter_upwards [Lp.coeFn_compMeasurePreserving (L2.productKernel _ _ (L x) (R y)) axes_preserving,
    (L2.productKernel_apply_ae (L x) (R y)).comp_tendsto
      axes_preserving.quasiMeasurePreserving.tendsto_ae,
    hl.comp_tendsto axes_preserving.quasiMeasurePreserving.tendsto_ae,
    hr.comp_tendsto axes_preserving.quasiMeasurePreserving.tendsto_ae] with ξ h₁ h₂ h₃ h₄
  exact h₁.trans (h₂.trans (congrArg₂ (· * ·) h₃ (congrArg conj h₄)))

private lemma axis_ae {c : ℝ} (hc : c ≠ 0) (i : Fin 2) :
    QuasiMeasurePreserving (fun ξ : Coordinates => c * ξ i) volume volume := by
  have h : QuasiMeasurePreserving (fun ξ : Coordinates => ξ i) volume volume := by
    fin_cases i
    · exact Measure.quasiMeasurePreserving_fst.comp axes_preserving.quasiMeasurePreserving
    · exact Measure.quasiMeasurePreserving_snd.comp axes_preserving.quasiMeasurePreserving
  exact (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc).comp h

private lemma frequencyKernel_jump (l r : ℝ) (x y : AtomicWave) (a b : Level) :
    frequencyKernel (rankOneTraceClass (momentumKick l x) (momentumKick r y)) a b =
      L2.translate (jumpVector l r) (frequencyKernel (rankOneTraceClass x y) a b) := by
  apply Lp.ext
  filter_upwards [frequencyKernel_rankOne_ae (momentumKick l x) (momentumKick r y) a b,
    L2.translate_apply_ae (jumpVector l r) (frequencyKernel (rankOneTraceClass x y) a b),
    (frequencyKernel_rankOne_ae x y a b).comp_tendsto
      (measurePreserving_add_right volume (jumpVector l r)).quasiMeasurePreserving.tendsto_ae,
    (momentumKick_apply_ae l x).comp_tendsto (axis_ae angular_ne 0).tendsto_ae,
    (momentumKick_apply_ae r y).comp_tendsto (axis_ae (neg_ne_zero.mpr angular_ne) 1).tendsto_ae]
    with ξ h₁ h₂ h₃ hl hr
  dsimp only [Function.comp_apply] at h₂ h₃ hl hr
  rw [h₁, h₂, h₃, hl, hr]
  have hleft : (2 * Real.pi) * ((ξ + jumpVector l r) 0) = l + (2 * Real.pi) * ξ 0 := by
    change (2 * Real.pi) * (ξ 0 + l / (2 * Real.pi)) = _
    field_simp [Real.pi_ne_zero]
    ring
  have hright : -(2 * Real.pi) * ((ξ + jumpVector l r) 1) = r + -(2 * Real.pi) * ξ 1 := by
    change -(2 * Real.pi) * (ξ 1 + r / -(2 * Real.pi)) = _
    field_simp [Real.pi_ne_zero]
    ring
  rw [hleft, hright]

/-- Independent momentum kicks on the two sides of an arbitrary trace-class input become
a position-space phase. This covers absorption on either side and a common emission recoil. -/
lemma positionKernel_kicks (l r : ℝ) (T : TraceClass AtomicWave) (a b : Level) :
    positionKernel (sandwich (momentumKick l).toContinuousLinearMap
      (star (momentumKick r).toContinuousLinearMap) T) a b =
      L2.phaseMul volume (L2.measurable_translationPhase (jumpVector l r)) 1
        (positionKernel T a b) := by
  let P := ContinuousLinearMap.proj b ∘L ContinuousLinearMap.proj a ∘L positionKernel
  let K := sandwich (momentumKick l).toContinuousLinearMap
    (star (momentumKick r).toContinuousLinearMap) (H := AtomicWave)
  let M := L2.phaseMul volume (L2.measurable_translationPhase (jumpVector l r)) 1 (E := ℂ)
  have he : P ∘L K = M ∘L P := by
    apply ext_rankOne
    intro x y
    simp only [K, P, comp_apply, proj_apply, sandwich_rankOne]
    change 𝓕⁻ (frequencyKernel (rankOneTraceClass (momentumKick l x) (momentumKick r y)) a b) = _
    rw [frequencyKernel_jump, L2.fourierInv_translate]
    rfl
  exact DFunLike.congr_fun he T

/-- The phase of a pair of angular momentum kicks in the position variables. -/
lemma translationPhase_jumpVector (l r : ℝ) (ξ : Coordinates) :
    L2.translationPhase (jumpVector l r) ξ = l * ξ 0 - r * ξ 1 := by
  rw [L2.translationPhase_apply]
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change 2 * Real.pi * (ξ 0 * (l / (2 * Real.pi)) + ξ 1 * (r / -(2 * Real.pi))) = _
  field_simp [Real.pi_ne_zero]
  ring

lemma positionKernel_kicks_ae (l r : ℝ) (T : TraceClass AtomicWave) (a b : Level) :
    ⇑(positionKernel (sandwich (momentumKick l).toContinuousLinearMap
      (star (momentumKick r).toContinuousLinearMap) T) a b) =ᵐ[volume] fun ξ =>
      Complex.exp (↑(r * ξ 1 - l * ξ 0) * Complex.I) * positionKernel T a b ξ := by
  rw [positionKernel_kicks]
  apply (L2.phaseMul_apply_ae _ _ _).trans (ae_of_all _ fun ξ => ?_)
  simp only [translationPhase_jumpVector, Complex.ofReal_one, one_mul, smul_eq_mul]
  congr 2
  push_cast
  ring

/-- Averaging the continuum of recoil momenta acts on every trace-class kernel by the dipole
characteristic function at the separation of its two position arguments. -/
lemma positionKernel_recoilChannel_ae (q : Polarization) (k : ℝ) (T : TraceClass AtomicWave)
    (a b : Level) : ⇑(positionKernel (recoilChannel q k T) a b) =ᵐ[volume] fun ξ =>
      (recoilProfile q (k * (ξ 1 - ξ 0)) : ℂ) * positionKernel T a b ξ := by
  let P := ContinuousLinearMap.proj b ∘L ContinuousLinearMap.proj a ∘L positionKernel
  let U := fun z : ℝ => P (kraus (momentumKick (k * z)).toContinuousLinearMap T)
  let m := fun (z : ℝ) (ξ : Coordinates) => Complex.exp (↑(k * (ξ 1 - ξ 0) * z) * Complex.I)
  have hm : Measurable (Function.uncurry m) := by unfold m Function.uncurry; fun_prop
  have hU (z : ℝ) : ⇑(U z) =ᵐ[volume] fun ξ => m z ξ * positionKernel T a b ξ := by
    have h := positionKernel_kicks_ae (k * z) (k * z) T a b
    dsimp only [U, P, comp_apply, proj_apply]
    rw [kraus_eq_sandwich]
    apply h.trans (ae_of_all _ fun ξ => ?_)
    dsimp only [m]
    rw [show k * z * ξ 1 - k * z * ξ 0 = k * (ξ 1 - ξ 0) * z by ring]
  have h := L2.integral_multiplier_ae m hm (C := 1) (fun z ξ => by simp [m, Complex.norm_exp])
    (positionKernel T a b) U (P.integrable_comp (integrable_recoil_kraus q k T)) hU
  change ⇑(P (recoilChannel q k T)) =ᵐ[volume] _
  rw [recoilChannel_apply, ← P.integral_comp_comm (integrable_recoil_kraus q k T)]
  simpa only [U, m, integral_exp_recoilMeasure] using h

/-! ## D. Internal matrix actions -/

private lemma component_spin (M : Matrix Level Level ℂ) (a : Level) (x : AtomicWave) :
    component a (spinAction M x) = ∑ c, M a c • component c x := by
  apply Lp.ext
  have hs : ⇑(∑ c, M a c • component c x) =ᵐ[volume]
      ∑ c : Level, (fun k => M a c * x k c) := by
    refine (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun c _ => ?_)
    filter_upwards [Lp.coeFn_smul (M a c) (component c x), component_ae c x] with k hk hc
    exact hk.trans (congrArg (M a c * ·) hc)
  filter_upwards [component_ae a (spinAction M x), spinAction_apply_ae M x, hs] with k ha hm h
  rw [ha, hm, h, Finset.sum_apply]
  exact congrFun (Matrix.ofLp_toEuclideanCLM M (x k)) a

private lemma frequencyComponent_spin {c : ℝ} (hc : c ≠ 0) (M : Matrix Level Level ℂ)
    (a : Level) (x : AtomicWave) :
    frequencyComponent hc a (spinAction M x) = ∑ i, M a i • frequencyComponent hc i x := by
  simp only [frequencyComponent, comp_apply, component_spin, map_sum, map_smul]

/-- Independent internal matrices on the two sides of an arbitrary input act by ordinary
left multiplication and right adjoint multiplication on its position kernel. -/
lemma positionKernel_spin (M N : Matrix Level Level ℂ) (T : TraceClass AtomicWave) (a b : Level) :
    positionKernel (sandwich (spinAction M) (star (spinAction N)) T) a b =
      ∑ i, ∑ j, (M a i * conj (N b j)) • positionKernel T i j := by
  let L := frequencyComponent angular_ne
  let R := frequencyComponent (neg_ne_zero.mpr angular_ne)
  have h := kernelEntry_sandwich_sum (L a) (R b) L R (spinAction M) (spinAction N)
    (M a) (N b) (frequencyComponent_spin _ M a) (frequencyComponent_spin _ N b) T
  let U := (Lp.fourierTransformₗᵢ Coordinates ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    ∘L axes.toContinuousLinearMap
  have hu (S : TraceClass AtomicWave) (i j : Level) :
      U (kernelEntry (L i) (R j) S) = positionKernel S i j := by rfl
  simpa only [map_sum, map_smul, hu] using congrArg U h

private lemma positionKernel_lower_ae (q : Polarization) (T : TraceClass AtomicWave) (a b : Level) :
    ⇑(positionKernel (kraus (lowerWave q) T) a b) =ᵐ[volume] fun ξ =>
      ∑ i, ∑ j, ((lowering q a i : ℂ) * (lowering q b j : ℂ)) * positionKernel T i j ξ := by
  rw [kraus_eq_sandwich, lowerWave_eq, positionKernel_spin]
  simp only [outcomeMatrix_lower, Complex.conj_ofReal]
  apply (Lp.coeFn_finsetSum _ _).trans
  refine (eventuallyEq_sum fun i _ => (Lp.coeFn_finsetSum _ _).trans
    (eventuallyEq_sum fun j _ => Lp.coeFn_smul _ _)).trans ?_
  exact ae_of_all _ fun ξ => by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The full spontaneous gain, including every dipole transition and its continuum of recoil
momenta, agrees with the emission coefficient of the position master equation. -/
lemma positionKernel_photonGain_ae (p : Parameters) (T : TraceClass AtomicWave) (a b : Level) :
    ⇑(positionKernel (photonGain p T) a b) =ᵐ[volume] fun ξ =>
      ∑ c, ∑ d, emissionCoefficient p (ξ 0) (ξ 1) a b c d * positionKernel T c d ξ := by
  let K := fun q => kraus (lowerWave q) T
  let V := fun q => positionKernel (recoilChannel q p.waveNumber (K q)) a b
  let s := ((p.decay : ℝ) : ℂ)
  have he : positionKernel (photonGain p T) a b = s • ∑ q, V q := by
    rw [photonGain_apply, map_smul, map_sum]
    simp only [s, V, K, Pi.smul_apply, Finset.sum_apply]
  rw [he]
  have hq (q : Polarization) := positionKernel_recoilChannel_ae q p.waveNumber (K q) a b
  have hl (q : Polarization) := positionKernel_lower_ae q T a b
  filter_upwards [Lp.coeFn_smul s (∑ q, V q), Lp.coeFn_finsetSum Finset.univ V,
    ae_all_iff.2 hq, ae_all_iff.2 hl] with ξ hs hv hr hd
  rw [hs, Pi.smul_apply, hv, Finset.sum_apply, smul_eq_mul]
  simp only [V, hr, K, hd]
  let A : Matrix (Fin 2 × Level) (Fin 2 × Level) ℂ := fun i j => positionKernel T i.2 j.2 ξ
  simpa only [emissionGain, A, Complex.real_smul, smul_eq_mul, s] using
    emissionGain_apply p (fun i => ξ i) A (0, a) (1, b)

/-- Diagonal internal amplitudes multiply rows and conjugate-multiply columns. -/
lemma positionKernel_diagonal (u v : Level → ℂ) (T : TraceClass AtomicWave) (a b : Level) :
    positionKernel (sandwich (spinAction (Matrix.diagonal u))
      (star (spinAction (Matrix.diagonal v))) T) a b =
      (u a * conj (v b)) • positionKernel T a b := by
  classical
  rw [positionKernel_spin, Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp only [Matrix.diagonal_apply_eq]
  · intro j _ hj
    simp [Matrix.diagonal_apply_ne _ hj.symm]
  · simp
  · intro i _ hi
    simp [Matrix.diagonal_apply_ne _ hi.symm]
  · simp

/-- Left multiplication by the excited-state projection selects the excited rows. -/
lemma positionKernel_excited_left (T : TraceClass AtomicWave) (a b : Level) :
    positionKernel (sandwich excitedWave 1 T) a b = (excited a : ℂ) • positionKernel T a b := by
  have h := positionKernel_diagonal (fun i => (excited i : ℂ)) (1 : Level → ℂ) T a b
  simpa only [← excitedWave_eq, Matrix.diagonal_one', map_one, star_one, Pi.one_apply, mul_one]
    using h

/-- Right multiplication by the excited-state projection selects the excited columns. -/
lemma positionKernel_excited_right (T : TraceClass AtomicWave) (a b : Level) :
    positionKernel (sandwich 1 excitedWave T) a b = (excited b : ℂ) • positionKernel T a b := by
  have h := positionKernel_diagonal (1 : Level → ℂ) (fun i => (excited i : ℂ)) T a b
  simpa only [← excitedWave_eq, Matrix.diagonal_one', map_one, excitedWave_selfAdjoint.star_eq,
    Complex.conj_ofReal, Pi.one_apply, one_mul] using h

end ColdAtoms.QuantumPolarizationCooling
