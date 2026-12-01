/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import PhyslibAlpha.Mathematics.Analysis.IsometricEvolution
public import PhyslibAlpha.Mathematics.MeasureTheory.PositiveKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PhyslibAlpha.Mathematics.TauCeti.LinearAlgebra.Matrix.PosSemidef
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum polarization-gradient cooling with photon recoil

The free-space density-kernel equation retains the kinetic evolution and axial photon recoil.

## i. Overview

Two counterpropagating circularly polarized beams couple a ground doublet to an excited
quartet. The center-of-mass coordinate and its conjugate momentum both range over the real
line. The spontaneous-emission term averages over the projection of a three-dimensional
dipole radiation pattern onto the beam axis. Units are chosen with reduced Planck constant
equal to one. Density kernels are treated in the Hilbert–Schmidt class.

## ii. Key results

- `emissionGain_posSemidef` proves positivity of the continuum gain on kernels.
- `sum_emissionStep_diag` proves local population balance for a normalized emission update.
- `propagator_add` gives the semigroup law on square-integrable kernels.
- `exists_unique_mildSolution` proves global forward existence and uniqueness in the
  Hilbert–Schmidt class for the continuous-recoil master equation.

## iii. Table of contents

- A. Multiplication on square-integrable kernels
- B. Optical coupling and spontaneous emission
- C. Kinetic evolution
- D. The quantum master equation

## iv. References

- J. Dalibard and C. Cohen-Tannoudji, *Laser cooling below the Doppler limit by polarization
  gradients: simple theoretical models*. https://doi.org/10.1364/JOSAB.6.002023
- K. Mølmer, Y. Castin and J. Dalibard, *Monte Carlo wave-function method in quantum optics*,
  Eqs. (67)–(69). https://doi.org/10.1364/JOSAB.10.000524
-/

public noncomputable section

namespace ColdAtoms.QuantumPolarizationCooling

open MeasureTheory Filter Set Metric Complex
open scoped Topology NNReal

/-! ## A. Multiplication on square-integrable kernels -/

/-- The left and right axial positions of a density kernel. -/
abbrev Coordinates := EuclideanSpace ℝ (Fin 2)

/-- One internal matrix entry of a Hilbert–Schmidt density kernel. -/
abbrev Entry := Coordinates →₂[(volume : Measure Coordinates)] ℂ

/-- A measurable coefficient with a uniform bound on its modulus. -/
private structure Coefficient where
  /-- The coefficient as a function of the two positions. -/
  fn : Coordinates → ℂ
  /-- Measurability of the coefficient. -/
  measurable : Measurable fn
  /-- Uniform norm bound. -/
  bound : ℝ≥0
  /-- The bound holds over all positions. -/
  norm_le : ∀ x, ‖fn x‖ ≤ bound

private lemma Coefficient.memLp_mul (m : Coefficient) (a : Entry) :
    MemLp (fun x => m.fn x * a x) 2 volume :=
  (Lp.memLp a).of_le_mul (c := (m.bound : ℝ))
    (m.measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable a))
    (ae_of_all _ fun x => by rw [norm_mul]; gcongr; exact m.norm_le x)

/-- Multiplication by a bounded coefficient as a continuous linear map. -/
private def Coefficient.operator (m : Coefficient) : Entry →L[ℂ] Entry :=
  LinearMap.mkContinuous
    { toFun := fun a => (m.memLp_mul a).toLp _
      map_add' := fun a b => by
        apply Lp.ext
        filter_upwards [(m.memLp_mul (a + b)).coeFn_toLp, (m.memLp_mul a).coeFn_toLp,
          (m.memLp_mul b).coeFn_toLp, Lp.coeFn_add a b,
          Lp.coeFn_add ((m.memLp_mul a).toLp _) ((m.memLp_mul b).toLp _)] with x h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₄, h₅]
        change m.fn x * (a x + b x) = _ + _
        rw [h₂, h₃, mul_add]
      map_smul' := fun c a => by
        apply Lp.ext
        filter_upwards [(m.memLp_mul (c • a)).coeFn_toLp, (m.memLp_mul a).coeFn_toLp,
          Lp.coeFn_smul c a, Lp.coeFn_smul c ((m.memLp_mul a).toLp _)] with x h₁ h₂ h₃ h₄
        simp only [RingHom.id_apply]
        rw [h₁, h₃, h₄]
        change m.fn x * (c * a x) = c * _
        rw [h₂, mul_left_comm] }
    m.bound fun a => by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(m.memLp_mul a).coeFn_toLp] with x hx
      change ‖((m.memLp_mul a).toLp _) x‖ ≤ (m.bound : ℝ) * ‖a x‖
      rw [hx, norm_mul]
      gcongr
      exact m.norm_le x

private lemma Coefficient.coe_operator (m : Coefficient) (a : Entry) :
    ⇑(m.operator a) =ᵐ[volume] fun x => m.fn x * a x :=
  (m.memLp_mul a).coeFn_toLp

/-! ## B. Optical coupling and spontaneous emission -/

/-- Ground and excited magnetic sublevels for the transition from spin one half
to spin three halves, ordered by increasing magnetic quantum number. -/
abbrev Level := Fin 2 ⊕ Fin 4

/-- Spherical polarizations ordered as `σ⁻, π, σ⁺`. -/
abbrev Polarization := Fin 3

/-- All internal matrix entries of an axial quantum state kernel. -/
abbrev State := Level → Level → Entry

/-- The real Clebsch–Gordan amplitude for raising a ground sublevel by one photon. -/
def dipole (q : Polarization) (g : Fin 2) (e : Fin 4) : ℝ :=
  if e.val = g.val + q.val then
    Real.sqrt (if q = 1 then (2 : ℝ) / 3
      else if (g.val = 0 ∧ q.val = 0) ∨ (g.val = 1 ∧ q.val = 2) then 1 else 1 / 3)
  else 0

private lemma norm_dipole_le (q : Polarization) (g : Fin 2) (e : Fin 4) :
    ‖dipole q g e‖ ≤ 1 := by
  unfold dipole
  split
  · rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_one.mpr
    by_cases hq : q = 1
    · norm_num [hq]
    · rw [ite_eq_right hq]
      split <;> norm_num
  · simp

/-- Excited-state projection entry on the diagonal. -/
def excited : Level → ℝ
  | .inl _ => 0
  | .inr _ => 1

/-- The probability density of the axial projection of an emitted photon.
The two circular patterns agree and the linear pattern differs. -/
def recoilDensity (q : Polarization) (z : ℝ) : ℝ :=
  if q = 1 then 3 / 4 * (1 - z ^ 2) else 3 / 8 * (1 + z ^ 2)

private lemma continuous_recoilDensity (q : Polarization) : Continuous (recoilDensity q) := by
  unfold recoilDensity
  split <;> fun_prop

private lemma recoilDensity_nonneg (q : Polarization) {z : ℝ}
    (hz : z ∈ Icc (-1 : ℝ) 1) : 0 ≤ recoilDensity q z := by
  have h₁ : 0 ≤ 1 + z := by linarith [hz.1]
  have h₂ : 0 ≤ 1 - z := by linarith [hz.2]
  have h : z ^ 2 ≤ 1 := by nlinarith [mul_nonneg h₁ h₂]
  unfold recoilDensity
  split
  · exact mul_nonneg (by norm_num) (sub_nonneg.mpr h)
  · positivity

/-- Each projected dipole radiation pattern has total probability one. -/
lemma recoilDensity_mass (q : Polarization) : ∫ z in (-1 : ℝ)..1, recoilDensity q z = 1 := by
  have hp : IntervalIntegrable (fun z : ℝ => z ^ 2) volume (-1) 1 :=
    (by fun_prop : Continuous (fun z : ℝ => z ^ 2)).intervalIntegrable _ _
  by_cases h : q = 1
  · simp only [recoilDensity, ite_eq_left h, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub intervalIntegrable_const hp,
      intervalIntegral.integral_const, integral_pow]
    norm_num
  · simp only [recoilDensity, ite_eq_right h, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_add intervalIntegrable_const hp,
      intervalIntegral.integral_const, integral_pow]
    norm_num

/-- Characteristic function of the emitted photon momentum along the beam axis.
The symmetric angular pattern leaves only the cosine part of the phase. -/
def recoilProfile (q : Polarization) (u : ℝ) : ℝ :=
  ∫ z in (-1 : ℝ)..1, recoilDensity q z * Real.cos (u * z)

/-- At equal left and right positions the recoil phase has average one. -/
@[simp] lemma recoilProfile_zero (q : Polarization) : recoilProfile q 0 = 1 := by
  simpa [recoilProfile] using recoilDensity_mass q

open scoped ComplexOrder in
/-- The recoil characteristic function is a positive semidefinite kernel for every family
of real position labels, including families with coincident positions. -/
lemma recoilProfile_posSemidef {I : Type*} (q : Polarization) (x : I → ℝ) :
    Matrix.PosSemidef (fun i j => (recoilProfile q (x i - x j) : ℂ)) := by
  let K : ℝ → Matrix I I ℂ := fun z i j =>
    ((recoilDensity q z * Real.cos ((x i - x j) * z) : ℝ) : ℂ)
  let μ := (volume : Measure ℝ).restrict (Ioc (-1 : ℝ) 1)
  have hi (i j : I) : Integrable (fun z => K z i j) μ := by
    apply ContinuousOn.integrableOn_Icc _ |>.mono_set Ioc_subset_Icc_self
    exact (Complex.continuous_ofReal.comp ((continuous_recoilDensity q).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).continuousOn
  have hp : ∀ᵐ z ∂μ, (K z).PosSemidef := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (-1 : ℝ) 1) measurableSet_Ioc]
      with z hz
    let c := fun i => (Real.cos (x i * z) : ℂ)
    let s := fun i => (Real.sin (x i * z) : ℂ)
    have h := ((TauCeti.posSemidef_rankOne c).add
      (TauCeti.posSemidef_rankOne s)).smul (recoilDensity_nonneg q ⟨hz.1.le, hz.2⟩)
    convert h using 1
    ext i j
    change ((recoilDensity q z * Real.cos ((x i - x j) * z) : ℝ) : ℂ) =
      (recoilDensity q z) • (star (c i) * c j + star (s i) * s j)
    simp only [sub_mul, Real.cos_sub, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.real_smul, c, s, Complex.star_def, Complex.conj_ofReal]
  have heq (i j : I) : (recoilProfile q (x i - x j) : ℂ) = ∫ z, K z i j ∂μ := by
    simp only [K, μ, recoilProfile, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_complex_ofReal]
  simpa only [heq] using Matrix.PosSemidef.integral_kernel hi hp

open scoped ComplexOrder in
/-- Recoil preserves positive kernels after adjoining arbitrary spectator indices. -/
lemma recoilProfile_schur_posSemidef {I : Type*} (q : Polarization) (x : I → ℝ)
    {K : Matrix I I ℂ} (hK : K.PosSemidef) :
    Matrix.PosSemidef (fun i j => (recoilProfile q (x i - x j) : ℂ) * K i j) :=
  (recoilProfile_posSemidef q x).hadamard hK

private lemma abs_recoilProfile_le (q : Polarization) (u : ℝ) : |recoilProfile q u| ≤ 1 := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hc : Continuous (fun z : ℝ => recoilDensity q z * Real.cos (u * z)) :=
    (continuous_recoilDensity q).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [← Real.norm_eq_abs, recoilProfile]
  refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
  refine le_trans ?_ (recoilDensity_mass q).le
  apply intervalIntegral.integral_mono_on hle (hc.norm.intervalIntegrable _ _)
    ((continuous_recoilDensity q).intervalIntegrable _ _)
  intro z hz
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (recoilDensity_nonneg q hz), Real.norm_eq_abs]
  exact mul_le_of_le_one_right (recoilDensity_nonneg q hz) (Real.abs_cos_le_one _)

private lemma continuous_recoilProfile (q : Polarization) : Continuous (recoilProfile q) := by
  apply continuous_iff_continuousAt.2
  intro u
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  simp only [ContinuousAt]
  change Tendsto (fun v => ∫ z in (-1 : ℝ)..1, recoilDensity q z * Real.cos (v * z)) _ _
  simp only [recoilProfile, intervalIntegral.integral_of_le hle]
  refine tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioc (-1 : ℝ) 1)) (bound := fun z => ‖recoilDensity q z‖)
    (F := fun v z => recoilDensity q z * Real.cos (v * z)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun v => Continuous.aestronglyMeasurable ?_
    exact (continuous_recoilDensity q).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  · exact Eventually.of_forall fun v => ae_of_all _ fun z => by
      rw [norm_mul]
      have h : ‖Real.cos (v * z)‖ ≤ 1 := by
        simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (v * z)
      exact mul_le_of_le_one_right (norm_nonneg _) h
  · exact ((continuous_recoilDensity q).norm.intervalIntegrable _ _).1
  · exact ae_of_all _ fun z =>
      ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).const_mul
        (recoilDensity q z)).tendsto u


/-- The kinetic coefficient, laser wave number, Rabi coefficient, detuning,
and total spontaneous emission rate of the axial molasses. -/
structure Parameters where
  /-- Coefficient of squared Fourier momentum including the Fourier convention. -/
  kinetic : ℝ
  /-- Photon wave number and recoil in units with reduced Planck constant one. -/
  waveNumber : ℝ
  /-- Common rotating-wave coupling amplitude of the two beams. -/
  rabi : ℝ
  /-- Laser detuning from the electronic transition. -/
  detuning : ℝ
  /-- Spontaneous emission rate. -/
  decay : ℝ≥0

/-- Unit-modulus complex phase evaluated at a real angle. -/
private def phase (θ : ℝ) : ℂ := Complex.exp (Complex.I * θ)

private lemma norm_phase (θ : ℝ) : ‖phase θ‖ = 1 := by
  simp [phase, Complex.norm_exp]

/-- The rotating-frame internal Hamiltonian matrix at axial position `z`. -/
def optical (p : Parameters) (z : ℝ) : Level → Level → ℂ
  | .inr e, .inl g => (p.rabi : ℂ) *
      ((dipole 2 g e : ℂ) * phase (p.waveNumber * z) +
        (dipole 0 g e : ℂ) * phase (-(p.waveNumber * z)))
  | .inl g, .inr e => star ((p.rabi : ℂ) *
      ((dipole 2 g e : ℂ) * phase (p.waveNumber * z) +
        (dipole 0 g e : ℂ) * phase (-(p.waveNumber * z))))
  | .inr e, .inr f => if e = f then -(p.detuning : ℂ) else 0
  | .inl _, .inl _ => 0

private lemma continuous_optical (p : Parameters) (a b : Level) :
    Continuous (fun z => optical p z a b) := by
  cases a <;> cases b <;> simp only [optical, phase] <;> fun_prop

private lemma optical_norm_le (p : Parameters) (z : ℝ) (a b : Level) :
    ‖optical p z a b‖ ≤ 2 * ‖p.rabi‖ + ‖p.detuning‖ := by
  have h (g : Fin 2) (e : Fin 4) :
      ‖(p.rabi : ℂ) * ((dipole 2 g e : ℂ) * phase (p.waveNumber * z) +
          (dipole 0 g e : ℂ) * phase (-(p.waveNumber * z)))‖ ≤ 2 * ‖p.rabi‖ := by
    rw [norm_mul, Complex.norm_real]
    have hb q (θ : ℝ) : ‖(dipole q g e : ℂ) * phase θ‖ ≤ 1 := by
      simpa [norm_mul, Complex.norm_real, norm_phase] using norm_dipole_le q g e
    have hsum := (norm_add_le ((dipole 2 g e : ℂ) * phase (p.waveNumber * z))
      ((dipole 0 g e : ℂ) * phase (-(p.waveNumber * z)))).trans
      (add_le_add (hb 2 _) (hb 0 _))
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_add_one_eq_two] using hsum)
      (norm_nonneg p.rabi)
  cases a <;> cases b <;> simp only [optical]
  · simpa only [norm_zero] using
      (show 0 ≤ 2 * ‖p.rabi‖ + ‖p.detuning‖ by positivity)
  · simpa only [norm_star] using (h _ _).trans (le_add_of_nonneg_right (norm_nonneg _))
  · exact (h _ _).trans (le_add_of_nonneg_right (norm_nonneg _))
  · split <;> simp only [norm_neg, Complex.norm_real, norm_zero]
    · exact le_add_of_nonneg_left (by positivity)
    · positivity

/-- Matrix elements of the lowering operator of one emitted polarization. -/
def lowering (q : Polarization) : Level → Level → ℝ
  | .inl g, .inr e => dipole q g e
  | _, _ => 0

private lemma lowering_norm_le (q : Polarization) (a b : Level) : ‖lowering q a b‖ ≤ 1 := by
  cases a <;> cases b <;> simp only [lowering, norm_zero, zero_le_one, norm_dipole_le]

/-- The sum of the squared dipole lowering operators is the excited-state projection. -/
lemma lowering_complete (c d : Level) :
    ∑ a : Level, ∑ q : Polarization, lowering q a c * lowering q a d =
      if c = d then excited c else 0 := by
  cases c with
  | inl g =>
    cases d <;> simp [lowering, excited]
  | inr e =>
    cases d with
    | inl g => simp [lowering]
    | inr f =>
      fin_cases e <;> fin_cases f <;>
        norm_num [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three, excited, lowering,
          dipole, ← sq, Real.sq_sqrt] <;> norm_num [div_pow, Real.sq_sqrt]

/-- The gain from spontaneous emission on a position kernel, including internal transitions.
The labels may include arbitrary spectator degrees of freedom through the position map. -/
def emissionGain {I : Type*} (p : Parameters) (x : I → ℝ)
    (K : Matrix (I × Level) (I × Level) ℂ) : Matrix (I × Level) (I × Level) ℂ := fun i j =>
  (p.decay : ℝ) • ∑ q : Polarization,
    (recoilProfile q (p.waveNumber * (x j.1 - x i.1)) : ℂ) *
      ∑ c : Level, ∑ d : Level, (lowering q i.2 c : ℂ) * (lowering q j.2 d : ℂ) *
        K (i.1, c) (j.1, d)

open scoped ComplexOrder in
/-- The full continuous-recoil gain preserves positive kernels for any spectator system. -/
lemma emissionGain_posSemidef {I : Type*} (p : Parameters) (x : I → ℝ)
    {K : Matrix (I × Level) (I × Level) ℂ} (hK : K.PosSemidef) :
    (emissionGain p x K).PosSemidef := by
  let A (q : Polarization) : Matrix (I × Level) (I × Level) ℂ := fun i j =>
    (recoilProfile q (p.waveNumber * (x j.1 - x i.1)) : ℂ) *
      ∑ c : Level, ∑ d : Level, (lowering q i.2 c : ℂ) * (lowering q j.2 d : ℂ) *
        K (i.1, c) (j.1, d)
  have hA (q : Polarization) : (A q).PosSemidef := by
    have h := recoilProfile_schur_posSemidef q (fun i : I × Level => -(p.waveNumber * x i.1))
      (hK.kernel_congruence (fun (i : I × Level) c => (i.1, c))
        (fun (i : I × Level) c => (lowering q i.2 c : ℂ)))
    simpa only [A, mul_sub, neg_sub_neg, Complex.star_def, Complex.conj_ofReal] using h
  have he : emissionGain p x K = (p.decay : ℝ) • ∑ q, A q := by
    ext i j
    change (p.decay : ℝ) • (∑ q, A q i j) = (p.decay : ℝ) • ((∑ q, A q) i j)
    rw [Matrix.sum_apply]
  rw [he]
  exact (Matrix.posSemidef_sum _ (fun q _ => hA q)).smul p.decay.2


/-- The matrix-unit coefficient of spontaneous emission between two positions. -/
def emissionCoefficient (p : Parameters) (z w : ℝ) (a b c d : Level) : ℂ :=
  Complex.ofReal ((p.decay : ℝ) * ∑ q : Polarization,
    lowering q a c * lowering q b d * recoilProfile q (p.waveNumber * (w - z)))

/-- The positive gain acts through precisely the spontaneous-emission matrix units
of the free-space master equation. -/
lemma emissionGain_apply {I : Type*} (p : Parameters) (x : I → ℝ)
    (K : Matrix (I × Level) (I × Level) ℂ) (i j : I × Level) :
    emissionGain p x K i j = ∑ c : Level, ∑ d : Level,
      emissionCoefficient p (x i.1) (x j.1) i.2 j.2 c d * K (i.1, c) (j.1, d) := by
  simp only [emissionGain, emissionCoefficient, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun q _ => by ring


/-- Summing the diagonal of the gain counts exactly the incoming excited population. -/
lemma sum_emissionGain_diag {I : Type*} (p : Parameters) (x : I → ℝ)
    (K : Matrix (I × Level) (I × Level) ℂ) (i : I) :
    ∑ a : Level, emissionGain p x K (i, a) (i, a) =
      ∑ c : Level, ((p.decay : ℝ) * excited c : ℝ) * K (i, c) (i, c) := by
  have he (c d : Level) : ∑ a : Level, emissionCoefficient p (x i) (x i) a a c d =
      if c = d then Complex.ofReal ((p.decay : ℝ) * excited c) else 0 := by
    simp only [emissionCoefficient, sub_self, mul_zero, recoilProfile_zero, mul_one,
      ← Complex.ofReal_sum, ← Finset.mul_sum, lowering_complete]
    split <;> simp_all
  simp only [emissionGain_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, he, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- The amplitude retained by an internal level when no photon is emitted. -/
def noEmissionAmplitude (r : ℝ) : Level → ℝ
  | .inl _ => 1
  | .inr _ => r

/-- The no-emission branch plus the continuum of emitted-photon branches. -/
def emissionStep {I : Type*} (p : Parameters) (x : I → ℝ) (r w : ℝ)
    (K : Matrix (I × Level) (I × Level) ℂ) : Matrix (I × Level) (I × Level) ℂ := fun i j =>
  (noEmissionAmplitude r i.2 : ℂ) * (noEmissionAmplitude r j.2 : ℂ) * K i j +
    w • emissionGain p x K i j

open scoped ComplexOrder in
/-- With a nonnegative jump weight the emission update preserves positive kernels
on arbitrary position and spectator labels. -/
lemma emissionStep_posSemidef {I : Type*} (p : Parameters) (x : I → ℝ) (r : ℝ) {w : ℝ}
    (hw : 0 ≤ w) {K : Matrix (I × Level) (I × Level) ℂ} (hK : K.PosSemidef) :
    (emissionStep p x r w K).PosSemidef := by
  have h := ((TauCeti.posSemidef_rankOne (fun i : I × Level =>
    (noEmissionAmplitude r i.2 : ℂ))).hadamard hK).add ((emissionGain_posSemidef p x hK).smul hw)
  simp only [Complex.star_def, Complex.conj_ofReal] at h
  exact h

/-- Balancing the two branches preserves the total population at every position. -/
lemma sum_emissionStep_diag {I : Type*} (p : Parameters) (x : I → ℝ) (r w : ℝ)
    (hn : r ^ 2 + w * p.decay = 1) (K : Matrix (I × Level) (I × Level) ℂ) (i : I) :
    ∑ a : Level, emissionStep p x r w K (i, a) (i, a) = ∑ a : Level, K (i, a) (i, a) := by
  simp only [emissionStep, Finset.sum_add_distrib]
  rw [← Finset.smul_sum, sum_emissionGain_diag, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  cases a with
  | inl g => simp [noEmissionAmplitude, excited]
  | inr e =>
    have h : (r : ℂ) ^ 2 + (w : ℂ) * (p.decay : ℝ) = 1 := by exact_mod_cast hn
    simp only [noEmissionAmplitude, excited, mul_one, Complex.real_smul]
    linear_combination (K (i, Sum.inr e) (i, Sum.inr e)) * h


/-- The coefficient mapping entry `(c,d)` to entry `(a,b)` in the bounded part
of the master equation, including the recoil average and anticommutator loss. -/
def generatorEntry (p : Parameters) (a b c d : Level) (x : Coordinates) : ℂ :=
  -Complex.I * ((if b = d then optical p (x 0) a c else 0) -
    (if a = c then optical p (x 1) d b else 0)) +
  emissionCoefficient p (x 0) (x 1) a b c d -
  (if a = c ∧ b = d then Complex.ofReal ((p.decay : ℝ) / 2 * (excited a + excited b)) else 0)

/-- At equal positions the bounded generator has zero internal trace on each matrix unit. -/
lemma sum_generatorEntry_diag (p : Parameters) (c d : Level) (x : Coordinates)
    (hx : x 1 = x 0) : ∑ a, generatorEntry p a a c d x = 0 := by
  classical
  simp only [generatorEntry, emissionCoefficient, hx, sub_self, mul_zero, recoilProfile_zero,
    mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hgain : (∑ a : Level, ((p.decay : ℝ) * ∑ q : Polarization,
      lowering q a c * lowering q a d : ℝ)) = (p.decay : ℝ) *
        (if c = d then excited c else 0) := by
    rw [← Finset.mul_sum, lowering_complete]
  rw [← Complex.ofReal_sum, hgain]
  by_cases h : c = d
  · subst d
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self, mul_zero, ofReal_mul,
      zero_add, and_self, ofReal_div, ofReal_ofNat, ofReal_add]
    ring
  · simp [h, show ∀ a, ¬ (a = c ∧ a = d) from fun a ha => h (ha.1.symm.trans ha.2)]

private lemma generatorEntry_continuous (p : Parameters) (a b c d : Level) :
    Continuous (generatorEntry p a b c d) := by
  have hx (i : Fin 2) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i
  have hl : Continuous (fun x : Coordinates => if b = d then optical p (x 0) a c else 0) := by
    split <;> first | exact (continuous_optical p a c).comp (hx 0) | exact continuous_const
  have hr : Continuous (fun x : Coordinates => if a = c then optical p (x 1) d b else 0) := by
    split <;> first | exact (continuous_optical p d b).comp (hx 1) | exact continuous_const
  have hw (q : Polarization) : Continuous (fun x : Coordinates => lowering q a c * lowering q b d *
      recoilProfile q (p.waveNumber * (x 1 - x 0))) :=
    continuous_const.mul ((continuous_recoilProfile q).comp
      (continuous_const.mul ((hx 1).sub (hx 0))))
  unfold generatorEntry emissionCoefficient
  exact ((continuous_const.mul (hl.sub hr)).add
    (Complex.continuous_ofReal.comp (continuous_const.mul
      (continuous_finsetSum _ fun q _ => hw q)))).sub continuous_const

private lemma generatorEntry_bound (p : Parameters) (a b c d : Level) (x : Coordinates) :
    ‖generatorEntry p a b c d x‖ ≤ 2 * (2 * ‖p.rabi‖ + ‖p.detuning‖) + 4 * p.decay := by
  let B := 2 * ‖p.rabi‖ + ‖p.detuning‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hl : ‖if b = d then optical p (x 0) a c else 0‖ ≤ B := by
    split <;> first | exact optical_norm_le .. | simpa using hB
  have hr : ‖if a = c then optical p (x 1) d b else 0‖ ≤ B := by
    split <;> first | exact optical_norm_le .. | simpa using hB
  have he (c : Level) : 0 ≤ excited c ∧ excited c ≤ 1 := by cases c <;> norm_num [excited]
  have hw (q : Polarization) :
      ‖lowering q a c * lowering q b d * recoilProfile q (p.waveNumber * (x 1 - x 0))‖ ≤ 1 := by
    simp only [norm_mul]
    have hP : ‖recoilProfile q (p.waveNumber * (x 1 - x 0))‖ ≤ 1 := by
      simpa [Real.norm_eq_abs] using abs_recoilProfile_le q (p.waveNumber * (x 1 - x 0))
    have h₁ := mul_le_mul (lowering_norm_le q a c) (lowering_norm_le q b d)
      (norm_nonneg (lowering q b d)) zero_le_one
    simpa using mul_le_mul h₁ hP (norm_nonneg _) (by norm_num : 0 ≤ (1 : ℝ) * 1)
  have hj : ‖(∑ q : Polarization, lowering q a c * lowering q b d *
      recoilProfile q (p.waveNumber * (x 1 - x 0)) : ℝ)‖ ≤ 3 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Polarization, (1 : ℝ) := Finset.sum_le_sum fun q _ => hw q
      _ = 3 := by simp
  have hΓ : 0 ≤ (p.decay : ℝ) := p.decay.2
  have hLoss : ‖if a = c ∧ b = d then Complex.ofReal ((p.decay : ℝ) / 2 *
      (excited a + excited b)) else 0‖ ≤ p.decay := by
    split
    · rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by positivity) (add_nonneg (he a).1 (he b).1))]
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add (he a).2 (he b).2) hΓ]
    · simp
  unfold generatorEntry emissionCoefficient
  apply (norm_sub_le _ _).trans
  refine (add_le_add (norm_add_le _ _) hLoss).trans ?_
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, norm_mul,
    Real.norm_eq_abs (p.decay : ℝ), abs_of_nonneg hΓ]
  have hS := (norm_sub_le (if b = d then optical p (x 0) a c else 0)
    (if a = c then optical p (x 1) d b else 0)).trans (add_le_add hl hr)
  exact (add_le_add (add_le_add hS (mul_le_mul_of_nonneg_left hj hΓ)) le_rfl).trans_eq
    (by dsimp [B]; ring)

/-- The bounded multiplier contributed by one input entry to one output entry. -/
private def generatorCoefficient (p : Parameters) (a b c d : Level) : Coefficient where
  fn := generatorEntry p a b c d
  measurable := (generatorEntry_continuous p a b c d).measurable
  bound := 2 * (2 * ‖p.rabi‖₊ + ‖p.detuning‖₊) + 4 * p.decay
  norm_le := by simpa using generatorEntry_bound p a b c d

/-- The bounded part of the master equation on Hilbert–Schmidt kernels. -/
def generator (p : Parameters) : State →L[ℂ] State :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b =>
    ∑ c : Level, ∑ d : Level, (generatorCoefficient p a b c d).operator ∘L
      ((ContinuousLinearMap.proj d) ∘L (ContinuousLinearMap.proj c))

/-- The bounded generator acts by the optical, emission and loss coefficients
on almost every position pair. -/
lemma generator_apply_ae (p : Parameters) (ρ : State) (a b : Level) :
    ⇑(generator p ρ a b) =ᵐ[volume] fun x =>
      ∑ c : Level, ∑ d : Level, generatorEntry p a b c d x * ρ c d x := by
  let f : Level → Level → Entry := fun c d => (generatorCoefficient p a b c d).operator (ρ c d)
  have he : generator p ρ a b = ∑ c : Level, ∑ d : Level, f c d := by
    simp [generator, f]
  rw [he]
  have hsum : ⇑(∑ c : Level, ∑ d : Level, f c d) =ᵐ[volume]
      ∑ c : Level, ∑ d : Level, (fun x => generatorEntry p a b c d x * ρ c d x) := by
    refine (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun c _ => ?_)
    refine (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun d _ => ?_)
    exact (generatorCoefficient p a b c d).coe_operator (ρ c d)
  exact hsum.trans (ae_of_all _ fun x => by simp only [Finset.sum_apply])


/-! ## C. Kinetic evolution -/

/-- The kinetic phase in Fourier coordinates for the commutator with the free Hamiltonian. -/
private def kineticCoefficient (κ t : ℝ) : Coefficient where
  fn x := phase (-t * κ * ((x 0) ^ 2 - (x 1) ^ 2))
  measurable := by
    have h (i : Fin 2) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i
    apply Continuous.measurable
    unfold phase
    fun_prop
  bound := 1
  norm_le x := (norm_phase _).le

private lemma kinetic_mul_norm (κ t : ℝ) (a : Entry) :
    ‖(kineticCoefficient κ t).operator a‖ = ‖a‖ := by
  have heq : ∀ᵐ x ∂(volume : Measure Coordinates),
      ‖(kineticCoefficient κ t).operator a x‖ = ‖a x‖ := by
    filter_upwards [(kineticCoefficient κ t).coe_operator a] with x hx
    rw [hx, norm_mul]
    simp only [kineticCoefficient, norm_phase, one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (heq.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (heq.mono fun _ h => h.ge))

private lemma kinetic_mul_zero (κ : ℝ) (a : Entry) :
    (kineticCoefficient κ 0).operator a = a := by
  apply Lp.ext
  filter_upwards [(kineticCoefficient κ 0).coe_operator a] with x hx
  simpa [kineticCoefficient, phase] using hx

private lemma kinetic_mul_add (κ s t : ℝ) (a : Entry) :
    (kineticCoefficient κ s).operator ((kineticCoefficient κ t).operator a) =
      (kineticCoefficient κ (s + t)).operator a := by
  apply Lp.ext
  filter_upwards [(kineticCoefficient κ s).coe_operator ((kineticCoefficient κ t).operator a),
    (kineticCoefficient κ t).coe_operator a, (kineticCoefficient κ (s + t)).coe_operator a]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, ← mul_assoc]
  congr 1
  simp only [kineticCoefficient, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma entry_norm_sq (a : Entry) : ‖a‖ ^ 2 = ∫ x, ‖a x‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def]
  rw [← integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) a a)]
  exact integral_congr_ae (ae_of_all _ fun x =>
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (a x)).symm)

private lemma kinetic_mul_strong (κ : ℝ) (a : Entry) :
    Continuous (fun t => (kineticCoefficient κ t).operator a) := by
  apply continuous_iff_continuousAt.2
  intro t
  apply tendsto_iff_dist_tendsto_zero.2
  let f := fun s x => ‖(kineticCoefficient κ s).fn x * a x -
    (kineticCoefficient κ t).fn x * a x‖ ^ 2
  have he (s : ℝ) :
      (dist ((kineticCoefficient κ s).operator a) ((kineticCoefficient κ t).operator a)) ^ 2 =
        ∫ x, f s x := by
    rw [dist_eq_norm, entry_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((kineticCoefficient κ s).operator a)
      ((kineticCoefficient κ t).operator a), (kineticCoefficient κ s).coe_operator a,
      (kineticCoefficient κ t).coe_operator a] with x h₁ h₂ h₃
    rw [h₁]
    change ‖(kineticCoefficient κ s).operator a x - (kineticCoefficient κ t).operator a x‖ ^ 2 = _
    rw [h₂, h₃]
  have hD : Tendsto (fun s => ∫ x, f s x) (𝓝 t) (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Coordinates, (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure Coordinates)) (F := f) (f := fun _ => 0)
      (fun x => 4 * ‖a x‖ ^ 2) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun s =>
        (((kineticCoefficient κ s).memLp_mul a).aestronglyMeasurable.sub
          ((kineticCoefficient κ t).memLp_mul a).aestronglyMeasurable).norm.pow 2
    · refine Eventually.of_forall fun s => ae_of_all _ fun x => ?_
      have h := norm_sub_le ((kineticCoefficient κ s).fn x * a x)
        ((kineticCoefficient κ t).fn x * a x)
      simp only [norm_mul, kineticCoefficient, norm_phase, one_mul] at h
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f s x from sq_nonneg _)]
      change ‖(kineticCoefficient κ s).fn x * a x - (kineticCoefficient κ t).fn x * a x‖ ^ 2 ≤ _
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)
    · have h : Integrable (fun x => ‖a x‖ ^ 2) := by
        exact (show MemLp (a : Coordinates → ℂ) (2 : ℕ) volume by
          simpa using Lp.memLp a).integrable_norm_pow (by decide)
      exact h.const_mul 4
    · apply ae_of_all
      intro x
      have hc : Continuous (fun s => f s x) := by
        dsimp [f, kineticCoefficient, phase]
        fun_prop
      simpa [f] using hc.tendsto t
  have hS := Real.continuous_sqrt.continuousAt.tendsto.comp hD
  simpa only [Function.comp_def, ← he, Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using hS

/-- Kinetic propagation of one kernel entry, by the unitary Fourier transform. -/
def freeEntry (κ t : ℝ) : Entry →L[ℂ] Entry :=
  (Lp.fourierTransformₗᵢ Coordinates ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (kineticCoefficient κ t).operator ∘L
    (Lp.fourierTransformₗᵢ Coordinates ℂ).toContinuousLinearEquiv.toContinuousLinearMap

private lemma freeEntry_strong (κ : ℝ) (a : Entry) : Continuous (fun t => freeEntry κ t a) :=
  (Lp.fourierTransformₗᵢ Coordinates ℂ).symm.continuous.comp (kinetic_mul_strong κ _)

private lemma freeEntry_norm (κ t : ℝ) (a : Entry) : ‖freeEntry κ t a‖ = ‖a‖ := by
  simp [freeEntry, kinetic_mul_norm]

private lemma freeEntry_zero (κ : ℝ) (a : Entry) : freeEntry κ 0 a = a := by
  simp [freeEntry, kinetic_mul_zero]

private lemma freeEntry_add (κ s t : ℝ) (a : Entry) :
    freeEntry κ s (freeEntry κ t a) = freeEntry κ (s + t) a := by
  simp [freeEntry, kinetic_mul_add]

/-- The bounded free propagator on all entries of a quantum state kernel. -/
def free (κ t : ℝ) : State →L[ℂ] State :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b =>
    freeEntry κ t ∘L ((ContinuousLinearMap.proj b) ∘L (ContinuousLinearMap.proj a))

lemma free_norm (κ t : ℝ) (a : State) : ‖free κ t a‖ = ‖a‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2
    intro i
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2
    intro j
    change ‖freeEntry κ t (a i j)‖ ≤ ‖a‖
    rw [freeEntry_norm]
    exact (norm_le_pi_norm (a i) j).trans (norm_le_pi_norm a i)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (free κ t a))).2
    intro i
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (free κ t a))).2
    intro j
    rw [← freeEntry_norm κ t (a i j)]
    exact (norm_le_pi_norm (free κ t a i) j).trans (norm_le_pi_norm (free κ t a) i)

private lemma free_isometry (κ t : ℝ) : Isometry (free κ t) :=
  AddMonoidHomClass.isometry_of_norm _ (free_norm κ t)

lemma free_zero (κ : ℝ) (a : State) : free κ 0 a = a := by
  funext i j
  exact freeEntry_zero κ (a i j)

lemma free_add (κ s t : ℝ) (a : State) :
    free κ s (free κ t a) = free κ (s + t) a := by
  funext i j
  exact freeEntry_add κ s t (a i j)

lemma free_joint (κ : ℝ) : Continuous (fun p : ℝ × State => free κ p.1 p.2) :=
  continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun _ => (free_isometry κ _).lipschitzWith)
    (fun a => continuous_pi fun i => continuous_pi fun j => freeEntry_strong κ (a i j))


/-! ## D. The quantum master equation -/

/-- The axial recoil master equation as a free group with a bounded perturbation. -/
@[expose] def dynamics (p : Parameters) : IsometricEvolution State :=
  ⟨fun t => (free p.kinetic t).restrictScalars ℝ, (generator p).restrictScalars ℝ,
    free_norm p.kinetic, free_zero p.kinetic, free_add p.kinetic, free_joint p.kinetic⟩

/-- The density-kernel master equation in the laboratory frame. -/
def IsMildSolutionOn (p : Parameters) (a : State) (S : Set ℝ) (u : ℝ → State) : Prop :=
  (dynamics p).IsMildOn a S u

/-- The master equation written as a continuous trajectory and its Duhamel identity. -/
lemma isMildSolutionOn_iff (p : Parameters) (a : State) (S : Set ℝ) (u : ℝ → State) :
    IsMildSolutionOn p a S u ↔ ContinuousOn u S ∧ ∀ t ∈ S,
      u t = free p.kinetic t a + ∫ s in 0..t, free p.kinetic (t - s) (generator p (u s)) :=
  Iff.rfl

/-- The axial `σ⁺–σ⁻` master equation with continuous photon recoil has a unique
local mild solution for every square-integrable density kernel. -/
lemma exists_unique_local_mildSolution (p : Parameters) (a : State) :
    ∃ T > 0, ∃ u : ℝ → State, IsMildSolutionOn p a (Icc (-T) T) u ∧
      ∀ w, IsMildSolutionOn p a (Icc (-T) T) w → EqOn u w (Icc (-T) T) :=
  (dynamics p).exists_unique_local a

/-- The axial master equation with both coherent beam kicks and spontaneous-emission
recoil has one forward mild evolution on the whole nonnegative time axis. -/
lemma exists_unique_mildSolution (p : Parameters) (a : State) :
    ∃ u : ℝ → State, IsMildSolutionOn p a (Ici 0) u ∧
      ∀ w, IsMildSolutionOn p a (Ici 0) w → EqOn u w (Ici 0) :=
  (dynamics p).exists_unique_forward a

/-- Complex-linear propagation of an arbitrary square-integrable kernel under both
kinetic transport and the optical and emission generator. -/
@[expose] def propagator (p : Parameters) (t : ℝ≥0) : State →L[ℂ] State :=
  { toFun := (dynamics p).propagator t
    map_add' := map_add _
    map_smul' := fun c a =>
      (IsometricEvolution.map_orbit (p := dynamics p) (q := dynamics p)
        (ContinuousLinearMap.lsmul ℝ ℂ c)
        (fun s v => ((free p.kinetic s).map_smul c v).symm)
        (fun v => ((generator p).map_smul c v).symm) t.2 (a := a)).symm
    cont := ((dynamics p).propagator t).continuous }

@[simp] lemma propagator_apply (p : Parameters) (t : ℝ≥0) (a : State) :
    propagator p t a = (dynamics p).orbit a t := by rfl

@[simp] lemma propagator_zero (p : Parameters) :
    propagator p 0 = ContinuousLinearMap.id ℂ State := by
  ext a : 1
  simp

lemma propagator_add (p : Parameters) (s t : ℝ≥0) :
    propagator p (s + t) = propagator p s ∘L propagator p t := by
  ext a : 1
  simpa [add_comm s t] using (dynamics p).orbit_add a t.2 s.2

lemma continuous_propagator_apply (p : Parameters) (a : State) :
    Continuous (fun t : ℝ≥0 => propagator p t a) :=
  (dynamics p).continuous_propagator_apply a

end ColdAtoms.QuantumPolarizationCooling
