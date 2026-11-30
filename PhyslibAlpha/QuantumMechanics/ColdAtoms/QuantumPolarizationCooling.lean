/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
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

- `recoilDensity_mass` normalizes the projected dipole emission patterns.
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

/-- The coefficient mapping entry `(c,d)` to entry `(a,b)` in the bounded part
of the master equation, including the recoil average and anticommutator loss. -/
def generatorEntry (p : Parameters) (a b c d : Level) (x : Coordinates) : ℂ :=
  -Complex.I * ((if b = d then optical p (x 0) a c else 0) -
    (if a = c then optical p (x 1) d b else 0)) +
  Complex.ofReal ((p.decay : ℝ) * ∑ q : Polarization,
    lowering q a c * lowering q b d * recoilProfile q (p.waveNumber * (x 1 - x 0))) -
  (if a = c ∧ b = d then Complex.ofReal ((p.decay : ℝ) / 2 * (excited a + excited b)) else 0)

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
  unfold generatorEntry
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
  unfold generatorEntry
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

private lemma free_norm (κ t : ℝ) (a : State) : ‖free κ t a‖ = ‖a‖ := by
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

private lemma free_zero (κ : ℝ) (a : State) : free κ 0 a = a := by
  funext i j
  exact freeEntry_zero κ (a i j)

private lemma free_add (κ s t : ℝ) (a : State) :
    free κ s (free κ t a) = free κ (s + t) a := by
  funext i j
  exact freeEntry_add κ s t (a i j)

private lemma free_joint (κ : ℝ) : Continuous (fun p : ℝ × State => free κ p.1 p.2) :=
  continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun _ => (free_isometry κ _).lipschitzWith)
    (fun a => continuous_pi fun i => continuous_pi fun j => freeEntry_strong κ (a i j))


/-! ## D. The quantum master equation -/

section Evolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [CompleteSpace E]

/-- An isometric free group and a bounded perturbation on a Banach space. -/
private structure BoundedEvolution (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  /-- The free group. -/
  free : ℝ → E →L[ℂ] E
  /-- The bounded perturbation. -/
  generator : E →L[ℂ] E
  /-- Each free map preserves the norm. -/
  free_norm : ∀ t a, ‖free t a‖ = ‖a‖
  /-- The time-zero map is the identity. -/
  free_zero : ∀ a, free 0 a = a
  /-- Time-addition law. -/
  free_add : ∀ s t a, free s (free t a) = free (s + t) a
  /-- Joint strong continuity. -/
  free_joint : Continuous (fun z : ℝ × E => free z.1 z.2)

/-- The interaction-picture dissipative generator after removing kinetic propagation. -/
private def rotating (p : BoundedEvolution E) (t : ℝ) : E →L[ℂ] E :=
  p.free (-t) ∘L p.generator ∘L p.free t

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma rotating_joint (p : BoundedEvolution E) :
    Continuous (fun z : ℝ × E => rotating p z.1 z.2) := by
  have h : Continuous (fun z : ℝ × E => p.generator (p.free z.1 z.2)) :=
    (p.generator).continuous.comp (p.free_joint)
  have hpair : Continuous (fun z : ℝ × E => (-z.1, p.generator (p.free z.1 z.2))) :=
    continuous_fst.neg.prodMk h
  exact (p.free_joint).comp hpair

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma norm_rotating_le (p : BoundedEvolution E) (t : ℝ) (a : E) :
    ‖rotating p t a‖ ≤ ‖p.generator‖ * ‖a‖ := by
  change ‖p.free (-t) (p.generator (p.free t a))‖ ≤ _
  rw [p.free_norm, ← p.free_norm t a]
  exact (p.generator).le_opNorm _

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma rotating_lipschitz (p : BoundedEvolution E) (t : ℝ) :
    LipschitzWith ‖p.generator‖₊ (rotating p t) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  exact norm_rotating_le p t (a - b)

/-- The laboratory-frame master equation, with the kinetic commutator as a free propagator
and the optical and spontaneous-emission terms integrated in Duhamel form. -/
private def ModelMild (p : BoundedEvolution E) (a : E) (S : Set ℝ) (u : ℝ → E) : Prop :=
  ContinuousOn u S ∧ ∀ t ∈ S,
    u t = p.free t a + ∫ s in 0..t, p.free (t - s) (p.generator (u s))

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma rotating_integrand_continuous (p : BoundedEvolution E) {S : Set ℝ} {v : ℝ → E}
    (h : ContinuousOn v S) : ContinuousOn (fun s => rotating p s (v s)) S := by
  have hpair : ContinuousOn (fun s : ℝ => (s, v s)) S := continuousOn_id.prodMk h
  exact (rotating_joint p).comp_continuousOn' hpair

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma free_along_continuous (p : BoundedEvolution E) (t : ℝ) {S : Set ℝ} {u : ℝ → E}
    (h : ContinuousOn u S) :
    ContinuousOn (fun s => p.free (t - s) (p.generator (u s))) S := by
  have htime : Continuous (fun s : ℝ => t - s) := continuous_const.sub continuous_id
  have hu : ContinuousOn (fun s : ℝ => p.generator (u s)) S :=
    (p.generator).continuous.comp_continuousOn' h
  have hpair : ContinuousOn (fun s : ℝ => (t - s, p.generator (u s))) S :=
    htime.continuousOn.prodMk hu
  exact (p.free_joint).comp_continuousOn' hpair

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma free_continuousOn (p : BoundedEvolution E) {f : ℝ → ℝ} {S : Set ℝ} {v : ℝ → E}
    (hf : ContinuousOn f S) (hv : ContinuousOn v S) :
    ContinuousOn (fun t => p.free (f t) (v t)) S := by
  have hpair : ContinuousOn (fun t => (f t, v t)) S := hf.prodMk hv
  exact p.free_joint.comp_continuousOn' hpair

private lemma mild_of_picard {p : BoundedEvolution E} {a : E} {S : Set ℝ} {v : ℝ → E}
    (hS : ∀ t ∈ S, uIcc 0 t ⊆ S) (hv : ContinuousOn v S)
    (he : ∀ t ∈ S, v t = a + ∫ s in 0..t, rotating p s (v s)) :
    ModelMild p a S (fun t => p.free t (v t)) := by
  refine ⟨free_continuousOn p continuousOn_id hv, ?_⟩
  intro t ht
  have hi : IntervalIntegrable (fun s => rotating p s (v s)) volume 0 t :=
    ((rotating_integrand_continuous p hv).mono (hS t ht)).intervalIntegrable
  calc
    p.free t (v t) = p.free t (a + ∫ s in 0..t, rotating p s (v s)) :=
      congrArg (p.free t) (he t ht)
    _ = _ := by
      rw [map_add, ← (p.free t).intervalIntegral_comp_comm hi]
      refine congrArg (p.free t a + ·) ?_
      exact intervalIntegral.integral_congr fun s _ => by
        change p.free t (p.free (-s) (p.generator (p.free s (v s)))) = _
        rw [p.free_add, sub_eq_add_neg]

private lemma picard_of_mild {p : BoundedEvolution E} {a : E} {S : Set ℝ} {u : ℝ → E}
    (hS : ∀ t ∈ S, uIcc 0 t ⊆ S) (hu : ModelMild p a S u) :
    let v := fun s => p.free (-s) (u s)
    ContinuousOn v S ∧ ∀ t ∈ S, v t = a + ∫ s in 0..t, rotating p s (v s) := by
  refine ⟨free_continuousOn p continuous_id.neg.continuousOn hu.1, fun t ht => ?_⟩
  have hi : IntervalIntegrable (fun s => p.free (t - s) (p.generator (u s))) volume 0 t :=
    ((free_along_continuous p t hu.1).mono (hS t ht)).intervalIntegrable
  calc
    p.free (-t) (u t) = p.free (-t)
        (p.free t a + ∫ s in 0..t, p.free (t - s) (p.generator (u s))) :=
      congrArg (p.free (-t)) (hu.2 t ht)
    _ = _ := by
      rw [map_add, p.free_add, neg_add_cancel, p.free_zero,
        ← (p.free (-t)).intervalIntegral_comp_comm hi]
      refine congrArg (a + ·) ?_
      refine intervalIntegral.integral_congr fun s _ => ?_
      change p.free (-t) (p.free (t - s) (p.generator (u s))) =
        p.free (-s) (p.generator (p.free s (p.free (-s) (u s))))
      rw [p.free_add, p.free_add, add_neg_cancel, p.free_zero, show -t + (t - s) = -s by ring]

private lemma picard_deriv {p : BoundedEvolution E} {a : E} {l T : ℝ} {v : ℝ → E}
    (h₀ : (0 : ℝ) ∈ Icc l T) (hv : ContinuousOn v (Icc l T))
    (he : ∀ t ∈ Icc l T, v t = a + ∫ s in 0..t, rotating p s (v s)) :
    ∀ t ∈ Icc l T, HasDerivWithinAt v (rotating p t (v t)) (Icc l T) t := by
  intro t ht
  have h := ODE.hasDerivWithinAt_picard_Icc h₀
    (f := fun t a => rotating p t a) (u := univ) (rotating_joint p).continuousOn hv
    (fun _ _ => mem_univ _) a ht
  exact h.congr_of_mem (fun x hx => he x hx) ht

/-- A common local existence time independent of the initial kernel and starting time. -/
private def localStep (p : BoundedEvolution E) : ℝ :=
  1 / (2 * (‖p.generator‖ + 1))

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma localStep_pos (p : BoundedEvolution E) : 0 < localStep p := by
  unfold localStep
  positivity

private lemma shifted_exists (p : BoundedEvolution E) (a : E) (τ : ℝ) :
    ∃ v : ℝ → E, ContinuousOn v (Icc (-localStep p) (localStep p)) ∧
      (∀ t ∈ Icc (-localStep p) (localStep p),
        v t = a + ∫ s in 0..t, rotating p (τ + s) (v s)) := by
  let K := ‖p.generator‖₊
  let r := ‖a‖₊
  let A : ℝ≥0 := 2 * (r + 1)
  let T := localStep p
  have hT : 0 < T := localStep_pos p
  let t₀ : Icc (-T) T := ⟨0, ⟨by linarith, hT.le⟩⟩
  have h : IsPicardLindelof (fun t : ℝ => (rotating p (τ + t) : E → E))
      t₀ (0 : E) A r (K * A) K := by
    constructor
    · exact fun t _ => (rotating_lipschitz p (τ + t)).lipschitzOnWith
    · exact fun x _ => ((rotating_joint p).comp
        ((continuous_const.add continuous_id).prodMk continuous_const)).continuousOn
    · intro t _ x hx
      change ‖rotating p (τ + t) x‖ ≤ (K : ℝ) * (A : ℝ)
      exact (norm_rotating_le p (τ + t) x).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) K.2)
    · change (K : ℝ) * (A : ℝ) * max (T - 0) (0 - -T) ≤ (A : ℝ) - r
      simp only [sub_zero, sub_neg_eq_add, zero_add, max_self]
      have hb : (K : ℝ) * T ≤ 1 / 2 := by
        change (K : ℝ) * (1 / (2 * ((K : ℝ) + 1))) ≤ 1 / 2
        rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
        linarith
      calc
        (K : ℝ) * (A : ℝ) * T = (A : ℝ) * ((K : ℝ) * T) := by ring
        _ ≤ (A : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left hb A.2
        _ ≤ (A : ℝ) - r := by
          simp only [A, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat, NNReal.coe_one]
          linarith
  have ha : a ∈ closedBall (0 : E) r := by simp [r]
  obtain ⟨v, hv⟩ := ODE.FunSpace.exists_isFixedPt_next h ha
  refine ⟨v.compProj, v.continuous_compProj.continuousOn, fun t ht => ?_⟩
  exact (v.compProj_of_mem ht).trans ((ODE.FunSpace.isFixedPt_next_iff h ha).mp hv ⟨t, ht⟩)

/-- For every Hilbert–Schmidt input kernel, the axial `σ⁺–σ⁻` master equation with
the normalized continuum recoil law has a unique local mild solution. -/
private lemma exists_unique_local (p : BoundedEvolution E) (a : E) :
    ∃ T > 0, ∃ u : ℝ → E, ModelMild p a (Icc (-T) T) u ∧
      ∀ w, ModelMild p a (Icc (-T) T) w → EqOn u w (Icc (-T) T) := by
  let T := localStep p
  have hT : 0 < T := localStep_pos p
  obtain ⟨v, hv, he₀⟩ := shifted_exists p a 0
  have he : ∀ t ∈ Icc (-T) T, v t = a + ∫ s in 0..t, rotating p s (v s) := by
    simpa only [zero_add] using he₀
  have h₀ : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have hS (t : ℝ) (ht : t ∈ Icc (-T) T) : uIcc 0 t ⊆ Icc (-T) T := uIcc_subset_Icc h₀ ht
  refine ⟨T, hT, _, mild_of_picard hS hv he, fun w hw => ?_⟩
  obtain ⟨hwc, hwe⟩ := picard_of_mild hS hw
  let z := fun s => p.free (-s) (w s)
  have hinit : v 0 = z 0 := by
    have h₁ : v 0 = a := by simpa only [intervalIntegral.integral_same, add_zero] using he 0 h₀
    have h₂ : z 0 = a := by simpa only [intervalIntegral.integral_same, add_zero] using hwe 0 h₀
    exact h₁.trans h₂.symm
  have hv' := picard_deriv h₀ hv he
  have hz' := picard_deriv h₀ hwc hwe
  have ho : EqOn v z (Ioo (-T) T) :=
    ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
      (fun t _ => (rotating_lipschitz p t).lipschitzOnWith)
      (show (0 : ℝ) ∈ Ioo (-T) T from ⟨by linarith, hT⟩)
      (fun t ht => ⟨(hv' t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2), trivial⟩)
      (fun t ht => ⟨(hz' t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2), trivial⟩)
      hinit
  have hc : EqOn v z (Icc (-T) T) :=
    ho.of_subset_closure hv hwc Ioo_subset_Icc_self
      (by rw [closure_Ioo (show -T ≠ T by linarith)])
  intro t ht
  change p.free t (v t) = w t
  rw [hc ht]
  change p.free t (p.free (-t) (w t)) = w t
  rw [p.free_add, add_neg_cancel, p.free_zero]


/-- An integral solution in the interaction picture. -/
private def PicardOn (p : BoundedEvolution E) (a : E) (S : Set ℝ) (v : ℝ → E) : Prop :=
  ContinuousOn v S ∧ ∀ t ∈ S, v t = a + ∫ s in 0..t, rotating p s (v s)

omit [CompleteSpace E] in
private lemma PicardOn.mono {p : BoundedEvolution E} {a : E} {S S' : Set ℝ}
    {v : ℝ → E} (hv : PicardOn p a S v) (hS : S' ⊆ S) : PicardOn p a S' v :=
  ⟨hv.1.mono hS, fun t ht => hv.2 t (hS ht)⟩

private lemma nhdsWithin_Icc_mem {t T : ℝ} (ht : t < T) :
    Icc 0 T ∈ 𝓝[Ici (0 : ℝ)] t := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with r h₁ h₂
  exact ⟨h₁, h₂.le⟩

omit [NormedSpace ℂ E] [CompleteSpace E] in
private lemma rightDeriv_of_Icc {T t : ℝ} {v : ℝ → E} {d : E}
    (ht : t ∈ Ico 0 T) (hd : HasDerivWithinAt v d (Icc 0 T) t) :
    HasDerivWithinAt v d (Ici t) t :=
  hd.mono_of_mem_nhdsWithin
    (nhdsWithin_mono t (Ici_subset_Ici.mpr ht.1) (nhdsWithin_Icc_mem ht.2))

private lemma PicardOn.eqOn {p : BoundedEvolution E} {a : E} {T : ℝ} {v w : ℝ → E}
    (hT : 0 ≤ T) (hv : PicardOn p a (Icc 0 T) v) (hw : PicardOn p a (Icc 0 T) w) :
    EqOn v w (Icc 0 T) := by
  have h₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hinit : v 0 = w 0 := by
    simp only [hv.2 0 h₀, hw.2 0 h₀, intervalIntegral.integral_same, add_zero]
  exact ODE_solution_unique (rotating_lipschitz p) hv.1
    (fun t ht => rightDeriv_of_Icc ht (picard_deriv h₀ hv.1 hv.2 t (Ico_subset_Icc_self ht)))
    hw.1
    (fun t ht => rightDeriv_of_Icc ht (picard_deriv h₀ hw.1 hw.2 t (Ico_subset_Icc_self ht)))
    hinit

private lemma extend_picard (p : BoundedEvolution E) (a : E) {τ : ℝ} {v : ℝ → E}
    (hτ : 0 ≤ τ) (hv : PicardOn p a (Icc 0 τ) v) :
    ∃ u, PicardOn p a (Icc 0 (τ + localStep p)) u := by
  classical
  let T := localStep p
  have hT : 0 < T := localStep_pos p
  obtain ⟨w, hwc, hwe⟩ := shifted_exists p (v τ) τ
  have hz : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have hw₀ : w 0 = v τ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hwe 0 hz
  let u := (Iic τ).piecewise v (fun t => w (t - τ))
  have hleft : EqOn u v (Icc 0 τ) := fun t ht => piecewise_eq_of_mem _ _ _ ht.2
  have hright : EqOn u (fun t => w (t - τ)) (Icc τ (τ + T)) := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      simpa only [sub_self, hw₀] using hleft (show τ ∈ Icc 0 τ from ⟨hτ, le_rfl⟩)
    · exact piecewise_eq_of_notMem _ _ _ (not_le_of_gt h)
  have htshift (t : ℝ) (ht : t ∈ Icc τ (τ + T)) : t - τ ∈ Icc (-T) T :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hunion : Icc 0 (τ + T) = Icc 0 τ ∪ Icc τ (τ + T) :=
    (Icc_union_Icc_eq_Icc hτ (le_add_of_nonneg_right hT.le)).symm
  have huc : ContinuousOn u (Icc 0 (τ + T)) := by
    rw [hunion, continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    refine ⟨hv.1.congr hleft, ?_⟩
    have hw' : ContinuousOn (fun t => w (t - τ)) (Icc τ (τ + T)) :=
      hwc.comp ((continuous_id.sub continuous_const).continuousOn) htshift
    exact hw'.congr hright
  refine ⟨u, huc, ?_⟩
  intro t ht
  change t ∈ Icc 0 (τ + T) at ht
  have h₀ : (0 : ℝ) ∈ Icc 0 (τ + T) := ⟨le_rfl, by linarith⟩
  have hτ' : τ ∈ Icc 0 (τ + T) := ⟨hτ, by linarith⟩
  have hleft_int (r : ℝ) (hr : r ∈ Icc 0 τ) :
      (∫ s in 0..r, rotating p s (v s)) = ∫ s in 0..r, rotating p s (u s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    exact congrArg (rotating p s) (hleft (uIcc_subset_Icc ⟨le_rfl, hτ⟩ hr hs)).symm
  have ht_cases : t ∈ Icc 0 τ ∨ t ∈ Icc τ (τ + T) := by
    simpa only [hunion, mem_union] using ht
  rcases ht_cases with ht' | ht'
  · rw [hleft ht', hv.2 t ht', hleft_int t ht']
  · have hseg : uIcc τ t ⊆ Icc τ (τ + T) := uIcc_subset_Icc ⟨le_rfl, hτ'.2⟩ ht'
    have hright_int : (∫ s in τ..t, rotating p s (w (s - τ))) =
        ∫ s in τ..t, rotating p s (u s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact congrArg (rotating p s) (hright (hseg hs)).symm
    have hshift : (∫ s in 0..t - τ, rotating p (τ + s) (w s)) =
        ∫ s in τ..t, rotating p s (w (s - τ)) := by
      simpa only [add_zero, add_sub_cancel_left, add_sub_cancel] using
        (intervalIntegral.integral_comp_add_left
          (f := fun s => rotating p s (w (s - τ))) (a := 0) (b := t - τ) τ)
    let f := fun s => rotating p s (u s)
    have hf := rotating_integrand_continuous p huc
    have hi₁ : IntervalIntegrable f volume 0 τ :=
      (hf.mono (uIcc_subset_Icc h₀ hτ')).intervalIntegrable
    have hi₂ : IntervalIntegrable f volume τ t :=
      (hf.mono (uIcc_subset_Icc hτ' ht)).intervalIntegrable
    calc
      u t = w (t - τ) := hright ht'
      _ = (a + ∫ s in 0..τ, f s) + ∫ s in τ..t, f s := by
        rw [hwe (t - τ) (htshift t ht'), hshift, hright_int, hv.2 τ ⟨hτ, le_rfl⟩,
          hleft_int τ ⟨hτ, le_rfl⟩]
      _ = a + ∫ s in 0..t, f s := by
        rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]

private lemma exists_picard_bounded (p : BoundedEvolution E) (a : E) (T : ℝ) :
    ∃ u, PicardOn p a (Icc 0 T) u := by
  have hstep := localStep_pos p
  have hn (n : ℕ) : ∃ u, PicardOn p a (Icc 0 ((n : ℝ) * localStep p)) u := by
    induction n with
    | zero =>
      refine ⟨fun _ => a, continuousOn_const, fun t ht => ?_⟩
      have ht₀ : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      simp [ht₀]
    | succ n ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨v, hv⟩ := extend_picard p a (by positivity : 0 ≤ (n : ℝ) * localStep p) hu
      exact ⟨v, by simpa only [Nat.cast_succ, add_mul, one_mul] using hv⟩
  obtain ⟨n, hnT⟩ := exists_nat_gt (T / localStep p)
  obtain ⟨v, hv⟩ := hn n
  have hTN := (div_lt_iff₀ hstep).1 hnT
  exact ⟨v, hv.mono (Icc_subset_Icc_right hTN.le)⟩

private lemma exists_picard_forward (p : BoundedEvolution E) (a : E) :
    ∃ u, PicardOn p a (Ici 0) u := by
  choose v hv using exists_picard_bounded p a
  let u := fun t : ℝ => v (t + 1) t
  have hu (T : ℝ) : EqOn u (v T) (Icc 0 T) := by
    intro t ht
    exact ((hv (t + 1)).mono (Icc_subset_Icc_right (by linarith : t ≤ t + 1))).eqOn
      ht.1 ((hv T).mono (Icc_subset_Icc_right ht.2)) ⟨ht.1, le_rfl⟩
  refine ⟨u, ⟨?_, fun t ht => ?_⟩⟩
  · intro t ht
    have htl : t < t + 1 := by linarith
    have htt : t ∈ Icc 0 (t + 1) := ⟨ht, htl.le⟩
    have hmem := nhdsWithin_Icc_mem (t := t) htl
    have hcont := (hv (t + 1)).1 t htt
    exact (hcont.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
      ((hu (t + 1)).eventuallyEq_of_mem hmem) ((hu (t + 1)) htt)
  · have htt : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
    rw [hu t htt, (hv t).2 t htt]
    refine congrArg (a + ·) (intervalIntegral.integral_congr fun s hs => ?_)
    rw [uIcc_of_le ht] at hs
    exact congrArg (rotating p s) (hu t hs).symm

private lemma exists_unique_forward (p : BoundedEvolution E) (a : E) :
    ∃ u, ModelMild p a (Ici 0) u ∧ ∀ w, ModelMild p a (Ici 0) w → EqOn u w (Ici 0) := by
  obtain ⟨v, hv⟩ := exists_picard_forward p a
  have hS (t : ℝ) (ht : t ∈ Ici 0) : uIcc 0 t ⊆ Ici 0 := by
    rw [uIcc_of_le ht]
    exact Icc_subset_Ici_self
  refine ⟨_, mild_of_picard hS hv.1 hv.2, fun w hw t ht => ?_⟩
  have hz : PicardOn p a (Ici 0) (fun s => p.free (-s) (w s)) := picard_of_mild hS hw
  have he := (hv.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).eqOn ht
    (hz.mono Icc_subset_Ici_self) (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
  change p.free t (v t) = w t
  calc
    _ = p.free t (p.free (-t) (w t)) := congrArg (p.free t) he
    _ = w t := by rw [p.free_add, add_neg_cancel, p.free_zero]

end Evolution

/-- The axial recoil master equation as a free group with a bounded perturbation. -/
private def dynamics (p : Parameters) : BoundedEvolution State :=
  ⟨free p.kinetic, generator p, free_norm p.kinetic, free_zero p.kinetic,
    free_add p.kinetic, free_joint p.kinetic⟩

/-- The density-kernel master equation in the laboratory frame. -/
def IsMildSolutionOn (p : Parameters) (a : State) (S : Set ℝ) (u : ℝ → State) : Prop :=
  ModelMild (dynamics p) a S u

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
  exists_unique_local (dynamics p) a

/-- The axial master equation with both coherent beam kicks and spontaneous-emission
recoil has one forward mild evolution on the whole nonnegative time axis. -/
lemma exists_unique_mildSolution (p : Parameters) (a : State) :
    ∃ u : ℝ → State, IsMildSolutionOn p a (Ici 0) u ∧
      ∀ w, IsMildSolutionOn p a (Ici 0) w → EqOn u w (Ici 0) :=
  exists_unique_forward (dynamics p) a

end ColdAtoms.QuantumPolarizationCooling
