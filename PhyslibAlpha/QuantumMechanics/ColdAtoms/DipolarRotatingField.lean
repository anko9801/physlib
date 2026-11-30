/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarSpinor
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rotating dipoles in a condensate

Circular precession determines the secular dipolar tensor and its finite-frequency correction.

## i. Overview

In the laboratory frame a locked polarization traces a cone. In a frame rotating about the
field axis the momentum direction also traces a cone, with the opposite angular velocity.
Both computations involve the same real bilinear tensor. Its cycle average applies to
arbitrary fixed spin projections. For a polarized gas, interchanging the two unit directions
gives the usual rotational tuning of the Fourier multiplier. The finite-time estimate here
integrates the interaction at fixed projections and momentum.

The Zeeman equation uses signed angular frequencies and the convention ds/dt = B × s.
The locked orbit is an exact prepared solution of that equation.

## ii. Key results

- `cycle_average` gives the exact secular tensor tested against arbitrary spin vectors.
- `integral_error_le` bounds the accumulated error uniformly in the two times and drive phase.
- `locked_magic_angle` gives an exact Zeeman orbit with vanishing integrated polarized coupling.
- `spinor_energy_period` averages the dipolar energy of an arbitrary fixed lattice spin profile.

## iii. Table of contents

- A. Circular precession
- B. Secular tensor and finite-frequency remainder
- C. Locked polarization and spinor interaction energy

## iv. References

- S. Giovanazzi, A. Görlitz and T. Pfau, *Tuning the dipolar interaction in quantum gases*.
  https://doi.org/10.1103/PhysRevLett.89.130401
- S. Baillie and P. B. Blakie, *Rotational tuning of the dipole-dipole interaction
  in a Bose gas of magnetic atoms*. https://doi.org/10.1103/PhysRevA.101.043606
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarRotatingField

open DipolarTensor Matrix Real

/-! ## A. Circular precession -/

/-- A vector rotating about the third axis, with transverse and axial components `a,b`. -/
def orbit (a b φ : ℝ) : Cartesian := ![a * cos φ, a * sin φ, b]

/-- The rotation axis. -/
def axis : Cartesian := ![0, 0, 1]

lemma orbit_norm_sq (a b φ : ℝ) : orbit a b φ ⬝ᵥ orbit a b φ = a ^ 2 + b ^ 2 := by
  simp [orbit, dotProduct, Fin.sum_univ_three]
  linear_combination a ^ 2 * Real.sin_sq_add_cos_sq φ

/-- The locked spin satisfies the laboratory-frame precession equation at every time.
The alignment condition uses the signed detuning from the rotation frequency. -/
lemma locked_precession (p z ω δ a b t : ℝ) (h : (z - ω) * a = p * b) :
    HasDerivAt (fun s => orbit a b (ω * s + δ))
      (crossProduct (orbit p z (ω * t + δ)) (orbit a b (ω * t + δ))) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have hφ := ((hasDerivAt_id t).const_mul ω).add_const δ
  fin_cases i
  · convert (hφ.cos.const_mul a) using 1
    · rfl
    · change p * sin _ * b - z * (a * sin _) = a * (-sin _ * (ω * 1))
      simp only [id_eq]
      linear_combination -sin (ω * t + δ) * h
  · convert (hφ.sin.const_mul a) using 1
    · rfl
    · change z * (a * cos _) - p * cos _ * b = a * (cos _ * (ω * 1))
      simp only [id_eq]
      linear_combination cos (ω * t + δ) * h
  · convert hasDerivAt_const t b using 1
    · rfl
    · change p * cos _ * (a * sin _) - p * sin _ * (a * cos _) = 0
      ring

/-! ## B. Secular tensor and finite-frequency remainder -/

/-- Rotational tuning factor for a unit cone with axial projection `b`. -/
def tuning (b : ℝ) := (3 * b ^ 2 - 1) / 2

/-- Bilinear dipolar coupling evaluated on two spin vectors. -/
def coupling (c : ℝ) (n u v : Cartesian) := u ⬝ᵥ (tensor c n *ᵥ v)

private lemma coupling_eq (c : ℝ) (n u v : Cartesian) :
    coupling c n u v = 3 * c * (n ⬝ᵥ v) * (u ⬝ᵥ n) - c * (u ⬝ᵥ v) := by
  simp [coupling, tensor_mulVec, dotProduct_sub, dotProduct_smul]

/-- Interchanging unit polarization and momentum preserves the projected interaction. -/
lemma coupling_exchange (c : ℝ) {n e : Cartesian} (hn : n ⬝ᵥ n = 1) (he : e ⬝ᵥ e = 1) :
    coupling c n e e = coupling c e n n := by
  simp only [coupling_eq, hn, he]
  ring

/-- The constant term and the first two real harmonics of a rotating tensor contraction. -/
structure Harmonics where
  /-- Secular part of the tensor contraction. -/
  mean : ℝ
  /-- In-phase fundamental amplitude. -/
  cos₁ : ℝ
  /-- Quadrature fundamental amplitude. -/
  sin₁ : ℝ
  /-- In-phase second harmonic. -/
  cos₂ : ℝ
  /-- Quadrature second harmonic. -/
  sin₂ : ℝ

/-- Fourier coefficients for the spin projections on a circular cone. -/
def coefficients (c a b : ℝ) (u v : Cartesian) : Harmonics where
  mean := tuning b * coupling c axis u v
  cos₁ := 3 * c * a * b * (u 0 * v 2 + u 2 * v 0)
  sin₁ := 3 * c * a * b * (u 1 * v 2 + u 2 * v 1)
  cos₂ := 3 * c * a ^ 2 / 2 * (u 0 * v 0 - u 1 * v 1)
  sin₂ := 3 * c * a ^ 2 / 2 * (u 0 * v 1 + u 1 * v 0)

private def Harmonics.value (q : Harmonics) (x : ℝ) :=
  q.mean + q.cos₁ * cos x + q.sin₁ * sin x + q.cos₂ * cos (2 * x) + q.sin₂ * sin (2 * x)

private lemma coupling_orbit (c a b x : ℝ) (h : a ^ 2 + b ^ 2 = 1) (u v : Cartesian) :
    coupling c (orbit a b x) u v = (coefficients c a b u v).value x := by
  simp [coupling_eq, coefficients, Harmonics.value, orbit, axis, tuning, dotProduct,
    Fin.sum_univ_three, Real.cos_two_mul, Real.sin_two_mul]
  have ha : a ^ 2 = 1 - b ^ 2 := by linarith
  have hs : sin x ^ 2 = 1 - cos x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  ring_nf
  simp only [ha, hs]
  ring

private def Harmonics.primitive (q : Harmonics) (x : ℝ) :=
  q.cos₁ * sin x - q.sin₁ * cos x + q.cos₂ / 2 * sin (2 * x) - q.sin₂ / 2 * cos (2 * x)

private lemma Harmonics.hasDerivAt_primitive (q : Harmonics) (x : ℝ) :
    HasDerivAt q.primitive (q.value x - q.mean) x := by
  have hd := (hasDerivAt_id x).const_mul (2 : ℝ)
  convert ((((Real.hasDerivAt_sin x).const_mul q.cos₁).sub
    ((Real.hasDerivAt_cos x).const_mul q.sin₁)).add (hd.sin.const_mul (q.cos₂ / 2))).sub
    (hd.cos.const_mul (q.sin₂ / 2)) using 1
  · rfl
  · dsimp [Harmonics.value]
    ring

private lemma Harmonics.primitive_period (q : Harmonics) (x : ℝ) :
    q.primitive (x + 2 * π) = q.primitive x := by
  simp [Harmonics.primitive, show 2 * (x + 2 * π) = 2 * x + 2 * π + 2 * π by ring]

private lemma Harmonics.integral_value (q : Harmonics) (ω δ l r : ℝ) (hω : ω ≠ 0) :
    ∫ t in l..r, q.value (ω * t + δ) = (r - l) * q.mean +
      (q.primitive (ω * r + δ) - q.primitive (ω * l + δ)) / ω := by
  have hd (t : ℝ) : HasDerivAt (fun s => s * q.mean + q.primitive (ω * s + δ) / ω)
      (q.value (ω * t + δ)) t := by
    have hφ := ((hasDerivAt_id t).const_mul ω).add_const δ
    convert ((hasDerivAt_id t).mul_const q.mean).add
      (((q.hasDerivAt_primitive _).comp t hφ).div_const ω) using 1
    · rfl
    · dsimp
      field_simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (by apply Continuous.intervalIntegrable; unfold Harmonics.value; fun_prop)]
  ring

/-- Exact angular average over any full cycle, with no assumption on the initial phase. -/
lemma cycle_average (c a b δ : ℝ) (h : a ^ 2 + b ^ 2 = 1) (u v : Cartesian) :
    (∫ φ in δ..δ + 2 * π, coupling c (orbit a b φ) u v) / (2 * π) =
      tuning b * coupling c axis u v := by
  simp_rw [coupling_orbit c a b _ h]
  have hi := (coefficients c a b u v).integral_value 1 0 δ (δ + 2 * π) one_ne_zero
  simp only [one_mul, add_zero, Harmonics.primitive_period, sub_self, zero_div, add_zero] at hi
  rw [hi]
  change _ * _ / _ = _
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (by positivity)]
  rfl

/-- Explicit first- and second-harmonic amplitude bound for the oscillatory primitive. -/
def remainderBound (c a b : ℝ) (u v : Cartesian) : ℝ :=
  let q := coefficients c a b u v
  2 * (|q.cos₁| + |q.sin₁| + |q.cos₂ / 2| + |q.sin₂ / 2|)

private lemma Harmonics.primitive_bound (q : Harmonics) (x : ℝ) :
    |q.primitive x| ≤ |q.cos₁| + |q.sin₁| + |q.cos₂ / 2| + |q.sin₂ / 2| := by
  have hs (k y : ℝ) : |k * sin y| ≤ |k| := by
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one y) (abs_nonneg k)
  have hc (k y : ℝ) : |k * cos y| ≤ |k| := by
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one y) (abs_nonneg k)
  unfold Harmonics.primitive
  grw [abs_sub, abs_add_le, abs_sub, hs, hc, hs, hc]

/-- The error accumulated by the unaveraged interaction is bounded on every time interval,
uniformly in the starting phase, by an explicit amplitude divided by the rotation frequency. -/
lemma integral_error_le (c a b ω δ l r : ℝ) (h : a ^ 2 + b ^ 2 = 1) (hω : ω ≠ 0)
    (u v : Cartesian) :
    |(∫ t in l..r, coupling c (orbit a b (ω * t + δ)) u v) -
      (r - l) * (tuning b * coupling c axis u v)| ≤ remainderBound c a b u v / |ω| := by
  simp_rw [coupling_orbit c a b _ h]
  rw [Harmonics.integral_value _ _ _ _ _ hω, ← (show (coefficients c a b u v).mean =
    tuning b * coupling c axis u v from rfl), add_sub_cancel_left, abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg ω)
  exact (abs_sub _ _).trans (by
    unfold remainderBound
    linarith [(coefficients c a b u v).primitive_bound (ω * l + δ),
      (coefficients c a b u v).primitive_bound (ω * r + δ)])

/-! ## C. Locked polarization and spinor interaction energy -/

/-- The interaction integrated over one drive cycle starting at zero and any initial phase.
Here `ω > 0` gives a forward period of length `2π/ω`. -/
lemma integral_period (c a b ω δ : ℝ) (h : a ^ 2 + b ^ 2 = 1) (hω : ω ≠ 0)
    (u v : Cartesian) :
    ∫ t in 0..(2 * π / ω), coupling c (orbit a b (ω * t + δ)) u v =
      (2 * π / ω) * (tuning b * coupling c axis u v) := by
  simp_rw [coupling_orbit c a b _ h]
  rw [Harmonics.integral_value _ _ _ _ _ hω]
  have hphase : ω * (2 * π / ω) + δ = δ + 2 * π := by field_simp; ring
  simp [hphase, Harmonics.primitive_period, coefficients]

/-- A prepared unit spin tilted along the effective field has zero cycle-integrated dipolar
coupling in every probe direction when the transverse drive squared equals twice the
squared detuning. The two conclusions concern the very same laboratory-frame spin orbit. -/
lemma locked_magic_angle (p z ω δ d : ℝ) (hd : 0 < d) (hω : ω ≠ 0)
    (hn : d ^ 2 = p ^ 2 + (z - ω) ^ 2) (hm : p ^ 2 = 2 * (z - ω) ^ 2) :
    let s := fun t => orbit (p / d) ((z - ω) / d) (ω * t + δ)
    (∀ t, s t ⬝ᵥ s t = 1 ∧ HasDerivAt s (crossProduct (orbit p z (ω * t + δ)) (s t)) t) ∧
      ∀ (c : ℝ) (n : Cartesian), n ⬝ᵥ n = 1 →
        ∫ t in 0..(2 * π / ω), coupling c n (s t) (s t) = 0 := by
  have hunit : (p / d) ^ 2 + ((z - ω) / d) ^ 2 = 1 := by field_simp; linarith
  have hzero : tuning ((z - ω) / d) = 0 := by unfold tuning; field_simp; linarith
  refine ⟨fun t => ⟨(orbit_norm_sq ..).trans hunit, locked_precession _ _ _ _ _ _ _ (by ring)⟩, ?_⟩
  intro c n hn'
  dsimp only
  simp_rw [fun t => coupling_exchange c hn' ((orbit_norm_sq _ _ (ω * t + δ)).trans hunit)]
  rw [integral_period _ _ _ _ _ hunit hω, hzero, zero_mul, mul_zero]

/-- Dipolar bond in a frame rotating about the third axis. The weight contains the coupling
and the radial factor. The angle at the start can differ for each pair of sites. -/
structure Bond where
  /-- Signed radial weight. -/
  weight : ℝ
  /-- Transverse direction cosine. -/
  transverse : ℝ
  /-- Axial direction cosine. -/
  axial : ℝ
  /-- Initial azimuth. -/
  azimuth : ℝ
  /-- The separation direction is normalized. -/
  unit : transverse ^ 2 + axial ^ 2 = 1

/-- Instantaneous bond tensor after a frame rotation through `φ`. -/
def Bond.kernel (b : Bond) (φ : ℝ) :=
  tensor b.weight (orbit b.transverse b.axial (φ + b.azimuth))

/-- Secular interaction of the bond with the full spin density. -/
def Bond.secular (b : Bond) := tuning b.axial • tensor b.weight axis

private lemma Bond.continuous_coupling (b : Bond) (ω : ℝ) (u v : Cartesian) :
    Continuous (fun t => u ⬝ᵥ (b.kernel (ω * t) *ᵥ v)) := by
  change Continuous (fun t => coupling _ (orbit _ _ _) _ _)
  simp_rw [coupling_orbit _ _ _ _ b.unit]
  unfold Harmonics.value
  fun_prop

/-- The energy of any fixed spin density on a finite grid averages to the secular energy.
Spin densities may vary arbitrarily from site to site, including those obtained by evaluating
`DipolarSpinor.spinDensity` on a spin-1 order parameter. -/
lemma spinor_energy_period {ι : Type*} [Fintype ι] (b : ι → ι → Bond) (S : ι → Cartesian)
    (ω : ℝ) (hω : ω ≠ 0) :
    ∫ t in 0..(2 * π / ω),
      DipolarSpinor.interactionEnergy (fun x y => (b x y).kernel (ω * t)) S =
        (2 * π / ω) * DipolarSpinor.interactionEnergy (fun x y => (b x y).secular) S := by
  simp only [DipolarSpinor.interactionEnergy, DipolarSpinor.pairing, DipolarSpinor.convolve,
    dotProduct_sum, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_finsetSum (by
    intro x _
    exact (continuous_finsetSum _ fun y _ =>
      (b x y).continuous_coupling ω (S x) (S y)).intervalIntegrable _ _)]
  have hsum (x : ι) := intervalIntegral.integral_finsetSum (a := 0) (b := 2 * π / ω)
    (μ := MeasureTheory.volume) (s := Finset.univ) (fun y _ =>
      ((b x y).continuous_coupling ω (S x) (S y)).intervalIntegrable _ _)
  have hbond (x y : ι) : (∫ t in 0..(2 * π / ω), S x ⬝ᵥ ((b x y).kernel (ω * t) *ᵥ S y)) =
      (2 * π / ω) * (S x ⬝ᵥ ((b x y).secular *ᵥ S y)) := by
    simpa only [Bond.secular, smul_mulVec, dotProduct_smul, smul_eq_mul, coupling, Bond.kernel]
      using integral_period _ _ _ ω (b x y).azimuth (b x y).unit hω (S x) (S y)
  simp_rw [hsum, hbond, ← Finset.mul_sum]
  ring

end ColdAtoms.DipolarRotatingField
