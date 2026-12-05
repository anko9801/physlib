/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Thomas–Fermi condensate in rigid rotation

A rapidly stirred condensate fills with a dense vortex lattice and rotates on average like a
rigid body. In the Thomas–Fermi limit its density, radius, angular momentum and vortex number
follow in closed form.

## i. Overview

Take a two-dimensional condensate (`ħ = m = 1`) in an isotropic trap of frequency `ω`, rotating
rigidly at `Ω` with `Ω² < ω²`, with contact coupling `g > 0`. Coarse-grained over the vortex
lattice the velocity is `v = Ω × r`, so in the rotating frame the fluid is at rest and the
Thomas–Fermi balance reads `μ = (ω² - Ω²) r² / 2 + g n`. Writing `c = ω² - Ω²`:

* the density is the inverted parabola `n(r) = (μ - c r² / 2) / g` on the disc of radius
  `R² = 2μ / c`, which grows without bound as `Ω → ω` (centrifugal flattening);
* the atom number is `N = π μ R² / (2g)`, hence `μ = √(g c N / π)`;
* the mean square radius is `⟨r²⟩ = R² / 3`;
* the angular momentum per atom of the rigid flow is `L / N = Ω ⟨r²⟩ = Ω R² / 3`;
* the vortex lattice has Feynman areal density `Ω / π`, so the disc holds `N_v = Ω R²` vortices,
  and `L / N = N_v / 3`: each vortex carries on average one third of a quantum per atom.

The radial integrals are evaluated by the fundamental theorem of calculus.

## ii. Key results

- `radius_sq` and `density_radius` : the edge of the cloud.
- `atomNumber_eq` and `chemicalPotential_eq` : `N = π μ R² / (2g)`, `μ = √(g c N / π)`.
- `secondMoment_eq` : `⟨r²⟩ = R² / 3`.
- `angularMomentum_eq` and `angularMomentum_eq_vortexNumber` : `L / N = Ω R² / 3 = N_v / 3`.
- `radius_sq_strictMono` : at fixed `N` the radius grows strictly with `Ω²`.

## iii. Table of contents

- A. The rigid-rotation profile
- B. Radial moments
- C. Angular momentum and the vortex lattice

## iv. References

- A. L. Fetter, *Rotating trapped Bose–Einstein condensates*, Rev. Mod. Phys. 81 (2009), 647,
  Section IV.A. https://doi.org/10.1103/RevModPhys.81.647
- R. P. Feynman, *Application of quantum mechanics to liquid helium*, Prog. Low Temp. Phys. 1
  (1955), 17–53.
-/

@[expose] public noncomputable section

namespace ColdAtoms.RotatingThomasFermi

open Real intervalIntegral

/-- A rigidly rotating Thomas–Fermi condensate: trap frequency `ω`, rotation `Ω` with
`Ω² < ω²`, coupling `g > 0`, chemical potential `μ > 0`. -/
structure Cloud where
  /-- The trap frequency. -/
  ω : ℝ
  /-- The rotation frequency. -/
  Ω : ℝ
  /-- The contact coupling. -/
  g : ℝ
  /-- The chemical potential. -/
  μ : ℝ
  sub_pos : Ω ^ 2 < ω ^ 2
  g_pos : 0 < g
  μ_pos : 0 < μ

namespace Cloud

variable (C : Cloud)

/-! ## A. The rigid-rotation profile -/

/-- The centrifugally weakened trap curvature `c = ω² - Ω²`. -/
def curvature : ℝ := C.ω ^ 2 - C.Ω ^ 2

lemma curvature_pos : 0 < C.curvature := by unfold curvature; linarith [C.sub_pos]

/-- The Thomas–Fermi density `(μ - c r² / 2) / g`. -/
def density (r : ℝ) : ℝ := (C.μ - C.curvature * r ^ 2 / 2) / C.g

/-- The squared Thomas–Fermi radius `R² = 2μ / c`. -/
def radiusSq : ℝ := 2 * C.μ / C.curvature

lemma radiusSq_pos : 0 < C.radiusSq := div_pos (by linarith [C.μ_pos]) C.curvature_pos

/-- The Thomas–Fermi radius. -/
def radius : ℝ := √C.radiusSq

lemma radius_sq : C.radius ^ 2 = C.radiusSq := sq_sqrt C.radiusSq_pos.le

lemma radius_pos : 0 < C.radius := sqrt_pos.2 C.radiusSq_pos

/-- **Thomas–Fermi balance.** In the rotating frame the trap, the centrifugal potential and the
mean field add up to the chemical potential. -/
lemma balance (r : ℝ) :
    C.ω ^ 2 * r ^ 2 / 2 - C.Ω ^ 2 * r ^ 2 / 2 + C.g * C.density r = C.μ := by
  unfold density curvature
  field_simp [C.g_pos.ne']
  ring

/-- The density vanishes exactly at the edge `r = R`. -/
lemma density_radius : C.density C.radius = 0 := by
  unfold density
  rw [C.radius_sq, radiusSq]
  field_simp [C.curvature_pos.ne']
  ring

/-- The density is positive inside the cloud. -/
lemma density_pos {r : ℝ} (hr : |r| < C.radius) : 0 < C.density r := by
  unfold density
  apply div_pos _ C.g_pos
  have h0 : r ^ 2 < C.radius ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hr (abs_nonneg r) two_ne_zero
  rw [C.radius_sq, radiusSq] at h0
  have := C.curvature_pos
  rw [lt_div_iff₀ this] at h0
  linarith

/-! ## B. Radial moments -/

private lemma integral_poly (a b R : ℝ) :
    ∫ r in (0 : ℝ)..R, (a * r + b * r ^ 3) = a * R ^ 2 / 2 + b * R ^ 4 / 4 := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt (fun r : ℝ => a * r ^ 2 / 2 + b * r ^ 4 / 4) (a * x + b * x ^ 3) x := by
    intro x _
    have := ((HasDerivAt.const_mul a (hasDerivAt_pow 2 x)).div_const 2).add
      ((HasDerivAt.const_mul b (hasDerivAt_pow 4 x)).div_const 4)
    convert this using 1; push_cast; ring
  have hc : Continuous fun r : ℝ => a * r + b * r ^ 3 := by fun_prop
  rw [integral_eq_sub_of_hasDerivAt h (hc.intervalIntegrable _ _)]
  ring

private lemma integral_poly' (a b R : ℝ) :
    ∫ r in (0 : ℝ)..R, (a * r ^ 3 + b * r ^ 5) = a * R ^ 4 / 4 + b * R ^ 6 / 6 := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt (fun r : ℝ => a * r ^ 4 / 4 + b * r ^ 6 / 6) (a * x ^ 3 + b * x ^ 5) x := by
    intro x _
    have := ((HasDerivAt.const_mul a (hasDerivAt_pow 4 x)).div_const 4).add
      ((HasDerivAt.const_mul b (hasDerivAt_pow 6 x)).div_const 6)
    convert this using 1; push_cast; ring
  have hc : Continuous fun r : ℝ => a * r ^ 3 + b * r ^ 5 := by fun_prop
  rw [integral_eq_sub_of_hasDerivAt h (hc.intervalIntegrable _ _)]
  ring

/-- The atom number `N = ∫₀^R 2π r n(r) dr`. -/
def atomNumber : ℝ := ∫ r in (0 : ℝ)..C.radius, 2 * π * r * C.density r

/-- The second moment `∫₀^R 2π r³ n(r) dr = N ⟨r²⟩`. -/
def secondMoment : ℝ := ∫ r in (0 : ℝ)..C.radius, 2 * π * r ^ 3 * C.density r

/-- **Atom number.** `N = π μ R² / (2g)`. -/
lemma atomNumber_eq : C.atomNumber = π * C.μ * C.radiusSq / (2 * C.g) := by
  have e : (fun r => 2 * π * r * C.density r) = fun r =>
      (2 * π * C.μ / C.g) * r + (-(π * C.curvature / C.g)) * r ^ 3 := by
    ext r; unfold density; field_simp [C.g_pos.ne']; ring
  rw [atomNumber, e, integral_poly, show C.radius ^ 4 = C.radius ^ 2 * C.radius ^ 2 by ring,
    C.radius_sq, radiusSq]
  field_simp [C.g_pos.ne', C.curvature_pos.ne']
  ring

lemma atomNumber_pos : 0 < C.atomNumber := by
  rw [atomNumber_eq]
  have := C.radiusSq_pos; have := C.μ_pos; have := C.g_pos
  positivity

/-- **Chemical potential.** `μ = √(g c N / π)`. -/
lemma chemicalPotential_eq : C.μ = √(C.g * C.curvature * C.atomNumber / π) := by
  rw [atomNumber_eq, radiusSq]
  have hμ := C.μ_pos
  have hc := C.curvature_pos.ne'
  have hg := C.g_pos.ne'
  rw [show C.g * C.curvature * (π * C.μ * (2 * C.μ / C.curvature) / (2 * C.g)) / π = C.μ ^ 2 by
    field_simp, sqrt_sq hμ.le]

/-- **Second moment.** `∫ 2π r³ n = π μ R⁴ / (6g)`. -/
lemma secondMoment_eq : C.secondMoment = π * C.μ * C.radiusSq ^ 2 / (6 * C.g) := by
  have e : (fun r => 2 * π * r ^ 3 * C.density r) = fun r =>
      (2 * π * C.μ / C.g) * r ^ 3 + (-(π * C.curvature / C.g)) * r ^ 5 := by
    ext r; unfold density; field_simp [C.g_pos.ne']; ring
  rw [secondMoment, e, integral_poly',
    show C.radius ^ 4 = (C.radius ^ 2) ^ 2 by ring,
    show C.radius ^ 6 = (C.radius ^ 2) ^ 3 by ring, C.radius_sq]
  unfold radiusSq
  field_simp [C.g_pos.ne', C.curvature_pos.ne']
  ring

/-- **Mean square radius.** `⟨r²⟩ = R² / 3`. -/
lemma meanSquareRadius : C.secondMoment / C.atomNumber = C.radiusSq / 3 := by
  rw [secondMoment_eq, atomNumber_eq]
  have := C.radiusSq_pos.ne'; have := C.μ_pos.ne'; have := C.g_pos.ne'
  field_simp
  ring

/-! ## C. Angular momentum and the vortex lattice -/

/-- The angular momentum of the rigid flow `v = Ω × r`: `L = ∫ n Ω r² d²r = Ω ∫ 2π r³ n`. -/
def angularMomentum : ℝ := C.Ω * C.secondMoment

/-- **Angular momentum per atom.** `L / N = Ω R² / 3`. -/
lemma angularMomentum_eq : C.angularMomentum / C.atomNumber = C.Ω * C.radiusSq / 3 := by
  rw [angularMomentum, mul_div_assoc, meanSquareRadius]; ring

/-- The number of vortices `N_v = (Ω / π) · π R² = Ω R²` at Feynman's areal density. -/
def vortexNumber : ℝ := C.Ω / π * (π * C.radiusSq)

lemma vortexNumber_eq : C.vortexNumber = C.Ω * C.radiusSq := by
  unfold vortexNumber; field_simp

/-- **One third of a quantum per vortex.** `L / N = N_v / 3`. -/
lemma angularMomentum_eq_vortexNumber : C.angularMomentum / C.atomNumber = C.vortexNumber / 3 := by
  rw [angularMomentum_eq, vortexNumber_eq]

/-- The squared radius at fixed atom number `N`: `R² = 2 √(g N / (π c)) `, written as
`R⁴ = 4 g N / (π c)`. -/
lemma radiusSq_sq : C.radiusSq ^ 2 = 4 * C.g * C.atomNumber / (π * C.curvature) := by
  rw [atomNumber_eq]
  unfold radiusSq
  have := C.curvature_pos.ne'; have := C.g_pos.ne'
  field_simp
  ring

/-- **Centrifugal swelling.** At fixed atom number, coupling and trap, faster rotation gives a
strictly larger cloud. -/
lemma radius_sq_strictMono (C₁ C₂ : Cloud) (hω : C₁.ω = C₂.ω) (hg : C₁.g = C₂.g)
    (hN : C₁.atomNumber = C₂.atomNumber) (hΩ : C₁.Ω ^ 2 < C₂.Ω ^ 2) :
    C₁.radiusSq < C₂.radiusSq := by
  have h₁ := C₁.radiusSq_sq
  have h₂ := C₂.radiusSq_sq
  have hc : C₂.curvature < C₁.curvature := by unfold curvature; rw [hω]; linarith
  have hlt : C₁.radiusSq ^ 2 < C₂.radiusSq ^ 2 := by
    rw [h₁, h₂, hg, hN]
    have := C₂.curvature_pos; have := C₂.atomNumber_pos; have := C₂.g_pos
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    exact mul_lt_mul_of_pos_left hc pi_pos
  exact (pow_lt_pow_iff_left₀ C₁.radiusSq_pos.le C₂.radiusSq_pos.le two_ne_zero).1 hlt

end Cloud

end ColdAtoms.RotatingThomasFermi
