/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.Mathematics.Analysis.BirmanSchwinger
public import PhyslibAlpha.Mathematics.MeasureTheory.PhaseEvolution
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Variational reduction for three attractive pair potentials

The relative Hamiltonian has a six-dimensional configuration space after separating translations.

## i. Overview

Use relative positions `r₁-r₃` and `r₂-r₃`. Their conjugate momenta give the three
particle momenta `p, q, -p-q` in the zero total momentum fiber. The pair interactions
are minus the squares of bounded continuous real weights. The negative-energy shift
makes the inverse square root of the free kinetic operator a bounded Fourier multiplier.

## ii. Key results

- `mem_formDomain` identifies the range of the free smoothing operator by a Fourier weight.
- `negative_iff_birmanSchwinger` compares variational counts on the relative form domain.
- `weakBoundEquiv` preserves the multiplicity of every fixed negative-energy weak bound state.

## iii. Table of contents

- A. Relative coordinates and pair interactions
- B. The shifted form domain
- C. Variational comparison

## iv. References

- A. V. Sobolev, *The Efimov effect. Discrete spectrum asymptotics*, Comm. Math.
  Phys. 156 (1993), 101–126. https://doi.org/10.1007/BF02096734
-/

@[expose] public noncomputable section

namespace ColdAtoms.EfimovThreeBody

open MeasureTheory Real BirmanSchwinger
open scoped FourierTransform BoundedContinuousFunction InnerProductSpace

/-- Two relative three-dimensional coordinates in a single Euclidean space. -/
abbrev Relative := EuclideanSpace ℝ (Fin 2 × Fin 3)

/-- Physical position or momentum of one relative coordinate. -/
abbrev Vector := EuclideanSpace ℝ (Fin 3)

/-- The Hilbert space of relative motion. -/
abbrev H := Lp ℂ 2 (volume : Measure Relative)

/-! ## A. Relative coordinates and pair interactions -/

/-- Extract one three-vector from the pair of relative coordinates. -/
def coord (i : Fin 2) (x : Relative) : Vector := WithLp.toLp 2 (fun j => x (i,j))

@[fun_prop] lemma continuous_coord (i : Fin 2) : Continuous (coord i) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => PiLp.continuous_apply 2 _ (i,j))

/-- Free kinetic energy symbol in Fourier cycles-per-length coordinates. -/
def kinetic (m : Fin 3 → ℝ) (p : Relative) : ℝ :=
  (2 * π) ^ 2 * (‖coord 0 p‖ ^ 2 / (2 * m 0) + ‖coord 1 p‖ ^ 2 / (2 * m 1) +
    ‖coord 0 p + coord 1 p‖ ^ 2 / (2 * m 2))

private lemma kinetic_nonneg {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) (p : Relative) :
    0 ≤ kinetic m p := by
  unfold kinetic
  have := hm 0
  have := hm 1
  have := hm 2
  positivity

private lemma continuous_kinetic (m : Fin 3 → ℝ) : Continuous (kinetic m) := by
  unfold kinetic
  fun_prop (disch := exact continuous_coord _)

/-- Square root of minus the total potential of pairs 12, 23 and 31. -/
def weight (v : Fin 3 → Vector →ᵇ ℝ) (x : Relative) : ℝ :=
  √(v 0 (coord 0 x - coord 1 x) ^ 2 + v 1 (coord 1 x) ^ 2 + v 2 (-coord 0 x) ^ 2)

/-- The pair weights define a bounded position multiplier. -/
lemma boundedWeight (v : Fin 3 → Vector →ᵇ ℝ) :
    MemLp (fun x => (weight v x : ℂ)) ⊤ (volume : Measure Relative) := by
  refine memLp_top_of_bound ?_ (√(‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2)) ?_
  · apply Continuous.aestronglyMeasurable
    unfold weight
    fun_prop (disch := exact continuous_coord _)
  · apply Filter.Eventually.of_forall
    intro x
    simp only [Complex.norm_real, Real.norm_eq_abs, weight, abs_of_nonneg (sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    have hb (i : Fin 3) (z : Vector) : v i z ^ 2 ≤ ‖v i‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) ((v i).norm_coe_le_norm z) 2
    exact add_le_add (add_le_add (hb 0 _) (hb 1 _)) (hb 2 _)

/-! ## B. The shifted form domain -/

/-- Square root of the kinetic energy shifted by a positive binding energy. -/
def energyWeight (m : Fin 3 → ℝ) (E : ℝ) (p : Relative) : ℝ := √(kinetic m p + E)

private lemma weight_pos {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E)
    (p : Relative) : 0 < energyWeight m E p :=
  sqrt_pos.mpr (add_pos_of_nonneg_of_pos (kinetic_nonneg hm _) hE)

/-- At negative energy the reciprocal kinetic weight is essentially bounded. -/
lemma boundedInverse {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E) :
    MemLp (fun p => (energyWeight m E p : ℂ)⁻¹) ⊤ (volume : Measure Relative) := by
  apply memLp_top_of_bound (C := (√E)⁻¹)
  · apply Measurable.aestronglyMeasurable
    exact (Complex.continuous_ofReal.comp
      (continuous_sqrt.comp ((continuous_kinetic m).add continuous_const))).measurable.inv
  · refine Filter.Eventually.of_forall fun p => ?_
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (weight_pos hm hE _).le]
    apply inv_anti₀ (sqrt_pos.mpr hE)
    exact sqrt_le_sqrt (le_add_of_nonneg_left (kinetic_nonneg hm _))

/-- Inverse Fourier transform after dividing by the shifted kinetic weight.
Its argument is in momentum space and its value is in position space. -/
def toPosition {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E) : H →L[ℂ] H :=
  (Lp.fourierTransformₗᵢ Relative ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    L2.scalarMultiplier (boundedInverse hm hE)

private lemma fourier_toPosition {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E)
    (f : H) : ⇑(𝓕 (toPosition hm hE f) : H) =ᵐ[volume]
      fun p => (energyWeight m E p : ℂ)⁻¹ * f p := by
  change ⇑((Lp.fourierTransformₗᵢ Relative ℂ) ((Lp.fourierTransformₗᵢ Relative ℂ).symm _)) =ᵐ[_] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact L2.scalarMultiplier_apply_ae _ _

private lemma weighted_fourier {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E)
    (f : H) : (fun p => (energyWeight m E p : ℂ) * (𝓕 (toPosition hm hE f) : H) p)
      =ᵐ[volume] ⇑f := by
  filter_upwards [fourier_toPosition hm hE f] with p hp
  simp [hp, (weight_pos hm hE p).ne']

/-- Domain of the shifted three-body kinetic form in position space. -/
abbrev formDomain {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E) : Submodule ℂ H :=
  (toPosition hm hE).toLinearMap.range

/-- Membership in the form domain is precisely weighted Fourier square integrability. -/
lemma mem_formDomain {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E) (u : H) :
    u ∈ formDomain hm hE ↔ MemLp (fun p => (energyWeight m E p : ℂ) * (𝓕 u : H) p) 2 volume := by
  constructor
  · rintro ⟨f, rfl⟩
    exact (memLp_congr_ae (weighted_fourier hm hE f)).mpr (Lp.memLp f)
  · intro hu
    let f := hu.toLp _
    refine ⟨f, (Lp.fourierTransformₗᵢ Relative ℂ).injective ?_⟩
    apply Lp.ext
    filter_upwards [fourier_toPosition hm hE f, hu.coeFn_toLp] with p hp hu'
    change (𝓕 (toPosition hm hE f) : H) p = (𝓕 u : H) p
    rw [hp, show f p = _ from hu']
    simp [(weight_pos hm hE p).ne']

lemma position_injective {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E) :
    Function.Injective (toPosition hm hE) := by
  intro f g he
  apply Lp.ext
  exact (weighted_fourier hm hE f).symm.trans (he ▸ weighted_fourier hm hE g)

/-- Exact coordinates on the form domain, using the weighted Fourier transform. -/
def formEquiv {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E) :
    H ≃ₗ[ℂ] formDomain hm hE :=
  LinearEquiv.ofInjective (toPosition hm hE).toLinearMap (position_injective hm hE)

/-! ## C. Variational comparison -/

/-- Shifted kinetic energy minus the three attractive pair energies. -/
def shiftedForm (m : Fin 3 → ℝ) (E : ℝ) (v : Fin 3 → Vector →ᵇ ℝ) (u : H) : ℝ :=
  (∫ p, ‖(energyWeight m E p : ℂ) * (𝓕 u : H) p‖ ^ 2) -
    ∫ x, ‖(weight v x : ℂ) * u x‖ ^ 2

/-- Pair weight after inverse free square-root propagation from momentum space. -/
def factor {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E)
    (v : Fin 3 → Vector →ᵇ ℝ) : H →L[ℂ] H :=
  L2.scalarMultiplier (boundedWeight v) ∘L toPosition hm hE

private lemma shiftedForm_toPosition {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E)
    (v : Fin 3 → Vector →ᵇ ℝ) (f : H) :
    shiftedForm m E v (toPosition hm hE f) = ‖f‖ ^ 2 - ‖factor hm hE v f‖ ^ 2 := by
  unfold shiftedForm
  rw [L2.norm_sq_eq_integral f, L2.norm_sq_eq_integral (factor hm hE v f)]
  congr 1
  · apply integral_congr_ae
    filter_upwards [weighted_fourier hm hE f] with p hp
    rw [hp]
  · apply integral_congr_ae
    filter_upwards [L2.scalarMultiplier_apply_ae (boundedWeight v) (toPosition hm hE f)] with p hp
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hp.symm

/-- For every strictly negative energy `-E` and each trial dimension, the number of
negative directions of the full relative form is tested by the Birman–Schwinger operator
above one. No truncation of the three-body Hilbert space is used. -/
lemma negative_iff_birmanSchwinger {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E)
    (v : Fin 3 → Vector →ᵇ ℝ) (n : ℕ) :
    HasNegativeSpace (fun u : formDomain hm hE => shiftedForm m E v u) n ↔
      HasNegativeSpace (fun y : H => ‖y‖ ^ 2 -
        (inner ℂ y (factor hm hE v ((factor hm hE v).adjoint y))).re) n := by
  let e := formEquiv hm hE
  refine Iff.trans ?_ (negative_iff_channel (factor hm hE v) n)
  constructor
  · rintro ⟨f, hf, hq⟩
    refine ⟨e.symm.toLinearMap.comp f, e.symm.injective.comp hf, fun u hu => ?_⟩
    change ‖e.symm (f u)‖ ^ 2 - ‖factor hm hE v (e.symm (f u))‖ ^ 2 < 0
    rw [← shiftedForm_toPosition]
    have he : toPosition hm hE (e.symm (f u)) = (f u : H) := congrArg Subtype.val
      (e.apply_symm_apply (f u))
    rw [he]
    exact hq u hu
  · rintro ⟨f, hf, hq⟩
    refine ⟨e.toLinearMap.comp f, e.injective.comp hf, fun u hu => ?_⟩
    exact (shiftedForm_toPosition hm hE v (f u)).trans_lt (hq u hu)

/-- Weak bound states at energy `-E`: the sesquilinear shifted kinetic and attractive
forms agree against every finite-energy test function. -/
def weakBoundStates {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E)
    (v : Fin 3 → Vector →ᵇ ℝ) : Submodule ℂ (formDomain hm hE) where
  carrier := {u | ∀ w : formDomain hm hE,
    inner ℂ ((formEquiv hm hE).symm w) ((formEquiv hm hE).symm u) =
      inner ℂ (L2.scalarMultiplier (boundedWeight v) (w : H))
        (L2.scalarMultiplier (boundedWeight v) (u : H))}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy w
    simp [map_add, inner_add_right, hx w, hy w]
  smul_mem' := by
    intro c x hx w
    simp [inner_smul_right, hx w]

lemma form_null_iff {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E)
    (v : Fin 3 → Vector →ᵇ ℝ) (f : H) : formEquiv hm hE f ∈ weakBoundStates hm hE v ↔
      (factor hm hE v).adjoint (factor hm hE v f) = f := by
  let e := formEquiv hm hE
  let A := factor hm hE v
  constructor
  · intro h
    apply ext_inner_left ℂ
    intro g
    rw [ContinuousLinearMap.adjoint_inner_right]
    have ht := h (e g)
    change inner ℂ (e.symm (e g)) (e.symm (e f)) = inner ℂ (A g) (A f) at ht
    simpa only [LinearEquiv.symm_apply_apply] using ht.symm
  · intro h w
    obtain ⟨g, rfl⟩ := e.surjective w
    change inner ℂ (e.symm (e g)) (e.symm (e f)) = inner ℂ (A g) (A f)
    rw [e.symm_apply_apply, e.symm_apply_apply, ← A.adjoint_inner_right, h]

/-- The Birman–Schwinger transform identifies the entire weak bound-state space with the
eigenspace at one, preserving multiplicity for every fixed strictly negative energy. -/
def weakBoundEquiv {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E)
    (v : Fin 3 → Vector →ᵇ ℝ) : weakBoundStates hm hE v ≃ₗ[ℂ]
      Module.End.eigenspace ((factor hm hE v) ∘L (factor hm hE v).adjoint).toLinearMap 1 := by
  exact weakSpaceEquiv (formEquiv hm hE) (factor hm hE v) (weakBoundStates hm hE v)
    (form_null_iff hm hE v)

end ColdAtoms.EfimovThreeBody
