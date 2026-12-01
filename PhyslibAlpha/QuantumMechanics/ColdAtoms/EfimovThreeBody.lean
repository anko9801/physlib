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
- `negative_iff_pairChannels` gives the coupled pair-channel operator for the full form.
- `negative_iff_faddeev` removes the stable diagonal blocks from the counting problem.
- `weakBoundEquiv` preserves the multiplicity of every fixed negative-energy weak bound state.

## iii. Table of contents

- A. Relative coordinates and pair interactions
- B. The shifted form domain
- C. Variational comparison
- D. Coupled pair channels

## iv. References

- A. V. Sobolev, *The Efimov effect. Discrete spectrum asymptotics*, Comm. Math.
  Phys. 156 (1993), 101–126. https://doi.org/10.1007/BF02096734
-/

@[expose] public noncomputable section

namespace ColdAtoms.EfimovThreeBody

open MeasureTheory Real BirmanSchwinger
open scoped FourierTransform BoundedContinuousFunction InnerProductSpace Ring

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
  exact (negative_iff_of_equiv (formEquiv hm hE)
    (shiftedForm_toPosition hm hE v) n).symm.trans
    (negative_iff_channel (factor hm hE v) n)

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

/-! ## D. Coupled pair channels -/

/-- Coordinates of the oriented pairs 12, 23 and 31 in the relative frame. -/
def pairVector (i : Fin 3) (x : Relative) : Vector :=
  ![coord 0 x - coord 1 x, coord 1 x, -coord 0 x] i

/-- Each lifted pair weight is a bounded multiplier on the full relative space. -/
lemma pair_bounded (v : Fin 3 → Vector →ᵇ ℝ) (i : Fin 3) :
    MemLp (fun x : Relative => (v i (pairVector i x) : ℂ)) ⊤ volume := by
  refine memLp_top_of_bound ?_ ‖v i‖ ?_
  · apply Continuous.aestronglyMeasurable
    apply Complex.continuous_ofReal.comp ((v i).continuous.comp ?_)
    fin_cases i
    · exact (continuous_coord 0).sub (continuous_coord 1)
    · exact continuous_coord 1
    · exact (continuous_coord 0).neg
  · exact .of_forall fun x => by simpa only [Complex.norm_real] using (v i).norm_coe_le_norm _

/-- Multiplication by the potential weight of one pair, with its spectator retained. -/
def pairMultiplier (v : Fin 3 → Vector →ᵇ ℝ) (i : Fin 3) : H →L[ℂ] H :=
  L2.scalarMultiplier (pair_bounded v i)

/-- Direct sum of the three relative-motion Hilbert spaces. -/
abbrev Channels := PiLp 2 (fun _ : Fin 3 => H)

private lemma adjoint_pair_column {G K : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} [Fintype ι] (F : ι → G →L[ℂ] K) (A : G →L[ℂ] PiLp 2 (fun _ : ι => K))
    (hA : ∀ x i, (A x) i = F i x) (y : PiLp 2 (fun _ : ι => K)) :
    A.adjoint y = ∑ j, (F j).adjoint (y j) := by
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, inner_sum]
  simp_rw [hA, ContinuousLinearMap.adjoint_inner_right]

/-- Map from a kinetic form coordinate to its three weighted pair components. -/
def channelFactor {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E)
    (v : Fin 3 → Vector →ᵇ ℝ) : H →L[ℂ] Channels :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun i => pairMultiplier v i ∘L toPosition hm hE)

lemma channelFactor_apply {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E)
    (v : Fin 3 → Vector →ᵇ ℝ) (x : H) (i : Fin 3) :
    channelFactor hm hE v x i = pairMultiplier v i (toPosition hm hE x) := rfl

private lemma norm_pair_eq (v : Fin 3 → Vector →ᵇ ℝ) (u : H) :
    ‖L2.scalarMultiplier (boundedWeight v) u‖ ^ 2 = ∑ i, ‖pairMultiplier v i u‖ ^ 2 := by
  simp_rw [L2.norm_sq_eq_integral]
  rw [← integral_finsetSum _ (fun i _ => (Lp.memLp (pairMultiplier v i u)).norm.integrable_sq)]
  apply integral_congr_ae
  have hp := ae_all_iff.mpr (fun i => L2.scalarMultiplier_apply_ae (pair_bounded v i) u)
  filter_upwards [L2.scalarMultiplier_apply_ae (boundedWeight v) u, hp] with x hx hi
  change ‖L2.scalarMultiplier (boundedWeight v) u x‖ ^ 2 = _
  rw [hx]
  simp_rw [pairMultiplier, hi]
  simp only [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Finset.sum_mul]
  rw [weight, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  rfl

/-- Summing the squared pair-channel norms recovers the full potential form. -/
lemma channel_norm_sq {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E)
    (v : Fin 3 → Vector →ᵇ ℝ) (f : H) :
    ‖factor hm hE v f‖ ^ 2 = ‖channelFactor hm hE v f‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact norm_pair_eq v (toPosition hm hE f)

/-- Amplitudes emitted by all three channels feed each incoming channel through the same
free resolvent. This describes both the diagonal two-body blocks and the inter-pair couplings. -/
lemma channel_product_apply {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E)
    (v : Fin 3 → Vector →ᵇ ℝ) (y : Channels) (i : Fin 3) :
    let A := channelFactor hm hE v
    let F := fun j => pairMultiplier v j ∘L toPosition hm hE
    (A (A.adjoint y)) i = ∑ j, F i ((F j).adjoint (y j)) := by
  intro A F
  have he := adjoint_pair_column F A (channelFactor_apply hm hE v) y
  exact (congrArg (F i) he).trans (map_sum (F i) _ _)

/-- For every trial dimension the actual three-body negative-space problem is equivalent
to a block operator on three coupled, infinite-dimensional pair channels. -/
lemma negative_iff_pairChannels {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E)
    (v : Fin 3 → Vector →ᵇ ℝ) (n : ℕ) :
    HasNegativeSpace (fun u : formDomain hm hE => shiftedForm m E v u) n ↔
      HasNegativeSpace (fun y : Channels => ‖y‖ ^ 2 -
        (inner ℂ y (channelFactor hm hE v ((channelFactor hm hE v).adjoint y))).re) n := by
  rw [negative_iff_birmanSchwinger, ← negative_iff_channel, ← negative_iff_channel]
  simp_rw [channel_norm_sq hm hE v]

/-- The full weak bound-state space, with its multiplicity, in the coupled pair
coordinates. For stable pairs the channel eigenvectors solve the Faddeev equations. -/
def weakBoundChannelEquiv {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E)
    (v : Fin 3 → Vector →ᵇ ℝ) : weakBoundStates hm hE v ≃ₗ[ℂ]
      Module.End.eigenspace ((channelFactor hm hE v) ∘L (channelFactor hm hE v).adjoint).toLinearMap
        1 := by
  let A := factor hm hE v
  let B := channelFactor hm hE v
  have he : (A.adjoint ∘L A).toLinearMap = (B.adjoint ∘L B).toLinearMap := by
    apply (ext_inner_map ..).mp
    intro x
    change inner ℂ (A.adjoint (A x)) x = inner ℂ (B.adjoint (B x)) x
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    exact_mod_cast channel_norm_sq hm hE v x
  apply weakSpaceEquiv (formEquiv hm hE) B _
  intro f
  rw [form_null_iff]
  exact (congrArg (· = f) (DFunLike.congr_fun he f)).to_iff

/-- Stability of one pair with a free spectator. The unshifted kinetic form dominates
its attractive interaction on every finite-energy relative wave. -/
def PairStable (m : Fin 3 → ℝ) (v : Fin 3 → Vector →ᵇ ℝ) (i : Fin 3) : Prop :=
  ∀ u : H, Integrable (fun p => kinetic m p * ‖(𝓕 u : H) p‖ ^ 2) →
    ‖pairMultiplier v i u‖ ^ 2 ≤ ∫ p, kinetic m p * ‖(𝓕 u : H) p‖ ^ 2

private lemma split_kinetic {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E)
    (f : H) :
    let u := toPosition hm hE f
    Integrable (fun p => kinetic m p * ‖(𝓕 u : H) p‖ ^ 2) ∧
      (∫ p, kinetic m p * ‖(𝓕 u : H) p‖ ^ 2) + E * ‖u‖ ^ 2 = ‖f‖ ^ 2 := by
  intro u
  let g := (𝓕 u : H)
  have he : (fun p => kinetic m p * ‖g p‖ ^ 2) =ᵐ[volume]
      fun p => ‖f p‖ ^ 2 - E * ‖g p‖ ^ 2 := by
    filter_upwards [weighted_fourier hm hE f] with p hp
    change (energyWeight m E p : ℂ) * g p = f p at hp
    rw [← hp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, energyWeight,
      Real.sq_sqrt (add_nonneg (kinetic_nonneg hm _) hE.le)]
    ring
  have hf := (Lp.memLp f).norm.integrable_sq
  have hg := (Lp.memLp g).norm.integrable_sq
  refine ⟨(hf.sub (hg.const_mul E)).congr he.symm, ?_⟩
  change (∫ p, kinetic m p * ‖g p‖ ^ 2) + _ = _
  rw [integral_congr_ae he, integral_sub hf (hg.const_mul E), integral_const_mul,
    ← L2.norm_sq_eq_integral f, ← L2.norm_sq_eq_integral g]
  have hn : ‖g‖ = ‖u‖ := (Lp.fourierTransformₗᵢ Relative ℂ).norm_map u
  rw [hn]
  ring

/-- At each strictly negative energy a stable pair has a strictly contractive
Birman–Schwinger factor, including all spectator momenta. -/
lemma norm_pairFactor_lt_one {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E)
    {v : Fin 3 → Vector →ᵇ ℝ} {i : Fin 3} (hs : PairStable m v i) :
    ‖pairMultiplier v i ∘L toPosition hm hE‖ < 1 := by
  let M := ‖pairMultiplier v i‖
  let c := M ^ 2 / (M ^ 2 + E)
  have hden := add_pos_of_nonneg_of_pos (sq_nonneg M) hE
  have hc : 0 ≤ c := div_nonneg (sq_nonneg _) hden.le
  have hc' : c < 1 := (div_lt_one hden).mpr (by linarith)
  apply lt_of_le_of_lt (b := √c) _ (by simpa using Real.sqrt_lt_sqrt hc hc')
  apply ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg c)
  intro f
  let u := toPosition hm hE f
  have hsplit := split_kinetic hm hE f
  have h₁ := (hs u hsplit.1).trans_eq (eq_sub_of_add_eq hsplit.2)
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) ((pairMultiplier v i).le_opNorm u) 2
  change ‖pairMultiplier v i u‖ ≤ √c * ‖f‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hc]
  change _ ≤ M ^ 2 / (M ^ 2 + E) * ‖f‖ ^ 2
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  rw [mul_pow] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg M)
  have h₄ := mul_le_mul_of_nonneg_left h₂ hE.le
  change E * _ ≤ E * (M ^ 2 * ‖u‖ ^ 2) at h₄
  nlinarith only [h₃, h₄]

/-- The negative-energy diagonal block is invertible below each stable pair threshold. -/
lemma pairGap_isUnit {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E)
    {v : Fin 3 → Vector →ᵇ ℝ} {i : Fin 3} (hs : PairStable m v i) :
    let F := pairMultiplier v i ∘L toPosition hm hE
    IsUnit (1 - F * F.adjoint) := by
  intro F
  exact gap_isUnit F (norm_pairFactor_lt_one hm hE hs)

/-- Exact Faddeev equations at a negative energy. Removing each stable diagonal block
leaves only transfers between distinct pairs, on the full six-dimensional channels. -/
lemma channel_fixed_iff_faddeev {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E)
    {v : Fin 3 → Vector →ᵇ ℝ} (hs : ∀ i, PairStable m v i) (y : Channels) :
    let A := channelFactor hm hE v
    let F := fun i => pairMultiplier v i ∘L toPosition hm hE
    A (A.adjoint y) = y ↔ ∀ i,
      y i = (1 - F i * (F i).adjoint)⁻¹ʳ
        (∑ j ∈ Finset.univ.erase i, F i ((F j).adjoint (y j))) := by
  intro A F
  have eqn (i) : (A (A.adjoint y)) i = y i ↔
      (1 - F i * (F i).adjoint) (y i) =
        ∑ j ∈ Finset.univ.erase i, F i ((F j).adjoint (y j)) := by
    let t := fun j => F i ((F j).adjoint (y j))
    have he : (A (A.adjoint y)) i = (∑ j ∈ Finset.univ.erase i, t j) + t i :=
      (channel_product_apply hm hE v y i).trans (Finset.sum_erase_add _ t (Finset.mem_univ i)).symm
    change _ ↔ y i - t i = ∑ j ∈ Finset.univ.erase i, t j
    rw [he, sub_eq_iff_eq_add]
    exact eq_comm
  have inv_eq (G : H →L[ℂ] H) (hG : IsUnit G) (x z : H) : G x = z ↔ x = G⁻¹ʳ z := by
    constructor
    · rintro rfl
      exact (DFunLike.congr_fun (Ring.inverse_mul_cancel G hG) x).symm
    · rintro rfl
      exact DFunLike.congr_fun (Ring.mul_inverse_cancel G hG) z
  constructor
  · intro h i
    apply (inv_eq _ (pairGap_isUnit hm hE (hs i)) ..).mp
    exact (eqn i).mp (congrArg (fun z : Channels => z i) h)
  · intro h
    exact PiLp.ext fun i => (eqn i).mpr ((inv_eq _ (pairGap_isUnit hm hE (hs i)) ..).mpr (h i))

/-- After absorbing the stable single-pair gaps, the variational count is determined
by transfers between distinct pairs. The criterion holds for every trial dimension. -/
lemma negative_iff_faddeev {m : Fin 3 → ℝ} (hm : ∀ j, 0 < m j) {E : ℝ} (hE : 0 < E)
    {v : Fin 3 → Vector →ᵇ ℝ} (hs : ∀ i, PairStable m v i) (n : ℕ) :
    let F := fun i => pairMultiplier v i ∘L toPosition hm hE
    let S := fun i => gapChart (F i) (norm_pairFactor_lt_one hm hE (hs i))
    HasNegativeSpace (fun u : formDomain hm hE => shiftedForm m E v u) n ↔
      HasNegativeSpace (fun y : Channels => ‖y‖ ^ 2 -
        ∑ i, (inner ℂ ((S i).symm (y i)) (∑ j ∈ Finset.univ.erase i,
          F i ((F j).adjoint ((S j).symm (y j))))).re) n := by
  intro F S
  exact (negative_iff_pairChannels hm hE v n).trans
    (negative_iff_offDiagonal F (fun i => norm_pairFactor_lt_one hm hE (hs i))
      ((channelFactor hm hE v) ∘L (channelFactor hm hE v).adjoint)
      (channel_product_apply hm hE v) n)

end ColdAtoms.EfimovThreeBody
