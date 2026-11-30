/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarContinuity
public import PhyslibAlpha.Mathematics.Geometry.Sphere.Profile
public import Physlib.SpaceAndTime.Space.Integrals.NormPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Principal value of the three-dimensional dipolar interaction

## i. Overview

Spherical exclusion defines the physical dipolar field of a locally Hölder spin density.
The angular integral of each tensor entry vanishes. Subtracting the density at the observation
point inside a ball then leaves an absolutely integrable singularity of order `r^(α−3)`.

## ii. Key results

- `shell_mean` proves exact cancellation on spherical shells.
- `tendsto_principalValue` removes a spherical cutoff for locally Hölder densities.
- `tendsto_dipolarField` identifies the limit of the three-component spin convolution.
- `IsPrincipalValueSolutionAt.continuity` gives the local continuity equation with the bare field.

## iii. Table of contents

- A. Angular and radial cancellation
- B. Local regularity and the principal value
- C. The spinor field and its local continuity equation

## iv. References

- M. O. Borgh, J. Lovegrove and J. Ruostekoski, *Internal structure and stability of vortices in
  a dipolar spinor Bose–Einstein condensate*, Appendix A.
  https://eprints.soton.ac.uk/407674/1/dipolar_structure_pra_final.pdf
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarPrincipalValue

open MeasureTheory Sphere3 Filter
open scoped Topology NNReal

/-! ## A. Angular and radial cancellation -/

/-- The dipolar angular tensor contracted with two probe directions. -/
def angular (a b n : Space 3) : ℝ := inner ℝ a b - 3 * inner ℝ a n * inner ℝ b n

private lemma angular_integrable (a b : Space 3) :
    Integrable (fun n : Sph => angular a b n.val) sphereMeasure := by
  let : CompactSpace Sph := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc : Continuous (fun n : Sph => angular a b n.val) := by unfold angular; fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma angular_self_mean (a : Space 3) :
    ∫ n : Sph, angular a a n.val ∂sphereMeasure = 0 := by
  by_cases ha : a = 0
  · simp [ha, angular]
  have hh : ∀ n : Sph, angular a a n.val = ‖a‖ ^ 2 - 3 * (inner ℝ a n.val) ^ 2 := by
    intro n
    rw [angular, real_inner_self_eq_norm_sq]
    ring
  simp_rw [hh]
  rw [sphereIntegral_dir (h := fun s => ‖a‖ ^ 2 - 3 * s ^ 2) (by fun_prop) ha,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous (fun s : ℝ => 3 * s ^ 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_const, smul_eq_mul, integral_pow]
  ring

/-- Every component has zero angular mean with respect to the invariant area measure on S². -/
lemma angular_mean (a b : Space 3) :
    ∫ n : Sph, angular a b n.val ∂sphereMeasure = 0 := by
  have h := angular_self_mean (a + b)
  have he (n : Sph) : angular (a + b) (a + b) n.val =
      (angular a a n.val + angular b b n.val) + 2 * angular a b n.val := by
    simp only [angular, inner_add_left, inner_add_right, real_inner_comm b a]
    ring
  simp_rw [he] at h
  rw [integral_add (f := fun n : Sph => angular a a n.val + angular b b n.val)
      ((angular_integrable a a).add (angular_integrable b b))
      ((angular_integrable a b).const_mul 2),
    integral_add (angular_integrable a a) (angular_integrable b b), integral_const_mul,
    angular_self_mean, angular_self_mean] at h
  linarith

/-- A Cartesian entry of the bare real-space dipolar tensor at unit coupling. -/
def entry (i j : Fin 3) (x : Space 3) : ℝ :=
  ((if i = j then 1 else 0) - 3 * (x i / ‖x‖) * (x j / ‖x‖)) / ‖x‖ ^ 3

private lemma entry_measurable (i j : Fin 3) : Measurable (entry i j) := by
  unfold entry
  have h (k : Fin 3) := (Space.eval_continuous k (d := 3)).measurable
  fun_prop

/-- The angular numerator is uniformly bounded in space. -/
lemma abs_entry_le (i j : Fin 3) (x : Space 3) : |entry i j x| ≤ 4 / ‖x‖ ^ 3 := by
  by_cases hx : x = 0
  · simp [hx, entry]
  have hn := norm_pos_iff.mpr hx
  have he (k : Fin 3) : |x k / ‖x‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hn, div_le_one hn]
    exact Space.abs_eval_le_norm x k
  have hd : |(if i = j then 1 else 0 : ℝ)| ≤ 1 := by split <;> norm_num
  have hm := mul_le_mul (he i) (he j) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  rw [entry, abs_div, abs_of_pos (pow_pos hn _)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ |(if i = j then 1 else 0 : ℝ)| + |3 * (x i / ‖x‖) * (x j / ‖x‖)| := abs_sub _ _
    _ ≤ 4 := by rw [abs_mul, abs_mul]; norm_num; nlinarith

/-- The spherical shell between two strict radial cutoffs. -/
def shell (δ R : ℝ) : Set (Space 3) := {x | δ < ‖x‖ ∧ ‖x‖ < R}

private lemma shell_measurable (δ R : ℝ) : MeasurableSet (shell δ R) :=
  (measurableSet_lt measurable_const continuous_norm.measurable).inter
    (measurableSet_lt continuous_norm.measurable measurable_const)

private lemma entry_spherical (i j : Fin 3) (n : Sph) {r : ℝ} (hr : 0 < r) :
    entry i j (r • n.val) = angular (Space.basis i) (Space.basis j) n.val / r ^ 3 := by
  simp [entry, angular, Space.norm_smul_sphere n hr.le, Space.smul_apply,
    Space.basis_apply, hr.ne']

/-- Each spherical shell cancels exactly, including all off-diagonal tensor entries. -/
lemma shell_mean (i j : Fin 3) (δ R : ℝ) :
    ∫ x in shell δ R, entry i j x = 0 := by
  classical
  rw [← integral_indicator (shell_measurable δ R), Space.integral_volume_eq_spherical]
  let g (r : Set.Ioi (0 : ℝ)) : ℝ := if δ < r.val ∧ r.val < R then (r.val ^ 3)⁻¹ else 0
  have he (p : Sph × Set.Ioi (0 : ℝ)) :
      (shell δ R).indicator (entry i j) (p.2.val • p.1.val) =
        angular (Space.basis i) (Space.basis j) p.1.val * g p.2 := by
    rw [Set.indicator_apply]
    simp only [shell, Set.mem_ofPred_eq, Space.norm_smul_sphere p.1 p.2.property.le,
      entry_spherical i j p.1 p.2.property]
    by_cases h : δ < p.2.val ∧ p.2.val < R <;> simp [g, h, div_eq_mul_inv]
  simp_rw [he]
  rw [integral_prod_mul (fun n : Sph => angular (Space.basis i) (Space.basis j) n.val) g]
  change (∫ n : Sph, angular (Space.basis i) (Space.basis j) n.val ∂sphereMeasure) * _ = 0
  rw [angular_mean, zero_mul]

/-! ## B. Local regularity and the principal value -/

/-- A density in displacement coordinates around an observation point. Its variation has
positive Hölder exponent locally and its absolute value has an integrable dipolar tail. -/
structure RegularDensity (S : Space 3 → ℝ) (R α L : ℝ) : Prop where
  /-- Radius used to split the near and far parts. -/
  radius_pos : 0 < R
  /-- Any positive local Hölder exponent suffices. -/
  exponent_pos : 0 < α
  /-- Measurability of the density over the whole space. -/
  measurable : Measurable S
  /-- One-point Hölder continuity at the observation point. -/
  holder : ∀ x, ‖x‖ < R → |S x - S 0| ≤ L * ‖x‖ ^ α
  /-- Absolute convergence away from the singularity. -/
  tail : IntegrableOn (fun x => |S x| / ‖x‖ ^ 3) (Metric.ball 0 R)ᶜ

/-- A globally Lipschitz density of finite absolute mass satisfies the hypotheses at
every positive splitting radius. -/
lemma regularDensity_of_lipschitz {S : Space 3 → ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K S) (hS : Integrable S) {R : ℝ} (hR : 0 < R) :
    RegularDensity S R 1 K where
  radius_pos := hR
  exponent_pos := zero_lt_one
  measurable := hK.continuous.measurable
  holder x _ := by simpa [Real.dist_eq] using hK.dist_le_mul x 0
  tail := by
    refine ((hS.norm.const_mul (1 / R ^ 3)).integrableOn).mono' ?_ ?_
    · exact ((continuous_abs.comp hK.continuous).measurable.div
        (continuous_norm.measurable.pow_const (3 : ℕ))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume)
        (measurableSet_ball (x := (0 : Space 3)) (ε := R)).compl] with x hx
      have hRx : R ≤ ‖x‖ := by simpa [Metric.mem_ball] using hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc
        _ ≤ |S x| / R ^ 3 := div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hR _)
          (pow_le_pow_left₀ hR.le hRx _)
        _ = (1 / R ^ 3) * ‖S x‖ := by rw [Real.norm_eq_abs]; ring

/-- The absolutely integrable representative obtained by subtracting the central density
inside the ball of radius `R`. -/
def compensated (i j : Fin 3) (S : Space 3 → ℝ) (R : ℝ) (x : Space 3) : ℝ :=
  entry i j x * (S x - if ‖x‖ < R then S 0 else 0)

/-- Local Hölder variation cancels the nonintegrable radial power. -/
lemma compensated_integrable (i j : Fin 3) {S : Space 3 → ℝ} {R α L : ℝ}
    (h : RegularDensity S R α L) : Integrable (compensated i j S R) := by
  have hm : Measurable (compensated i j S R) :=
    (entry_measurable i j).mul (h.measurable.sub (Measurable.ite
      (measurableSet_lt continuous_norm.measurable measurable_const)
      measurable_const measurable_const))
  have hpow := (Space.integrableOn_norm_rpow_ball_iff (d := 3) h.radius_pos (α - 3)).2
    (by norm_num; linarith [h.exponent_pos])
  have hi : IntegrableOn (compensated i j S R) (Metric.ball 0 R) := by
    refine (hpow.const_mul (4 * L)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_ball (x := (0 : Space 3))
      (ε := R)), (volume.restrict (Metric.ball (0 : Space 3) R)).ae_ne 0] with x hx hx0
    have hxr : ‖x‖ < R := by simpa [Metric.mem_ball] using hx
    have hxpos := norm_pos_iff.mpr hx0
    simp only [compensated, ite_eq_left hxr, Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ (4 / ‖x‖ ^ 3) * (L * ‖x‖ ^ α) :=
        mul_le_mul (abs_entry_le i j x) (h.holder x hxr) (abs_nonneg _) (by positivity)
      _ = 4 * L * ‖x‖ ^ (α - 3) := by
        rw [Real.rpow_sub hxpos, Real.rpow_ofNat]; ring
  have ho : IntegrableOn (compensated i j S R) (Metric.ball 0 R)ᶜ := by
    refine (h.tail.const_mul 4).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_ball (x := (0 : Space 3))
      (ε := R)).compl] with x hx
    have hxr : ¬ ‖x‖ < R := by simpa [Metric.mem_ball] using hx
    simp only [compensated, ite_eq_right hxr, sub_zero, Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ (4 / ‖x‖ ^ 3) * |S x| := mul_le_mul_of_nonneg_right (abs_entry_le i j x) (abs_nonneg _)
      _ = 4 * (|S x| / ‖x‖ ^ 3) := by ring
  simpa only [Set.union_compl_self, integrableOn_univ] using hi.union ho

private lemma shell_integrable (i j : Fin 3) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    Integrable ((shell δ R).indicator (entry i j)) := by
  rw [integrable_indicator_iff (shell_measurable δ R)]
  have hsub : shell δ R ⊆ Metric.ball 0 R ∩ (Metric.ball 0 δ)ᶜ := by
    intro x hx
    rcases hx with ⟨ha, hb⟩
    simpa [Metric.mem_ball] using And.intro hb ha.le
  have hp := (Space.integrableOn_norm_rpow_shell (d := 3) hδ R (-3)).mono_set hsub
  refine (hp.const_mul 4).mono' (entry_measurable _ _).aestronglyMeasurable ?_
  filter_upwards with x
  simpa [Real.norm_eq_abs, Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat, div_eq_mul_inv]
    using abs_entry_le i j x

/-- Spherical exclusion from a scalar integrand. -/
def cutoff (δ : ℝ) (f : Space 3 → ℝ) (x : Space 3) : ℝ :=
  if δ < ‖x‖ then f x else 0

private lemma cutoff_integrable {f : Space 3 → ℝ} (hf : Integrable f) (δ : ℝ) :
    Integrable (cutoff δ f) :=
  hf.indicator (measurableSet_lt (f := fun _ : Space 3 => δ) measurable_const
    (g := fun x => ‖x‖) continuous_norm.measurable)

private lemma tendsto_cutoff {f : Space 3 → ℝ} (hf : Integrable f) :
    Tendsto (fun δ : ℝ => ∫ x, cutoff δ f x) (𝓝[>] 0) (𝓝 (∫ x, f x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
  · exact Eventually.of_forall fun δ => (cutoff_integrable hf δ).aestronglyMeasurable
  · exact Eventually.of_forall fun δ => Eventually.of_forall fun x => by
      by_cases hx : δ < ‖x‖ <;> simp [cutoff, hx]
  · exact hf.norm
  · filter_upwards [volume.ae_ne (0 : Space 3)] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (norm_pos_iff.mpr hx))] with δ hδ
    exact (ite_eq_left (hδ : δ < ‖x‖)).symm

private lemma split_cutoff (i j : Fin 3) (S : Space 3 → ℝ) (δ R : ℝ) (x : Space 3) :
    cutoff δ (fun y => entry i j y * S y) x =
      cutoff δ (compensated i j S R) x + (shell δ R).indicator (entry i j) x * S 0 := by
  classical
  by_cases h₁ : δ < ‖x‖ <;> by_cases h₂ : ‖x‖ < R <;>
    simp [cutoff, compensated, shell, h₁, h₂]
  ring

/-- Every strictly positive spherical cutoff gives an absolutely integrable field entry. -/
lemma cutoff_entry_integrable (i j : Fin 3) {S : Space 3 → ℝ} {δ R α L : ℝ}
    (hδ : 0 < δ) (h : RegularDensity S R α L) :
    Integrable (cutoff δ (fun x => entry i j x * S x)) := by
  change Integrable (fun x => cutoff δ (fun y => entry i j y * S y) x)
  simp_rw [split_cutoff i j S δ R]
  exact (cutoff_integrable (compensated_integrable i j h) δ).add
    ((shell_integrable i j hδ R).mul_const (S 0))

/-- The spherical principal value of the bare dipolar interaction exists for every positive
local Hölder exponent. The limit is the ordinary integral of the compensated density. -/
lemma tendsto_principalValue (i j : Fin 3) {S : Space 3 → ℝ} {R α L : ℝ}
    (h : RegularDensity S R α L) :
    Tendsto (fun δ : ℝ => ∫ x, cutoff δ (fun y => entry i j y * S y) x)
      (𝓝[>] 0) (𝓝 (∫ x, compensated i j S R x)) := by
  have hi := compensated_integrable i j h
  apply (tendsto_cutoff hi).congr'
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  simp_rw [split_cutoff i j S δ R]
  rw [integral_add (cutoff_integrable hi δ) ((shell_integrable i j hδ R).mul_const _),
    integral_mul_const, integral_indicator (shell_measurable δ R), shell_mean, zero_mul, add_zero]

/-- The resulting principal value is independent of the radius used for local subtraction. -/
lemma integral_compensated_eq (i j : Fin 3) {S : Space 3 → ℝ} {R R' α α' L L' : ℝ}
    (h : RegularDensity S R α L) (h' : RegularDensity S R' α' L') :
    (∫ x, compensated i j S R x) = ∫ x, compensated i j S R' x :=
  tendsto_nhds_unique (tendsto_principalValue i j h) (tendsto_principalValue i j h')

open DipolarContinuity DipolarSpinor DipolarTensor Matrix

/-! ## C. The spinor field and its local continuity equation -/

/-- Multiplying the cutoff matrix by a density component gives its scalar cutoff entry
times the physical coupling, with the same sign and exclusion convention. -/
lemma cutoffKernel_mul (δ : {r : ℝ // 0 < r}) (c : ℝ) (i j : Fin 3)
    (S : Space 3 → ℝ) (x : Space 3) :
    cutoffKernel δ c x i j * S x = c * cutoff δ.val (fun y => entry i j y * S y) x := by
  by_cases hd : δ.val < ‖x‖
  · simp only [cutoffKernel, cutoff, hd, ↓reduceIte, tensor, entry]
    change (3 * (-c / ‖x‖ ^ 3) * ((x i / ‖x‖) * (x j / ‖x‖)) -
      (-c / ‖x‖ ^ 3) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) * S x = _
    rw [Matrix.one_apply]
    ring
  · simp [cutoffKernel, hd, cutoff]

/-- The full vector principal value, expressed in terms of three displacement densities
`S j r = F_j(x-r)` for a fixed observation point `x`. -/
def principalField (c R : ℝ) (S : Fin 3 → Space 3 → ℝ) : Cartesian :=
  fun i => c * ∑ j, ∫ r, compensated i j (S j) R r

variable {σ : Type*} [Fintype σ]

/-- The three spin projections sampled at displacement `r` from the observation point. -/
def displacedSpin (J : Fin 3 → Matrix σ σ ℂ) (φ : Space 3 → σ → ℂ) (x : Space 3)
    (j : Fin 3) (r : Space 3) : ℝ := spinDensity J (fun p => φ p.2 p.1) (x - r) j

private lemma dipolarField_component (δ : {r : ℝ // 0 < r}) (c : ℝ)
    (J : Fin 3 → Matrix σ σ ℂ) (φ : Space 3 → σ → ℂ) (x : Space 3) {R α L : ℝ}
    (h : ∀ j, RegularDensity (displacedSpin J φ x j) R α L) (i : Fin 3) :
    dipolarField δ c J φ x i = c * ∑ j,
      ∫ r, cutoff δ.val (fun y => entry i j y * displacedSpin J φ x j y) r := by
  let S := displacedSpin J φ x
  let F (r : Space 3) (a : Fin 3) := ∑ j, c * cutoff δ.val (fun y => entry a j y * S j y) r
  have he (y : Space 3) : fieldIntegrand δ c J φ x y = F (x - y) := by
    funext a
    unfold fieldIntegrand mulVec dotProduct F
    apply Finset.sum_congr rfl
    intro j _
    simpa only [S, displacedSpin, sub_sub_cancel] using
      cutoffKernel_mul δ c a j (S j) (x - y)
  have hint (a j : Fin 3) := (cutoff_entry_integrable a j δ.property (h j)).const_mul c
  have hF (a : Fin 3) : Integrable (fun r => F r a) :=
    integrable_finsetSum _ fun j _ => hint a j
  simp only [dipolarField, he, integral_sub_left_eq_self F volume x, eval_integral hF i]
  unfold F
  rw [integral_finsetSum Finset.univ (fun j _ => hint i j), Finset.mul_sum]
  simp only [integral_const_mul]

/-- The physical three-component convolution converges to the bare principal-value field
along every net of positive spherical cutoff radii tending to zero. -/
lemma tendsto_dipolarField {ι : Type*} {l : Filter ι} {δ : ι → {r : ℝ // 0 < r}}
    (hδ : Tendsto (fun k => (δ k).val) l (𝓝 0)) (c : ℝ) (J : Fin 3 → Matrix σ σ ℂ)
    (φ : Space 3 → σ → ℂ) (x : Space 3) {R α L : ℝ}
    (h : ∀ j, RegularDensity (displacedSpin J φ x j) R α L) :
    Tendsto (fun k => dipolarField (δ k) c J φ x) l
      (𝓝 (principalField c R (displacedSpin J φ x))) := by
  have hpos : Tendsto (fun k => (δ k).val) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hδ, Eventually.of_forall fun k => (δ k).property⟩
  apply tendsto_pi_nhds.mpr
  intro i
  simp only [dipolarField_component _ c J φ x h, principalField]
  exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ =>
    (tendsto_principalValue i j (h j)).comp hpos)

/-- A classical solution of the spinor Gross–Pitaevskii equation at a spacetime point,
with the bare dipolar interaction defined by spherical principal value. -/
structure IsPrincipalValueSolutionAt (mass : {r : ℝ // 0 < r}) (c : ℝ)
    (J : Fin 3 → Matrix σ σ ℂ) (V : ℝ) (ψ : ℝ → Space 3 → σ → ℂ)
    (t : ℝ) (x : Space 3) (R α L : ℝ) : Prop where
  /-- Hermiticity of the spin projections. -/
  hermitian : ∀ j, (J j).IsHermitian
  /-- All spin-density components have a convergent spherical principal value. -/
  regular : ∀ j, RegularDensity (displacedSpin J (ψ t) x j) R α L
  /-- Smoothness of the real spatial amplitudes. -/
  re_smooth : ∀ m, ContDiff ℝ 2 (fun y => (ψ t y m).re)
  /-- Smoothness of the imaginary spatial amplitudes. -/
  im_smooth : ∀ m, ContDiff ℝ 2 (fun y => (ψ t y m).im)
  /-- Classical time evolution with kinetic energy, scalar potential and dipolar spin coupling. -/
  evolve : ∀ m, HasDerivAt (fun s => ψ s x m)
    (-Complex.I * (V * ψ t x m + (-(GrossPitaevskii.kineticCoeff mass : ℂ) *
      complexLaplacian (fun y => ψ t y m) x +
      (fieldCoupling J (principalField c R (displacedSpin J (ψ t) x)) *ᵥ ψ t x) m))) t

/-- Classical evolution with the principal-value field obeys local particle conservation. -/
lemma IsPrincipalValueSolutionAt.continuity {mass : {r : ℝ // 0 < r}} {c V t R α L : ℝ}
    {J : Fin 3 → Matrix σ σ ℂ} {ψ : ℝ → Space 3 → σ → ℂ} {x : Space 3}
    (h : IsPrincipalValueSolutionAt mass c J V ψ t x R α L) :
    HasDerivAt (fun s => ∑ m, ‖ψ s x m‖ ^ 2)
      (-(∑ m, Space.div (current (GrossPitaevskii.kineticCoeff mass) (fun y => ψ t y m)) x)) t :=
  continuity_of_hermitian (fieldCoupling_isHermitian h.hermitian _) h.re_smooth h.im_smooth h.evolve

end ColdAtoms.DipolarPrincipalValue
