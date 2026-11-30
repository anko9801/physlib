/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarKineticHeating
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Finite-time obstruction to a universal kinetic heating rate

Smooth finite-energy data for the attractive trapped equation can obstruct global evolution.

## i. Overview

In the Cartesian spin representation a real polar director has zero spin density.
In the unit-frequency isotropic trap, zero Zeeman field and density coupling minus one,
the radial scalar equation has cubic attraction. Radial integrals below use signed radius
on the real line; for even profiles the physical three-dimensional integrals are obtained
by multiplying by the common positive factor `2π`. The balances are derived from the
differential equation using spatial integration by parts and dominated differentiation.

## ii. Key results

- `virial_bound` controls the second spatial moment by a quadratic function of time.
- `exists_smooth_data_without_heating_rate` constructs smooth compactly supported initial data.
- `exists_data_no_driven_evolution` gives one obstruction time for all homogeneous Zeeman fields.

## iii. Table of contents

- A. Polar force and radial equation
- B. Local balances
- C. Integrated virial obstruction
- D. Smooth initial data
- E. Cartesian GP equation on the polar radial sector
- F. Homogeneous time-dependent Zeeman fields

## iv. References

- R. Carles, P. Markowich and C. Sparber, *On the Gross–Pitaevskii equation for trapped
  dipolar quantum gases*, Section 5.1, https://arxiv.org/abs/0805.0716
-/

@[expose] public noncomputable section

namespace ColdAtoms.RadialVirialCollapse

open MeasureTheory Filter DipolarEuclidean DipolarKineticHeating
open scoped Topology FourierTransform ContDiff

/-! ## A. Polar force and radial equation -/

/-- Unit isotropic trap, zero field and attractive density coupling. -/
def drive (g c : ℝ) : Drive := ⟨fun _ => 1, fun _ _ => 0, -1, g, c⟩

/-- Put a scalar orbital on the first Cartesian polar director. -/
def polar (f : Wave → ℂ) (x : Wave) (i : Spin) : ℂ := if i = 0 then f x else 0

private lemma spin_zero (f : Wave → ℂ) (x : Wave) :
    DipolarSpinor.spinDensity DipolarSpinor.spinOne
      (fun q : Spin × Wave => polar f q.2 q.1) x = 0 := by
  ext b
  fin_cases b <;> simp [polar, DipolarSpinor.spinDensity, DipolarSpinor.spinOne,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Both spin interactions vanish identically on the polar sector, for arbitrary couplings. -/
lemma polar_force (g c t : ℝ) (f : Wave → ℂ) (i : Spin) (x : Wave) :
    force (drive g c) t (polar f) i x =
      (((∑ j, (x j) ^ 2) / 2 - ‖f x‖ ^ 2 : ℝ) : ℂ) * polar f x i := by
  simp only [force, DipolarHarmonicTrap.interactionField, spin_zero]
  simp [Real.fourier_eq, Real.fourierInv_eq, drive, DipolarSpinor.fieldCoupling,
    polar, Fin.sum_univ_three, sub_eq_add_neg]

/-- A real component of a classical radial wave and its space-time derivatives. -/
structure Part where
  /-- Wave amplitude. -/
  v : ℝ → ℝ → ℝ
  /-- First radial derivative. -/
  vr : ℝ → ℝ → ℝ
  /-- Second radial derivative. -/
  vrr : ℝ → ℝ → ℝ
  /-- Time derivative. -/
  vt : ℝ → ℝ → ℝ
  /-- Mixed derivative. -/
  vrt : ℝ → ℝ → ℝ
  /-- Differentiation in radius. -/
  dr : ∀ t r, HasDerivAt (v t) (vr t r) r
  /-- Second differentiation in radius. -/
  drr : ∀ t r, HasDerivAt (vr t) (vrr t r) r
  /-- Differentiation in time. -/
  dt : ∀ t r, HasDerivAt (fun s => v s r) (vt t r) t
  /-- Time derivative of the radial slope. -/
  dtr : ∀ t r, HasDerivAt (fun s => vr s r) (vrt t r) t
  /-- Radial derivative of the time velocity. -/
  drt : ∀ t r, HasDerivAt (vt t) (vrt t r) r

/-- The radial real and imaginary equations for
`i uₜ = -Δu/2 + (r²/2 - |u|²)u`, away from the removable radial-coordinate singularity. -/
def EquationAt (a b : Part) (t : ℝ) : Prop := ∀ r ≠ 0,
  let U := r ^ 2 / 2 - (a.v t r ^ 2 + b.v t r ^ 2)
  a.vrr t r = 2 * (b.vt t r + U * a.v t r) - 2 / r * a.vr t r ∧
  b.vrr t r = 2 * (-a.vt t r + U * b.v t r) - 2 / r * b.vr t r

/-! ## B. Local balances -/

/-- Radial energy density including the volume weight. -/
def energy (a b : Part) (t r : ℝ) : ℝ :=
  r ^ 2 * (a.vr t r ^ 2 + b.vr t r ^ 2 + r ^ 2 * (a.v t r ^ 2 + b.v t r ^ 2) -
    (a.v t r ^ 2 + b.v t r ^ 2) ^ 2) / 2

/-- Radial second moment density. -/
def moment (a b : Part) (t r : ℝ) : ℝ := r ^ 4 * (a.v t r ^ 2 + b.v t r ^ 2)

/-- Radial momentum entering the first virial identity. -/
def current (a b : Part) (t r : ℝ) : ℝ := r ^ 3 * (a.v t r * b.vr t r - b.v t r * a.vr t r)

/-- Spatial flux in the local energy balance. -/
def energyFlux (a b : Part) (t r : ℝ) : ℝ :=
  r ^ 2 * (a.vr t r * a.vt t r + b.vr t r * b.vt t r)

/-- Flux in the balance of the second moment density. -/
def momentFlux (a b : Part) (t r : ℝ) : ℝ :=
  -(r ^ 4 * (a.v t r * b.vr t r - b.v t r * a.vr t r))

/-- Flux in the radial momentum balance. -/
def currentFlux (a b : Part) (t r : ℝ) : ℝ :=
  r ^ 3 * (a.v t r * b.vt t r - b.v t r * a.vt t r) -
  r ^ 3 * (a.vr t r ^ 2 + b.vr t r ^ 2) / 2 -
  3 * r ^ 2 * (a.v t r * a.vr t r + b.v t r * b.vr t r) / 2 +
  r ^ 5 * (a.v t r ^ 2 + b.v t r ^ 2) / 2 - r ^ 3 * (a.v t r ^ 2 + b.v t r ^ 2) ^ 2 / 2

/-- Local virial source after the spatial flux is removed. -/
def source (a b : Part) (t r : ℝ) : ℝ :=
  2 * energy a b t r - 2 * moment a b t r - r ^ 2 * (a.v t r ^ 2 + b.v t r ^ 2) ^ 2 / 2

/-- Time derivative at fixed radius. -/
abbrev timeSlope (f : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ := deriv (fun s => f s r) t

-- Differentiate polynomial densities by the ordinary one-variable product rule.
local macro "differentiate_jet" : tactic => `(tactic|
  repeat' first
    | exact Part.dr _ _ _ | exact Part.drr _ _ _ | exact Part.drt _ _ _
    | exact Part.dt _ _ _ | exact Part.dtr _ _ _
    | exact hasDerivAt_id _ | exact hasDerivAt_const _ _
    | apply HasDerivAt.div_const | apply HasDerivAt.add | apply HasDerivAt.sub
    | apply HasDerivAt.neg | apply HasDerivAt.pow | apply HasDerivAt.mul)

private lemma energy_local {a b : Part} {t : ℝ} (h : EquationAt a b t) (r : ℝ) :
    DifferentiableAt ℝ (fun s => energy a b s r) t ∧
    HasDerivAt (energyFlux a b t) (timeSlope (energy a b) t r - 0) r := by
  unfold timeSlope energy energyFlux
  have ht : HasDerivAt (fun s => r ^ 2 * (a.vr s r ^ 2 + b.vr s r ^ 2 +
      r ^ 2 * (a.v s r ^ 2 + b.v s r ^ 2) -
      (a.v s r ^ 2 + b.v s r ^ 2) ^ 2) / 2)
      (r ^ 2 * (2 * (a.vr t r * a.vrt t r + b.vr t r * b.vrt t r) +
      (r ^ 2 - 2 * (a.v t r ^ 2 + b.v t r ^ 2)) * 2 *
        (a.v t r * a.vt t r + b.v t r * b.vt t r)) / 2) t := by
    refine HasDerivAt.congr_deriv (by differentiate_jet) ?_
    ring
  constructor
  · exact ht.differentiableAt
  · refine HasDerivAt.congr_deriv (by differentiate_jet) ?_
    rw [ht.deriv]
    by_cases hr : r = 0
    · subst r; simp
    · obtain ⟨ha, hb⟩ := h r hr
      simp only [ha, hb]
      field_simp
      ring

private lemma moment_local {a b : Part} {t : ℝ} (h : EquationAt a b t) (r : ℝ) :
    DifferentiableAt ℝ (fun s => moment a b s r) t ∧
    HasDerivAt (momentFlux a b t) (timeSlope (moment a b) t r - 2 * current a b t r) r := by
  unfold timeSlope moment momentFlux
  have ht : HasDerivAt (fun s => r ^ 4 * (a.v s r ^ 2 + b.v s r ^ 2))
      (r ^ 4 * 2 * (a.v t r * a.vt t r + b.v t r * b.vt t r)) t := by
    refine HasDerivAt.congr_deriv (by differentiate_jet) ?_
    ring
  constructor
  · exact ht.differentiableAt
  · refine HasDerivAt.congr_deriv (by differentiate_jet) ?_
    rw [ht.deriv]
    by_cases hr : r = 0
    · subst r; simp [current]
    · obtain ⟨ha, hb⟩ := h r hr
      simp only [current, ha, hb]
      field_simp
      ring

private lemma current_local {a b : Part} {t : ℝ} (h : EquationAt a b t) (r : ℝ) :
    DifferentiableAt ℝ (fun s => current a b s r) t ∧
    HasDerivAt (currentFlux a b t) (timeSlope (current a b) t r - source a b t r) r := by
  unfold timeSlope current currentFlux
  have ht : HasDerivAt (fun s => r ^ 3 * (a.v s r * b.vr s r - b.v s r * a.vr s r))
      (r ^ 3 * (a.vt t r * b.vr t r + a.v t r * b.vrt t r -
      b.vt t r * a.vr t r - b.v t r * a.vrt t r)) t := by
    refine HasDerivAt.congr_deriv (by differentiate_jet) ?_
    ring
  constructor
  · exact ht.differentiableAt
  · refine HasDerivAt.congr_deriv (by differentiate_jet) ?_
    rw [ht.deriv]
    by_cases hr : r = 0
    · subst r; simp [source, energy, moment]
    · obtain ⟨ha, hb⟩ := h r hr
      simp only [source, energy, moment, ha, hb]
      field_simp
      ring

/-! ## C. Integrated virial obstruction -/

/-- Local integrability and domination conditions for differentiation under the integral.
These are conditions on the densities themselves and their pointwise slopes. -/
structure DominatedAt (f : ℝ → ℝ → ℝ) (t : ℝ) : Prop where
  /-- The density is integrable at the observation time. -/
  integrable : Integrable (f t)
  /-- Nearby time slices are measurable. -/
  measurable : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s) volume
  /-- The time slope is measurable at the observation time. -/
  slope_measurable : AEStronglyMeasurable (timeSlope f t) volume
  /-- One integrable envelope bounds all nearby time slopes. -/
  bound : ∃ s ∈ 𝓝 t, ∃ B : ℝ → ℝ, Integrable B ∧
    ∀ᵐ r, ∀ u ∈ s, ‖timeSlope f u r‖ ≤ B r

/-- Spatial decay and local time domination sufficient for all three balance laws. -/
structure RegularAt (a b : Part) (t : ℝ) : Prop where
  /-- Energy can be differentiated under the integral. -/
  e : DominatedAt (energy a b) t
  /-- The second moment density has a locally dominated slope. -/
  j : DominatedAt (moment a b) t
  /-- The radial momentum density has a locally dominated slope. -/
  m : DominatedAt (current a b) t
  /-- Integrability of the radial energy flux. -/
  ef : Integrable (energyFlux a b t)
  /-- Integrability of the radial second moment flux. -/
  jf : Integrable (momentFlux a b t)
  /-- Integrability of the radial momentum flux. -/
  mf : Integrable (currentFlux a b t)
  /-- Integrability of the virial source. -/
  src : Integrable (source a b t)

private lemma balance {f : ℝ → ℝ → ℝ} {t : ℝ} {flux q : ℝ → ℝ} (hf : DominatedAt f t)
    (hd : ∀ s r, DifferentiableAt ℝ (fun u => f u r) s)
    (hflux : ∀ r, HasDerivAt flux (timeSlope f t r - q r) r)
    (hi : Integrable flux) (hq : Integrable q) :
    HasDerivAt (fun s => ∫ r, f s r) (∫ r, q r) t := by
  obtain ⟨s, hs, B, hB, hb⟩ := hf.bound
  obtain ⟨hi', h'⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hf.measurable
    hf.integrable hf.slope_measurable hb hB (ae_of_all _ fun r x _ => (hd x r).hasDerivAt)
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hflux (hi'.sub hq) hi
  rw [integral_sub hi' hq, sub_eq_zero] at hz
  exact h'.congr_deriv hz

private lemma balances {a b : Part} {t : ℝ} (h : EquationAt a b t) (hr : RegularAt a b t) :
    HasDerivAt (fun s => ∫ r, energy a b s r) 0 t ∧
    HasDerivAt (fun s => ∫ r, moment a b s r) (2 * ∫ r, current a b t r) t ∧
    HasDerivAt (fun s => ∫ r, current a b s r) (∫ r, source a b t r) t := by
  have hd {s r : ℝ} (p : Part) := (p.dt s r).differentiableAt
  have hdr {s r : ℝ} (p : Part) := (p.dtr s r).differentiableAt
  refine ⟨?_, ?_, ?_⟩
  · simpa only [integral_zero] using balance hr.e (by
      intro s r; unfold energy; fun_prop (disch := first | apply hd | apply hdr))
      (fun r => (energy_local h r).2) hr.ef (integrable_zero _ _ _)
  · simpa only [integral_const_mul] using balance hr.j (by
      intro s r; unfold moment; fun_prop (disch := first | apply hd | apply hdr))
      (fun r => (moment_local h r).2) hr.jf (hr.m.integrable.const_mul 2)
  · exact balance hr.m (by
      intro s r; unfold current; fun_prop (disch := first | apply hd | apply hdr))
      (fun r => (current_local h r).2) hr.mf hr.src

private lemma upper {F G d e : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivAt F (d t) t)
    (hg : ∀ t ∈ Set.Icc 0 T, HasDerivAt G (e t) t)
    (hle : ∀ t ∈ Set.Icc 0 T, d t ≤ e t) : F T - G T ≤ F 0 - G 0 := by
  have h := antitoneOn_of_hasDerivWithinAt_nonpos (f := fun t => F t - G t)
    (convex_Icc 0 T) (fun t ht => ((hf t ht).sub (hg t ht)).continuousAt.continuousWithinAt)
    (fun t ht => ((hf t (interior_subset ht)).sub (hg t (interior_subset ht))).hasDerivWithinAt)
    (fun t ht => sub_nonpos.mpr (hle t (interior_subset ht)))
  exact h ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT

/-- The radial variance is bounded above by its virial parabola throughout every
regular forward interval. No spatially integrated balance is an input. -/
lemma virial_bound {a b : Part} {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ t ∈ Set.Icc 0 T, EquationAt a b t ∧ RegularAt a b t) :
    (∫ r, moment a b T r) ≤ (∫ r, moment a b 0 r) + 2 * T * (∫ r, current a b 0 r) +
      2 * (∫ r, energy a b 0 r) * T ^ 2 := by
  let E t := ∫ r, energy a b t r
  let J t := ∫ r, moment a b t r
  let M t := ∫ r, current a b t r
  have H t ht := balances (h t ht).1 (h t ht).2
  have he t (ht : t ∈ Set.Icc 0 T) : E t ≤ E 0 := by
    simpa using upper ht.1 (fun s hs => (H s ⟨hs.1, hs.2.trans ht.2⟩).1)
      (fun s _ => hasDerivAt_const s (0 : ℝ)) (fun _ _ => le_rfl)
  have hq t (ht : t ∈ Set.Icc 0 T) : (∫ r, source a b t r) ≤ 2 * E 0 := by
    have hb := (h t ht).2
    calc
      _ ≤ ∫ r, 2 * energy a b t r := by
        apply integral_mono hb.src (hb.e.integrable.const_mul 2)
        intro r
        simp only [source, moment]
        have hp : 0 ≤ r ^ 4 * (a.v t r ^ 2 + b.v t r ^ 2) := by positivity
        have hc : 0 ≤ r ^ 2 * (a.v t r ^ 2 + b.v t r ^ 2) ^ 2 / 2 := by positivity
        linarith
      _ ≤ _ := by rw [integral_const_mul]; linarith [he t ht]
  have hm t (ht : t ∈ Set.Icc 0 T) : M t ≤ M 0 + 2 * E 0 * t := by
    have hd := upper ht.1 (fun s hs => (H s ⟨hs.1, hs.2.trans ht.2⟩).2.2)
      (fun s _ => (hasDerivAt_id s).const_mul (2 * E 0))
      (fun s hs => by simpa using hq s ⟨hs.1, hs.2.trans ht.2⟩)
    change M t - 2 * E 0 * t ≤ M 0 - 2 * E 0 * 0 at hd
    linarith
  have hd := upper hT (fun s hs => (H s hs).2.1)
    (fun s _ => ((hasDerivAt_id s).const_mul (2 * M 0)).add
      (((hasDerivAt_id s).pow 2).const_mul (2 * E 0)))
    (fun s hs => by change 2 * M s ≤ _; dsimp; nlinarith [hm s hs])
  change J T - (2 * M 0 * T + 2 * E 0 * T ^ 2) ≤ J 0 - (2 * M 0 * 0 + 2 * E 0 * 0 ^ 2) at hd
  change J T ≤ J 0 + 2 * T * M 0 + 2 * E 0 * T ^ 2
  linarith

/-! ## D. Smooth initial data -/

/-- Smooth cutoff in squared radius, equal to one on the inner unit interval. -/
def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

/-- Real initial radial shape; the corresponding Cartesian bump is smooth at the origin. -/
def shape (r : ℝ) : ℝ := bump (r ^ 2)

lemma shape_smooth : ContDiff ℝ ∞ shape :=
  bump.contDiff.comp (contDiff_id.pow 2)

lemma shape_compact : HasCompactSupport shape := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
  intro r hr
  by_contra hn
  have hbig : 2 ≤ r ^ 2 := by
    by_contra! hs
    apply hn
    constructor <;> nlinarith [sq_nonneg (r - 2), sq_nonneg (r + 2),
      sq_nonneg (r - 1), sq_nonneg (r + 1)]
  apply hr
  exact bump.zero_of_le_dist (by simpa [bump, Real.dist_eq, abs_of_nonneg (sq_nonneg r)] using hbig)

private def quadratic (r : ℝ) := r ^ 2 * (deriv shape r) ^ 2 + r ^ 4 * shape r ^ 2
private def quartic (r : ℝ) := r ^ 2 * shape r ^ 4

private lemma bump_terms : Integrable quadratic ∧ Integrable quartic ∧ 0 < ∫ r, quartic r := by
  have hd : Continuous (deriv shape) := shape_smooth.continuous_deriv (by simp)
  have hf := shape_smooth.continuous
  have hc : Continuous quadratic := ((continuous_id.pow 2).mul (hd.pow 2)).add
    ((continuous_id.pow 4).mul (hf.pow 2))
  have hc' : Continuous quartic := (continuous_id.pow 2).mul (hf.pow 4)
  have h₁ : HasCompactSupport (fun r : ℝ => r ^ 2 * (deriv shape r) ^ 2) := by
    simp only [sq]
    exact (shape_compact.deriv.mul_right).mul_left
  have h₂ : HasCompactSupport (fun r : ℝ => r ^ 4 * shape r ^ 2) := by
    simp only [sq]
    exact (shape_compact.mul_right).mul_left
  have h₄ : HasCompactSupport quartic := by
    unfold quartic
    simp only [show (4 : ℕ) = 2 + 2 by decide, pow_add, sq]
    exact ((shape_compact.mul_right).mul_right).mul_left
  have hb : shape 1 = 1 := by
    apply bump.one_of_mem_closedBall
    norm_num [bump, Real.dist_eq]
  refine ⟨hc.integrable_of_hasCompactSupport (h₁.add h₂), hc'.integrable_of_hasCompactSupport h₄,
    hc'.integral_pos_of_hasCompactSupport_nonneg_ne_zero h₄ (fun r => ?_) (x := 1) ?_⟩
  · unfold quartic; positivity
  · simp [quartic, hb]

private lemma initial_values {a b : Part} {A : ℝ}
    (ha : a.v 0 = fun r => A * shape r) (hb : b.v 0 = 0) :
    (∫ r, energy a b 0 r) = (A ^ 2 * (∫ r, quadratic r) - A ^ 4 * (∫ r, quartic r)) / 2 ∧
    (∫ r, current a b 0 r) = 0 ∧
    (∫ r, moment a b 0 r) = ∫ r, r ^ 4 * (A * shape r) ^ 2 := by
  have da r : a.vr 0 r = A * deriv shape r := by
    have h := (a.dr 0 r).deriv
    rw [ha] at h
    exact h.symm.trans (((shape_smooth.differentiable (by simp) r).hasDerivAt.const_mul A).deriv)
  have db r : b.vr 0 r = 0 := by simpa [hb] using (b.dr 0 r).deriv.symm
  have e r : energy a b 0 r = (A ^ 2 * quadratic r - A ^ 4 * quartic r) / 2 := by
    simp [energy, ha, hb, da, db, quadratic, quartic]; ring
  obtain ⟨hQ, hC, _⟩ := bump_terms
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [e]
    rw [integral_div, integral_sub (hQ.const_mul _) (hC.const_mul _),
      integral_const_mul, integral_const_mul]
  · simp [current, hb, db]
  · simp [moment, ha, hb]

/-- Some smooth finite-amplitude initial data have no regular radial evolution even
up to a fixed finite positive time. The amplitude and deadline are chosen before
quantifying over solutions. Thus a rate requiring evolution to arbitrarily late times
cannot exist for all initial data in the attractive model. -/
lemma exists_data_no_forward_evolution :
    ∃ A > (0 : ℝ), ∃ T > (0 : ℝ), ¬ ∃ a b : Part,
      (a.v 0 = fun r => A * shape r) ∧ b.v 0 = 0 ∧
      ∀ t ∈ Set.Icc 0 T, EquationAt a b t ∧ RegularAt a b t := by
  let Q := ∫ r, quadratic r
  let C := ∫ r, quartic r
  have hC : 0 < C := bump_terms.2.2
  let A := Real.sqrt ((|Q| + 1) / C)
  have hA : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hAC : A ^ 2 * C = |Q| + 1 := by
    rw [show A ^ 2 = _ from Real.sq_sqrt (div_nonneg (by positivity : 0 ≤ |Q| + 1) hC.le)]
    field_simp
  let E := (A ^ 2 * Q - A ^ 4 * C) / 2
  have he : E < 0 := by
    have hh : A ^ 2 * (Q - A ^ 2 * C) < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_pos hA) (by rw [hAC]; linarith [le_abs_self Q])
    dsimp [E]; nlinarith
  let J := ∫ r : ℝ, r ^ 4 * (A * shape r) ^ 2
  have hJ : 0 ≤ J := integral_nonneg (fun r => by positivity)
  let T := Real.sqrt ((J + 1) / (-2 * E))
  have hT : 0 < T := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  have hTE : T ^ 2 * (-2 * E) = J + 1 := by
    rw [show T ^ 2 = _ from Real.sq_sqrt (div_nonneg (by linarith : 0 ≤ J + 1) (by linarith))]
    field_simp [he.ne]
  refine ⟨A, hA, T, hT, ?_⟩
  rintro ⟨a, b, ha, hb, h⟩
  obtain ⟨he₀, hm₀, hj₀⟩ := initial_values ha hb
  have hv := virial_bound hT.le h
  rw [he₀, hm₀, hj₀] at hv
  change (∫ r, moment a b T r) ≤ J + 2 * T * 0 + 2 * E * T ^ 2 at hv
  have hn : 0 ≤ ∫ r, moment a b T r := integral_nonneg (fun r => by unfold moment; positivity)
  nlinarith

/-! ## E. Cartesian GP equation on the polar radial sector -/

/-- Squared radius in the Cartesian trap coordinates. -/
def radiusSq (x : Wave) : ℝ := ∑ i, x i ^ 2

/-- Cartesian Laplacian as the sum of the three pure second partial derivatives. -/
def cartLaplacian (f : Wave → ℝ) (x : Wave) : ℝ :=
  ∑ i : Fin 3, deriv (deriv (fun s : ℝ => f (x + EuclideanSpace.single i s))) 0

private lemma shifted_radius (x : Wave) (i : Fin 3) (s : ℝ) :
    radiusSq (x + EuclideanSpace.single i s) = radiusSq x + 2 * x i * s + s ^ 2 := by
  fin_cases i <;>
    simp [radiusSq, Fin.sum_univ_three, PiLp.add_apply, PiLp.single_apply] <;> ring

private lemma lap_radial (p : Part) (t : ℝ) (x : Wave) :
    cartLaplacian (fun y => p.v t (radiusSq y)) x =
      6 * p.vr t (radiusSq x) + 4 * radiusSq x * p.vrr t (radiusSq x) := by
  have axis (i : Fin 3) : deriv (deriv (fun s : ℝ =>
      p.v t (radiusSq (x + EuclideanSpace.single i s)))) 0 =
      2 * p.vr t (radiusSq x) + 4 * x i ^ 2 * p.vrr t (radiusSq x) := by
    let q (s : ℝ) := radiusSq x + 2 * x i * s + s ^ 2
    have hq s : HasDerivAt q (2 * x i + 2 * s) s := by
      unfold q
      refine HasDerivAt.congr_deriv (by differentiate_jet) ?_
      ring
    have h₁ : deriv (fun s => p.v t (radiusSq (x + EuclideanSpace.single i s))) =
        fun s => p.vr t (q s) * (2 * x i + 2 * s) := by
      funext s
      simp_rw [shifted_radius]
      exact ((p.dr t (q s)).comp s (hq s)).deriv
    have h₂ := (((p.drr t (q 0)).comp 0 (hq 0)).mul
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * x i))).deriv
    rw [h₁]
    convert h₂ using 1 <;> simp [q, Function.comp_def, Pi.mul_def]
    ring
  unfold cartLaplacian
  simp_rw [axis]
  simp [radiusSq, Fin.sum_univ_three]
  ring

/-- Pass from a smooth profile in squared radius to the signed radial coordinate. -/
def Part.radial (p : Part) : Part where
  v t r := p.v t (r ^ 2)
  vr t r := p.vr t (r ^ 2) * (2 * r)
  vrr t r := p.vrr t (r ^ 2) * (2 * r) ^ 2 + 2 * p.vr t (r ^ 2)
  vt t r := p.vt t (r ^ 2)
  vrt t r := p.vrt t (r ^ 2) * (2 * r)
  dr t r := by
    simpa [Function.comp_def, Pi.pow_def] using (p.dr t _).comp r ((hasDerivAt_id r).pow 2)
  drr t r := by
    convert ((p.drr t _).comp r ((hasDerivAt_id r).pow 2)).mul
      ((hasDerivAt_id r).const_mul 2) using 1 <;> simp [Function.comp_def, Pi.mul_def, Pi.pow_def]
    ring
  dt t r := p.dt t (r ^ 2)
  dtr t r := (p.dtr t _).mul_const _
  drt t r := by
    simpa [Function.comp_def, Pi.pow_def] using (p.drt t _).comp r ((hasDerivAt_id r).pow 2)

/-- Position-space spin-one GP equation along a polar radial field. The two real
Laplacians are Cartesian; the trap and the nonlinear terms use the library's spinor force. -/
def CartesianAt (g c : ℝ) (a b : Part) (t : ℝ) : Prop := ∀ x : Wave,
  let u := fun y : Wave => Complex.mk (a.v t (radiusSq y)) (b.v t (radiusSq y))
  Complex.mk (a.vt t (radiusSq x)) (b.vt t (radiusSq x)) =
    -Complex.I * (-Complex.mk (cartLaplacian (fun y => a.v t (radiusSq y)) x)
      (cartLaplacian (fun y => b.v t (radiusSq y)) x) / 2 + force (drive g c) t (polar u) 0 x)

private lemma from_cartesian {a b : Part} {g c t : ℝ} (h : CartesianAt g c a b t) :
    EquationAt a.radial b.radial t := by
  intro r hr
  let x : Wave := EuclideanSpace.single 0 r
  have hx : radiusSq x = r ^ 2 := by
    simp [x, radiusSq, PiLp.single_apply]
  have eq := h x
  have hsum : ∑ j, x j ^ 2 = r ^ 2 := hx
  simp only [polar_force, lap_radial, hx, hsum, polar, ite_true] at eq
  have hr' := congrArg Complex.re eq
  have hi' := congrArg Complex.im eq
  simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
    Complex.sq_norm, Complex.div_ofNat_re, Complex.div_ofNat_im] at hr' hi'
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, zero_div, zero_mul,
    add_zero, zero_sub] at hr' hi'
  dsimp [Part.radial]
  have cancel (v : ℝ) : 2 / r * (v * (2 * r)) = 4 * v := by field_simp; ring
  rw [cancel, cancel]
  constructor <;> nlinarith

/-- Smooth compactly supported polar initial data obstruct arbitrary-time observation
for the Cartesian trapped equation with any spin-contact and dipole strengths. -/
lemma exists_polar_data_no_cartesian_evolution (g c : ℝ) :
    ∃ A > (0 : ℝ), ∃ T > (0 : ℝ), ¬ ∃ a b : Part,
      (a.radial.v 0 = fun r => A * shape r) ∧ b.radial.v 0 = 0 ∧
      ∀ t ∈ Set.Icc 0 T, CartesianAt g c a b t ∧ RegularAt a.radial b.radial t := by
  obtain ⟨A, hA, T, hT, hn⟩ := exists_data_no_forward_evolution
  refine ⟨A, hA, T, hT, ?_⟩
  rintro ⟨a, b, ha, hb, h⟩
  exact hn ⟨a.radial, b.radial, ha, hb, fun t ht => ⟨from_cartesian (h t ht).1, (h t ht).2⟩⟩

/-- Initial polar orbital in ordinary three-dimensional space. -/
def initialOrbital (A : ℝ) (x : Wave) : ℝ := A * bump (radiusSq x)

lemma initialOrbital_smooth_compact (A : ℝ) :
    ContDiff ℝ ∞ (initialOrbital A) ∧ HasCompactSupport (initialOrbital A) := by
  constructor
  · have hcoord (i : Fin 3) : ContDiff ℝ ∞ (fun x : Wave => x i) :=
      (EuclideanSpace.proj i : Wave →L[ℝ] ℝ).contDiff
    have hd : ContDiff ℝ ∞ radiusSq := by unfold radiusSq; fun_prop
    exact contDiff_const.mul (bump.contDiff.comp hd)
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Wave) 2)
    intro x hx
    by_contra hn
    have hnorm : 2 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hn
    have hs : ‖x‖ ^ 2 = radiusSq x := by
      simpa only [radiusSq, Real.norm_eq_abs, sq_abs] using
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    have hbig : 2 ≤ radiusSq x := by nlinarith [sq_nonneg (‖x‖ - 1)]
    apply hx
    have hx' : bump (radiusSq x) = 0 := bump.zero_of_le_dist (by
      simpa [bump, Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ radiusSq x)] using hbig)
    simp [initialOrbital, hx']

/-! ## F. Homogeneous time-dependent Zeeman fields -/

open DipolarTensor DipolarZeemanFlow Matrix

/-- Spin vector transported from the first polar director by the physical Zeeman field. -/
def director (B : ℝ → Cartesian) (hc : Continuous B) (t : ℝ) : Cartesian :=
  transport B hc t ![1, 0, 0]

private lemma director_unit (B : ℝ → Cartesian) (hc : Continuous B) (t : ℝ) :
    ∑ j, director B hc t j ^ 2 = 1 := by
  simpa [director, dotProduct, Fin.sum_univ_three, sq] using
    transport_dot B hc ![1, 0, 0] ![1, 0, 0] t

/-- Complex scalar orbital represented by its real and imaginary radial profiles. -/
def orbital (a b : Part) (t : ℝ) (x : Wave) : ℂ :=
  ⟨a.v t (radiusSq x), b.v t (radiusSq x)⟩

private lemma orbital_dt (a b : Part) (t : ℝ) (x : Wave) :
    HasDerivAt (fun s => orbital a b s x) ⟨a.vt t (radiusSq x), b.vt t (radiusSq x)⟩ t := by
  have hh := ((a.dt t (radiusSq x)).ofReal_comp).add
    (((b.dt t (radiusSq x)).ofReal_comp).mul_const Complex.I)
  have he (u v : ℝ) : (u : ℂ) + (v : ℂ) * Complex.I = ⟨u, v⟩ := Complex.re_add_im ⟨u, v⟩
  simpa only [Function.comp_def, Pi.add_def, Pi.mul_def, he, orbital] using hh

/-- Complex Cartesian Laplacian applied componentwise to a spatial orbital. -/
def complexLaplacian (f : Wave → ℂ) (x : Wave) : ℂ :=
  ⟨cartLaplacian (fun y => (f y).re) x, cartLaplacian (fun y => (f y).im) x⟩

private lemma lap_mul_real (f : Wave → ℂ) (k : ℝ) (x : Wave) :
    complexLaplacian (fun y => f y * (k : ℂ)) x = complexLaplacian f x * (k : ℂ) := by
  apply Complex.ext <;> simp [complexLaplacian, cartLaplacian, Complex.mul_re, Complex.mul_im,
    deriv_mul_const_field', ← Finset.sum_mul]

/-- Full laboratory GP time derivative, including kinetic and spin forces, for the
moving real polar spinor. The field may rotate arbitrarily in both direction and magnitude. -/
def DrivenAt (B : ℝ → Cartesian) (hc : Continuous B) (g c : ℝ) (a b : Part) (t : ℝ) : Prop :=
  let ψ := fun s x i => orbital a b s x * (director B hc s i : ℂ)
  ∀ x i, HasDerivAt (fun s => ψ s x i) (-Complex.I *
    (-complexLaplacian (fun y => ψ t y i) x / 2 +
      force { drive g c with zeeman := B } t (ψ t) i x)) t

private lemma moving_force {d : Cartesian} (hd : ∑ j, d j ^ 2 = 1) (B : ℝ → Cartesian)
    (g c t : ℝ) (f : Wave → ℂ) (x : Wave) (i : Spin) :
    force { drive g c with zeeman := B } t (fun y j => f y * (d j : ℂ)) i x =
      ((radiusSq x / 2 - ‖f x‖ ^ 2 : ℝ) : ℂ) * (f x * (d i : ℂ)) +
      f x * ((DipolarSpinor.fieldCoupling DipolarSpinor.spinOne (B t)) *ᵥ
        (fun j => (d j : ℂ))) i := by
  have hn : (∑ j, ‖f x * (d j : ℂ)‖ ^ 2) = ‖f x‖ ^ 2 := by
    simp_rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← Finset.mul_sum, hd, mul_one]
  simp only [force, DipolarHarmonicTrap.interactionField, DipolarHarmonicTrap.polar_density, hn]
  simp [drive, radiusSq, Real.fourier_eq, Real.fourierInv_eq, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, sub_eq_add_neg]
  ring

private lemma driven_to_static {B : ℝ → Cartesian} {hc : Continuous B} {g c t : ℝ} {a b : Part}
    (h : DrivenAt B hc g c a b t) : CartesianAt g c a b t := by
  intro x
  let d := director B hc t
  have hunit := director_unit B hc t
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! he
    change ∑ j, d j ^ 2 = 1 at hunit
    simp [he] at hunit
  have hi' : (d i : ℂ) ≠ 0 := by exact_mod_cast hi
  let H := DipolarSpinor.fieldCoupling DipolarSpinor.spinOne (B t)
  have hz : HasDerivAt (fun s => (director B hc s i : ℂ))
      (-Complex.I * (H *ᵥ (fun j => (d j : ℂ))) i) t := by
    apply ((hasDerivAt_pi.mp (transport_deriv B hc ![1, 0, 0] t) i).ofReal_comp).congr_deriv
    simpa [H, d, director] using generator (B t) d 0 i
  have he := ((orbital_dt a b t x).mul hz).unique (h x i)
  rw [lap_mul_real, moving_force hunit] at he
  simp only [polar_force, polar, ite_true]
  apply mul_right_cancel₀ hi'
  change Complex.mk (a.vt t (radiusSq x)) (b.vt t (radiusSq x)) * (d i : ℂ) =
    (-Complex.I * (-complexLaplacian (orbital a b t) x / 2 +
      ((radiusSq x / 2 - ‖orbital a b t x‖ ^ 2 : ℝ) : ℂ) * orbital a b t x)) * (d i : ℂ)
  change Complex.mk _ _ * (d i : ℂ) + orbital a b t x * (-Complex.I *
    (H *ᵥ (fun j => (d j : ℂ))) i) = -Complex.I *
    (-(complexLaplacian (orbital a b t) x * (d i : ℂ)) / 2 +
    (((radiusSq x / 2 - ‖orbital a b t x‖ ^ 2 : ℝ) : ℂ) * (orbital a b t x * (d i : ℂ)) +
      orbital a b t x * (H *ᵥ (fun j => (d j : ℂ))) i)) at he
  linear_combination he

/-- The same finite-amplitude initial orbital and finite obstruction time work for every
continuous homogeneous Zeeman field, including periodic genuinely rotating fields. -/
lemma exists_data_no_driven_evolution (g c : ℝ) :
    ∃ A > (0 : ℝ), ∃ T > (0 : ℝ), ∀ (B : ℝ → Cartesian) (hc : Continuous B), ¬ ∃ a b : Part,
      (a.radial.v 0 = fun r => A * shape r) ∧ b.radial.v 0 = 0 ∧
      ∀ t ∈ Set.Icc 0 T, DrivenAt B hc g c a b t ∧ RegularAt a.radial b.radial t := by
  obtain ⟨A, hA, T, hT, hn⟩ := exists_polar_data_no_cartesian_evolution g c
  refine ⟨A, hA, T, hT, fun B hc => ?_⟩
  rintro ⟨a, b, ha, hb, h⟩
  exact hn ⟨a, b, ha, hb, fun t ht => ⟨driven_to_static (h t ht).1, (h t ht).2⟩⟩

/-- Existence of an all-time net kinetic heating rate on a regular radial polar
trajectory, measured with the three-dimensional Fourier kinetic energy from the library. -/
def HasPolarRate (B : ℝ → Cartesian) (hc : Continuous B) (g c : ℝ)
    (u₀ : Wave → ℝ) (rate : ℝ) : Prop :=
  ∃ (a b : Part) (v : ℝ → Spin → Profile),
    (∀ x, a.v 0 (radiusSq x) = u₀ x ∧ b.v 0 (radiusSq x) = 0) ∧
    (∀ t ≥ 0, DrivenAt B hc g c a b t ∧ RegularAt a.radial b.radial t ∧
      IsStrongAt { drive g c with zeeman := B }
        (fun s x i => orbital a b s x * (director B hc s i : ℂ)) v t) ∧
    Tendsto (fun t : ℝ => (kinetic (v t) - kinetic (v 0)) / t) atTop (𝓝 rate)

/-- No choice of real long-time heating rate works for these smooth finite-energy data.
The stronger finite-time obstruction does not require any Fourier assumptions. -/
lemma exists_smooth_data_without_heating_rate (g c : ℝ) :
    ∃ u₀ : Wave → ℝ, ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧ u₀ ≠ 0 ∧
      ∀ (B : ℝ → Cartesian) (hb : Continuous B), ¬ ∃ rate, HasPolarRate B hb g c u₀ rate := by
  obtain ⟨A, hA, T, _, hn⟩ := exists_data_no_driven_evolution g c
  obtain ⟨hs, hc⟩ := initialOrbital_smooth_compact A
  refine ⟨initialOrbital A, hs, hc, ?_, ?_⟩
  · intro hz
    have h₀ := congrFun hz (0 : Wave)
    have hb : bump 0 = 1 := bump.one_of_mem_closedBall (by simp [bump])
    simp [initialOrbital, radiusSq, hb, hA.ne'] at h₀
  · rintro B hB ⟨_, a, b, v, h₀, h, _⟩
    have hi (r : ℝ) := h₀ (EuclideanSpace.single (0 : Fin 3) r)
    simp [initialOrbital, radiusSq, PiLp.single_apply] at hi
    exact hn B hB ⟨a, b, funext fun r => (hi r).1, funext fun r => (hi r).2,
      fun t ht => ⟨(h t ht.1).1, (h t ht.1).2.1⟩⟩

end ColdAtoms.RadialVirialCollapse
