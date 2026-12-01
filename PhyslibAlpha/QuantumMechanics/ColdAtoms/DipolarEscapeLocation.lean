/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.Mathematics.Analysis.SquareDensity
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarCircularHeating

/-!
# Spatial location of kinetic escape at critical rotation

## i. Overview

A bounded covariant kinetic energy controls the discrepancy between the local laboratory kinetic
energy and the transverse trap energy in the integral norm. Along an escaping orbit the
normalized energy distributions agree asymptotically, even on time-dependent observation sets.

## ii. Key results

- `critical_density_discrepancy` gives an integral estimate on a single trajectory.
- `critical_escape_distribution` identifies the spatial distribution of every divergent sequence.
- `critical_local_heating_zero` gives zero heating in subdiffusively growing cylinders.
- `critical_normal_kinetic_le` bounds every velocity projection orthogonal to rigid rotation.

## iii. Table of contents

- A. Local energies
- B. Critical trajectories

## iv. References

- `ColdAtoms.DipolarCircularHeating.critical_magneticKinetic_le` bounds the covariant momentum.
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarEscapeLocation

open DipolarEuclidean DipolarKineticHeating ContactKineticHeating DipolarMixedHeating
open DipolarCircularHeating MeasureTheory Matrix Set Filter
open scoped SchwartzMap Topology InnerProductSpace

local notation "S" => 𝓢(Wave, ℂ)

/-! ## A. Local energies -/

private abbrev Index := Spin × Spin

private def momenta (f : Spin → S) (ij : Index) := momentum ij.2 (f ij.1)

private def rigid (Ω : ℝ) (f : Spin → S) (ij : Index) : S :=
  ![-(Ω • position 1 (f ij.1)), Ω • position 0 (f ij.1), 0] ij.2

/-- Spatial laboratory kinetic-energy density, summed over spin and gradient components. -/
def kineticDensity (f : Spin → S) (x : Wave) :=
  SquareDensity.energy (fun ij : Spin × Spin => momentum ij.2 (f ij.1) x)

private lemma density_integrable {ι : Type*} [Fintype ι] (g : ι → S) :
    Integrable (fun x => SquareDensity.energy (fun i => g i x)) := by
  apply Integrable.div_const
  apply integrable_finsetSum
  intro i _
  simpa only [← real_inner_self_eq_norm_sq] using integrable_pair (g i) (g i)

private lemma density_integral (g : Index → S) :
    (∫ x, SquareDensity.energy (fun i => g i x)) =
      (∑ i, ∑ j, ‖(g (i,j)).toLp 2 volume‖ ^ 2) / 2 := by
  unfold SquareDensity.energy
  rw [integral_div, integral_finsetSum, Fintype.sum_prod_type]
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simpa only [real_inner_self_eq_norm_sq] using (pair_lp (g (i,j)) (g (i,j))).symm
  · intro i _
    simpa only [← real_inner_self_eq_norm_sq] using integrable_pair (g i) (g i)

private lemma rigid_density (Ω : ℝ) (f : Spin → S) (x : Wave) :
    SquareDensity.energy (fun ij => rigid Ω f ij x) =
      transverse Ω x * ∑ i, ‖f i x‖ ^ 2 := by
  simp [SquareDensity.energy, Fintype.sum_prod_type, Fin.sum_univ_three, rigid,
    position_apply, mul_pow, sq_abs, transverse]
  ring

private lemma defect_integral (Ω : ℝ) (f : Spin → S) :
    (∫ x, SquareDensity.energy ((fun ij => momenta f ij x) - (fun ij => rigid Ω f ij x))) =
      magneticKinetic Ω f := by
  have h := density_integral (fun ij => momenta f ij - rigid Ω f ij)
  apply h.trans
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  let emb := SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure Wave)
  change (∑ j : Spin, ‖emb (momentum j (f i) - rigid Ω f (i,j))‖ ^ 2) / 2 = _
  simp [Fin.sum_univ_three, rigid, map_sub]
  rfl

private lemma integral_kineticDensity {d : Drive} (p : Trajectory d) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, kineticDensity (p.orbital t) x) = kinetic (p.u t) := by
  rw [kinetic_gradient p ht]
  unfold kineticDensity SquareDensity.energy
  rw [integral_div, integral_finsetSum, Fintype.sum_prod_type, Finset.sum_div]
  intro i _
  simpa only [← real_inner_self_eq_norm_sq] using integrable_pair _ _

/-! ## B. Critical trajectories -/

variable {d : Drive} (p : Trajectory d) (hax : d.trap 1 = d.trap 0)
  {Ω : ℝ} {B : DipolarTensor.Cartesian}
  (hB : ∀ s, d.zeeman s = DipolarUniformSpinStability.rotate (Ω * s) B)
  (hν : 0 < d.trap 0) (hcrit : |Ω| = d.trap 0) (hc : 0 ≤ d.densityContact)
  (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))

include hax hB hν hcrit hc hs

/-- A finite-time bound on the local density discrepancy in the integral norm. -/
lemma critical_density_discrepancy {t ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε) :
    (∫ x, |kineticDensity (p.orbital t) x - transverse Ω x * density (p.wave t) x|) ≤
      ε * kinetic (p.u t) + (1 + ε⁻¹) * (jacobi p Ω 0 + mass p 0 * (fieldSize B + |Ω|)) := by
  let f := p.orbital t
  have hd := SquareDensity.integral_abs_sub_le he (density_integrable (momenta f))
    (density_integrable (rigid Ω f)) (density_integrable (fun ij => momenta f ij - rigid Ω f ij))
  have hr (x : Wave) : SquareDensity.energy (fun ij => rigid Ω f ij x) =
      transverse Ω x * density (p.wave t) x := by simp [rigid_density, density, f, p.wave_eq]
  change (∫ x, |kineticDensity f x - SquareDensity.energy (fun ij => rigid Ω f ij x)|) ≤
    ε * (∫ x, kineticDensity f x) + (1 + ε⁻¹) *
    (∫ x, SquareDensity.energy ((fun ij => momenta f ij x) - fun ij => rigid Ω f ij x)) at hd
  simp only [hr, defect_integral, f, integral_kineticDensity p ht] at hd
  exact hd.trans (by gcongr; exact critical_magneticKinetic_le p hax hB hν hcrit hc hs ht)

/-- Along arbitrary nets of forward times with diverging kinetic energy, the spatial kinetic
density and transverse trap density divided by the laboratory kinetic energy approach each
other in the integral norm. -/
lemma critical_escape_distribution {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    (ht : ∀ᶠ j in l, 0 ≤ t j) (hK : Tendsto (fun j => kinetic (p.u (t j))) l atTop) :
    Tendsto (fun j => (∫ x, |kineticDensity (p.orbital (t j)) x -
      transverse Ω x * density (p.wave (t j)) x|) / kinetic (p.u (t j))) l (𝓝 0) := by
  apply SquareDensity.tendsto_relative_discrepancy
    (D := fun _ => jacobi p Ω 0 + mass p 0 * (fieldSize B + |Ω|))
    (hK.eventually (eventually_gt_atTop 0))
    (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    (tendsto_const_nhds.div_atTop hK)
  intro ε he
  filter_upwards [ht] with j hj using critical_density_discrepancy p hax hB hν hcrit hc hs hj he

/-- Uniform bound inside any measurable region where the transverse potential is at most
`A`. The region may extend to infinity along the rotation axis. -/
lemma critical_local_kinetic_le {t A : ℝ} (ht : 0 ≤ t) (hA : 0 ≤ A)
    {U : Set Wave} (hU : MeasurableSet U) (hu : ∀ x ∈ U, transverse Ω x ≤ A) :
    (∫ x in U, kineticDensity (p.orbital t) x) ≤ 2 * A * mass p 0 +
      2 * (jacobi p Ω 0 + mass p 0 * (fieldSize B + |Ω|)) := by
  let f := p.orbital t
  let D := fun x => SquareDensity.energy ((fun ij => momenta f ij x) - fun ij => rigid Ω f ij x)
  have hd : Integrable D := density_integrable (fun ij => momenta f ij - rigid Ω f ij)
  have hn : Integrable (density (p.wave t)) := by
    unfold density
    apply integrable_finsetSum
    intro i _
    simpa only [f, p.wave_eq, real_inner_self_eq_norm_sq] using integrable_pair (f i) (f i)
  have hρ x : 0 ≤ density (p.wave t) x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hi := (hn.const_mul (2 * A)).add (hd.const_mul 2)
  have hx (x : Wave) (hx : x ∈ U) : kineticDensity f x ≤
      2 * A * density (p.wave t) x + 2 * D x := by
    have h := SquareDensity.energy_le_two_mul_add (fun ij => momenta f ij x)
      (fun ij => rigid Ω f ij x)
    rw [rigid_density] at h
    change kineticDensity f x ≤ 2 * (transverse Ω x * ∑ i, ‖f i x‖ ^ 2) + 2 * D x at h
    have he : (∑ i, ‖f i x‖ ^ 2) = density (p.wave t) x := by simp [density, f, p.wave_eq]
    rw [he] at h
    linarith only [h, mul_le_mul_of_nonneg_right (hu x hx) (hρ x)]
  have hpart := setIntegral_mono_on (density_integrable (momenta f)).integrableOn
    hi.integrableOn hU hx
  have hwhole := setIntegral_le_integral (s := U) hi (ae_of_all _ fun x =>
    add_nonneg (mul_nonneg (by positivity) (hρ x)) (mul_nonneg (by norm_num)
      (SquareDensity.energy_nonneg _)))
  have h := hpart.trans hwhole
  simp only [Pi.add_apply, integral_add (hn.const_mul _) (hd.const_mul _), integral_const_mul,
    ← mass_integral p t, mass_conserved p ht] at h
  have hm : (∫ x, D x) ≤ _ := (defect_integral Ω f).le.trans
    (critical_magneticKinetic_le p hax hB hν hcrit hc hs ht)
  change (∫ x in U, kineticDensity f x) ≤ 2 * A * mass p 0 + 2 * (∫ x, D x) at h
  linarith only [h, hm]

/-- Local kinetic energy is lower order than any diverging scale if the transverse
potential on the observation region is lower order than that scale. -/
lemma critical_local_kinetic_sublinear {ι : Type*} {l : Filter ι} {t A scale : ι → ℝ}
    {U : ι → Set Wave} (ht : ∀ᶠ j in l, 0 ≤ t j) (hg : Tendsto scale l atTop)
    (hA : ∀ᶠ j in l, 0 ≤ A j) (hU : ∀ j, MeasurableSet (U j))
    (hu : ∀ᶠ j in l, ∀ x ∈ U j, transverse Ω x ≤ A j)
    (hsmall : Tendsto (fun j => A j / scale j) l (𝓝 0)) :
    Tendsto (fun j => (∫ x in U j, kineticDensity (p.orbital (t j)) x) / scale j) l (𝓝 0) := by
  let C := 2 * (jacobi p Ω 0 + mass p 0 * (fieldSize B + |Ω|))
  have hz : Tendsto (fun j => C / scale j) l (𝓝 0) := tendsto_const_nhds.div_atTop hg
  have hub := (hsmall.const_mul (2 * mass p 0)).add hz
  simp only [mul_zero, add_zero] at hub
  have hpos := hg.eventually (eventually_gt_atTop 0)
  apply squeeze_zero' _ _ hub
  · filter_upwards [hpos] with j hj using
      div_nonneg (integral_nonneg fun _ => SquareDensity.energy_nonneg _) hj.le
  · filter_upwards [ht, hA, hu, hpos] with j hj ha hu hk
    calc
      _ ≤ (2 * A j * mass p 0 + C) / scale j := div_le_div_of_nonneg_right
        (critical_local_kinetic_le p hax hB hν hcrit hc hs hj ha (hU j) hu) hk.le
      _ = _ := by ring

/-- The net heating rate in a moving region is zero if its squared transverse radius is
sublinear in elapsed time. No global heating rate or kinetic escape is assumed. -/
lemma critical_local_heating_zero {A : ℝ → ℝ} {U : ℝ → Set Wave}
    (hA : ∀ᶠ t in atTop, 0 ≤ A t) (hU : ∀ t, MeasurableSet (U t))
    (hu : ∀ᶠ t in atTop, ∀ x ∈ U t, transverse Ω x ≤ A t)
    (hsmall : Tendsto (fun t => A t / t) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => ((∫ x in U t, kineticDensity (p.orbital t) x) -
      ∫ x in U 0, kineticDensity (p.orbital 0) x) / t) atTop (𝓝 0) := by
  have h := critical_local_kinetic_sublinear p hax hB hν hcrit hc hs
    (eventually_ge_atTop (0 : ℝ)) tendsto_id hA hU hu hsmall
  simpa only [id_eq, sub_div, sub_zero] using h.sub
    (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun t : ℝ => (∫ x in U 0, kineticDensity (p.orbital 0) x) / t) atTop (𝓝 0))

/-- Along kinetic escape the fraction outside any moving detector tends to one if the
maximum transverse potential on the detector grows sublinearly in the kinetic energy. -/
lemma critical_escape_outside {ι : Type*} {l : Filter ι} {t A : ι → ℝ} {U : ι → Set Wave}
    (ht : ∀ᶠ j in l, 0 ≤ t j) (hK : Tendsto (fun j => kinetic (p.u (t j))) l atTop)
    (hA : ∀ᶠ j in l, 0 ≤ A j) (hU : ∀ j, MeasurableSet (U j))
    (hu : ∀ᶠ j in l, ∀ x ∈ U j, transverse Ω x ≤ A j)
    (hsmall : Tendsto (fun j => A j / kinetic (p.u (t j))) l (𝓝 0)) :
    Tendsto (fun j => (∫ x in (U j)ᶜ, kineticDensity (p.orbital (t j)) x) /
      kinetic (p.u (t j))) l (𝓝 1) := by
  have hin := critical_local_kinetic_sublinear p hax hB hν hcrit hc hs ht hK hA hU hu hsmall
  have hpos := hK.eventually (eventually_gt_atTop 0)
  have hlim := hin.const_sub 1
  rw [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [ht, hpos] with j hj hk
  have he := integral_add_compl (hU j) (density_integrable (momenta (p.orbital (t j))))
  change (∫ x in U j, kineticDensity (p.orbital (t j)) x) +
    (∫ x in (U j)ᶜ, kineticDensity (p.orbital (t j)) x) =
      ∫ x, kineticDensity (p.orbital (t j)) x at he
  rw [integral_kineticDensity p hj] at he
  change 1 - _ / kinetic (p.u (t j)) = _
  field_simp [hk.ne']
  linarith only [he]

/-- For any measurable field of directions orthogonal to local azimuthal motion, the
projected laboratory kinetic energy stays bounded globally. The choice may vary in space
and can be made independently at every time. -/
lemma critical_normal_kinetic_le {t : ℝ} (ht : 0 ≤ t) (v : Wave → Spin → ℝ) (hv : Measurable v)
    (hunit : ∀ x, ∑ j, v x j ^ 2 ≤ 1) (hnormal : ∀ x, v x 0 * x 1 = v x 1 * x 0) :
    (∫ x, SquareDensity.energy (fun i => ∑ j, v x j • momentum j (p.orbital t i) x)) ≤
      jacobi p Ω 0 + mass p 0 * (fieldSize B + |Ω|) := by
  let f := p.orbital t
  let D := fun x => SquareDensity.energy ((fun ij => momenta f ij x) - fun ij => rigid Ω f ij x)
  let L := fun x => SquareDensity.energy (fun i => ∑ j, v x j • momentum j (f i) x)
  have hd : Integrable D := density_integrable (fun ij => momenta f ij - rigid Ω f ij)
  have hv' (j : Spin) : Measurable (fun x => v x j) := (measurable_pi_apply j).comp hv
  have hm : Measurable L := by
    dsimp [L, SquareDensity.energy]
    fun_prop
  have hpt (x : Wave) : L x ≤ D x := by
    have hr (i : Spin) : (∑ j, v x j • rigid Ω f (i,j) x) = 0 := by
      simp [Fin.sum_univ_three, rigid, position_apply]
      have h := congrArg Complex.ofReal (hnormal x)
      push_cast at h
      linear_combination -(Ω : ℂ) * (f i x) * h
    dsimp only [L, D, SquareDensity.energy]
    rw [Fintype.sum_prod_type]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Finset.sum_le_sum
    intro i _
    have h := SquareDensity.norm_sum_smul_sq_le (v x)
      (fun j => momentum j (f i) x - rigid Ω f (i,j) x) (hunit x)
    simpa only [Pi.sub_apply, momenta, smul_sub, Finset.sum_sub_distrib, hr, sub_zero] using h
  have hi := hd.mono' hm.aestronglyMeasurable (ae_of_all _ fun x =>
    (abs_of_nonneg (SquareDensity.energy_nonneg _)).le.trans (hpt x))
  exact (integral_mono hi hd hpt).trans ((defect_integral Ω f).le.trans
    (critical_magneticKinetic_le p hax hB hν hcrit hc hs ht))

end ColdAtoms.DipolarEscapeLocation
