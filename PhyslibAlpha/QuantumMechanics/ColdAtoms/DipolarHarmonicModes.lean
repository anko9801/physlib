/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Physlib.QuantumMechanics.HarmonicOscillator.Eigenstates
public import PhyslibAlpha.Mathematics.Analysis.CompactPhaseRecurrence
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarHarmonicPhases
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarCircularHeating
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Product oscillator eigenstates in the continuum Bogoliubov spectrum

## i. Overview

Physlib's Cartesian Hermite eigenfunctions give square-integrable profiles in the
kinetic-energy measure. Their differential eigenvalue identities yield strong solutions
of the Fourier-space scalar equation in oscillator units.

## ii. Key results

- `stationary_packet` constructs the Cartesian Hermite eigenmodes.
- `hermite_mode` gives a strong longitudinal mode for any pair of Cartesian states.
- `hermite_energy_cluster_iff` identifies the cluster set of all levels above energy cutoffs.
- `hermite_subgroup_subset_spectrum` places this set in the full doubled return spectrum.

## iii. Table of contents

- A. Differential and Fourier representations
- B. Trapped eigenmodes

## iv. References

- `QuantumMechanics.HarmonicOscillator.eigenfunction_eq_prod_oneDim`.
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarHarmonicModes

open DipolarEuclidean DipolarKineticHeating DipolarCircularHeating DipolarPolarFloquet
open DipolarHarmonicTrap DipolarHarmonicPhases DipolarPolarModes
open DipolarTensor DipolarFloquetResolvent
open DipolarZeemanFlow Constants MeasureTheory Matrix Set LineDeriv SchwartzMap
open scoped FourierTransform SchwartzMap Topology NNReal ENNReal

local notation "S" => 𝓢(Wave, ℂ)

/-! ## A. Differential and Fourier representations -/

private def line (x : Wave) (j : Spin) (r : ℝ) : Wave := x + (r - x j) • axis j

private lemma line_eq (x : Wave) (j : Spin) (r : ℝ) :
    line x j r = WithLp.toLp 2 (Function.update x.ofLp j r) := by
  ext i
  by_cases h : i = j
  · subst i; simp [line, axis]
  · simp [line, axis, h]

private lemma line_partial (f : S) (x : Wave) (j : Spin) :
    deriv (fun r => f (line x j r)) = fun r => (∂_{axis j} f) (line x j r) := by
  funext r
  have h : HasDerivAt (line x j) (axis j) r := by
    unfold line
    simpa only [id_eq, one_smul] using
      ((((hasDerivAt_id r).sub_const (x j)).smul_const (axis j)).const_add x)
  exact ((f.differentiable.differentiableAt.hasFDerivAt.comp_hasDerivAt r h).deriv).trans
    (lineDerivOp_apply_eq_fderiv ..).symm

private lemma line_second (f : S) (x : Wave) (j : Spin) :
    deriv (deriv (fun r => f (WithLp.toLp 2 (Function.update x.ofLp j r)))) (x j) =
      (∂_{axis j} (∂_{axis j} f)) x := by
  simp_rw [← line_eq, line_partial]
  simp [line]

private def lapPart (f : S) : S := ((-1/2 : ℝ) : ℂ) • ∑ j : Spin, ∂_{axis j} (∂_{axis j} f)

private lemma lapPart_hat (f : S) (k : Wave) : 𝓕 (lapPart f) k = (dispersion k : ℂ) * 𝓕 f k := by
  have hn := PiLp.norm_sq_eq_of_L2 (fun _ : Spin => ℝ) k
  simp only [Real.norm_eq_abs, sq_abs] at hn
  have he : (dispersion k : ℝ) = 2 * Real.pi ^ 2 * ‖k‖ ^ 2 := Real.coe_toNNReal _ (by positivity)
  rw [show (dispersion k : ℂ) = ((dispersion k : ℝ) : ℂ) by rfl, he, hn]
  have hp (j : Spin) : (inner ℝ · (axis j)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (axis j)).hasTemperateGrowth
  have hder (j : Spin) (g : S) : 𝓕 (∂_{axis j} g) k =
      (2 * Real.pi * Complex.I) * (k j : ℝ) * 𝓕 g k := by
    rw [SchwartzMap.fourier_lineDerivOp_eq]
    simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply (hp j)]
    simp [axis, EuclideanSpace.inner_single_right, Complex.real_smul]
    ring
  simp [lapPart, Fin.sum_univ_three, hder]
  ring_nf
  simp [Complex.I_sq]

lemma mem_weighted (f : S) : MemLp (f : Wave → ℂ) 2 kineticMeasure := by
  apply (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mpr
  rw [kineticMeasure, integrable_withDensity_iff_integrable_smul
    (show Measurable dispersion by unfold dispersion; fun_prop)]
  have h := (f.integrable_pow_mul volume 2).const_mul
    (2 * Real.pi ^ 2 * ‖f.toBoundedContinuousFunction‖)
  change Integrable (fun k => (dispersion k : ℝ) * ‖f k‖ ^ 2) volume
  have hd : Continuous (fun k => (dispersion k : ℝ)) := by
    change Continuous (fun k : Wave => ((2 * Real.pi ^ 2 * ‖k‖ ^ 2).toNNReal : ℝ))
    fun_prop
  apply h.mono' ((hd.mul (f.continuous.norm.pow 2)).aestronglyMeasurable)
  filter_upwards with k
  have hb := f.toBoundedContinuousFunction.norm_coe_le_norm k
  change ‖f k‖ ≤ ‖f.toBoundedContinuousFunction‖ at hb
  change ‖(dispersion k : ℝ) * ‖f k‖ ^ 2‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [show (dispersion k : ℝ) = 2 * Real.pi ^ 2 * ‖k‖ ^ 2 from Real.coe_toNNReal _ (by positivity)]
  change _ ≤ 2 * Real.pi ^ 2 * ‖f.toBoundedContinuousFunction‖ * (‖k‖ ^ 2 * ‖f k‖)
  nlinarith only [mul_nonneg (show 0 ≤ 2 * Real.pi ^ 2 * ‖k‖ ^ 2 * ‖f k‖ by positivity)
    (sub_nonneg.mpr hb)]

/-- Fourier transform as a profile in the homogeneous kinetic-energy space. -/
def profile (f : S) : Profile := (mem_weighted (𝓕 f : S)).toLp (⇑(𝓕 f : S))

lemma profile_coe (f : S) : ⇑(profile f) =ᵐ[kineticMeasure] ⇑(𝓕 f : S) :=
  (mem_weighted (𝓕 f : S)).coeFn_toLp

/-! ## B. Trapped eigenmodes -/

/-- Choice of oscillator mass implementing `-Δ/2` after dividing the physical equation by ℏ. -/
def oscillator (d : Drive) (h : ∀ j, 0 < d.trap j) : QuantumMechanics.HarmonicOscillator 3 :=
  ⟨ℏ, ℏ_pos, d.trap, h⟩

/-- Cartesian Hermite product in the spatial coordinates of the GP equation. -/
def packet (Q : QuantumMechanics.HarmonicOscillator 3) (n : Spin → ℕ) : S :=
  compCLMOfContinuousLinearEquiv ℂ Space.basis.repr.symm.toContinuousLinearEquiv (Q.eigenfunction n)

lemma packet_apply (Q : QuantumMechanics.HarmonicOscillator 3) (n : Spin → ℕ) (x : Wave) :
    packet Q n x = orbital Q.oneDim n x :=
  Q.eigenfunction_eq_prod_oneDim n (Space.basis.repr.symm x)

private def pot (d : Drive) (f : S) : S :=
  ∑ j : Spin, ((d.trap j ^ 2 / 2 : ℝ) : ℂ) • position j (position j f)

private lemma pot_eq (d : Drive) (h₀ : d.densityContact = 0) (f : S) (x : Wave) :
    pot d f x = scalarForce d f x := by
  simp [pot, Fin.sum_univ_three, position_apply, scalarForce, h₀, Complex.real_smul]
  ring

/-- Angular frequency of a Cartesian level in oscillator units. -/
def frequency (d : Drive) (h : ∀ j, 0 < d.trap j) (n : Spin → ℕ) :=
  energy (oscillator d h).oneDim n / ℏ

private lemma packet_equation (d : Drive) (h : ∀ j, 0 < d.trap j) (n : Spin → ℕ) :
    let f := packet (oscillator d h) n
    lapPart f + pot d f = (frequency d h n : ℂ) • f := by
  intro f
  have hc (x : Wave) : hamiltonian (oscillator d h).oneDim f x =
      (energy (oscillator d h).oneDim n : ℂ) * f x := by
    have hf : ⇑f = orbital (oscillator d h).oneDim n := funext (packet_apply _ _)
    simpa only [hf] using orbital_eigen (oscillator d h).oneDim n x
  ext x
  have he := hc x
  simp only [hamiltonian, QuantumMechanics.OneDimension.HarmonicOscillator.schrodingerOperator,
    line_second, Function.update_eq_self, WithLp.toLp_ofLp,
    QuantumMechanics.HarmonicOscillator.oneDim, oscillator, Fin.sum_univ_three] at he
  simp [lapPart, pot, frequency, oscillator, Fin.sum_univ_three, position_apply, Complex.real_smul]
  field_simp [ℏ_ofReal_ne_zero] at he ⊢
  linear_combination he

/-- Every product Hermite state solves the stationary GP orbital equation in its weighted
Fourier space. All three trap frequencies may be independent. -/
lemma stationary_packet (d : Drive) (h : ∀ j, 0 < d.trap j) (h₀ : d.densityContact = 0)
    (n : Spin → ℕ) : let f := packet (oscillator d h) n
    IsStationary d (frequency d h n) f (profile f) := by
  intro f
  have he := packet_equation d h n
  change lapPart f + pot d f = (frequency d h n : ℂ) • f at he
  have hV : scalarForce d f = ⇑(pot d f) := funext fun x => (pot_eq d h₀ f x).symm
  refine ⟨f.integrable, hV ▸ (pot d f).integrable, profile_coe f, ?_⟩
  filter_upwards [profile_coe f] with k hk
  rw [hk, hV]
  change _ = _ + (𝓕 (pot d f) : S) k
  have hh := congrArg (fun g : S => (𝓕 g : S) k) he
  simpa only [FourierTransform.fourier_add, FourierTransform.fourier_smul, add_apply, smul_apply,
    smul_eq_mul, lapPart_hat] using hh.symm

lemma profile_ne_zero {f : S} (hf : f ≠ 0) : profile f ≠ 0 := by
  intro hz
  have ha : (fun k => (𝓕 f : S) k) =ᵐ[kineticMeasure] 0 :=
    (profile_coe f).symm.trans (hz ▸ Lp.coeFn_zero ℂ 2 kineticMeasure)
  change ∀ᵐ k ∂volume.withDensity (fun k => (dispersion k : ℝ≥0∞)), (𝓕 f : S) k = 0 at ha
  rw [ae_withDensity_iff (by unfold dispersion; fun_prop)] at ha
  have hk : ∀ᵐ k : Wave, k ≠ 0 := by simp [ae_iff]
  have hzero : ⇑(𝓕 f : S) =ᵐ[volume] 0 := by
    filter_upwards [ha, hk] with k he hne
    apply he
    simp [dispersion, Real.toNNReal_eq_zero, not_le,
      mul_pos (by positivity : 0 < 2 * Real.pi ^ 2) (sq_pos_of_pos (norm_pos_iff.mpr hne))]
  have he : (𝓕 f : S) = 0 := by
    ext k
    exact congrFun ((𝓕 f : S).continuous.ae_eq_iff_eq (μ := volume) continuous_zero |>.mp hzero) k
  exact hf (by simpa using congrArg (fun g : S => 𝓕⁻ g) he)

lemma packet_ne_zero (Q : QuantumMechanics.HarmonicOscillator 3) (n : Spin → ℕ) :
    packet Q n ≠ 0 := by
  intro he
  have hf : Q.eigenfunction n = 0 := by
    ext x
    have hh := congrArg (fun g : S => g (Space.basis.repr x)) he
    simpa [packet, compCLMOfContinuousLinearEquiv_apply] using hh
  have h := Q.eigenstates_orthonormal n n
  simp [QuantumMechanics.HarmonicOscillator.eigenstate_eq, hf] at h

/-- Every pair of Cartesian levels gives a strong longitudinal Floquet mode. -/
lemma hermite_mode (d : Drive) (h : ∀ j, 0 < d.trap j) (h₀ : d.densityContact = 0)
    (n m : Spin → ℕ) (hc : Continuous d.zeeman) {P : ℝ} (hP : 0 < P)
    (hp : Function.Periodic d.zeeman P) {v : Cartesian} (hv : v ⬝ᵥ v = 1)
    (hr : Function.Periodic (fun t => transport d.zeeman hc t v) P) :
    phase (frequency d h m - frequency d h n) P ∈ DipolarContinuumFloquet.pointSpectrum d
      (lifted d hc v (frequency d h n) (packet (oscillator d h) n)) P (phase (frequency d h n) P) :=
  longitudinal_mode h₀ (stationary_packet d h h₀ n) (stationary_packet d h h₀ m)
    (profile_ne_zero (packet_ne_zero _ _)) (profile_ne_zero (packet_ne_zero _ _)) hc hv hP hp hr

/-- Every continuous periodic spatially homogeneous field admits one director supporting
the entire family of longitudinal modes, simultaneously for every reference level. -/
lemma exists_hermite_mode_family (d : Drive) (h : ∀ j, 0 < d.trap j)
    (h₀ : d.densityContact = 0) (hc : Continuous d.zeeman) {P : ℝ}
    (hP : 0 < P) (hp : Function.Periodic d.zeeman P) :
    ∃ v : Cartesian, v ⬝ᵥ v = 1 ∧ Function.Periodic (fun t => transport d.zeeman hc t v) P ∧
      ∀ n m : Spin → ℕ, phase (frequency d h m - frequency d h n) P ∈
        DipolarContinuumFloquet.pointSpectrum d (lifted d hc v (frequency d h n)
          (packet (oscillator d h) n)) P (phase (frequency d h n) P) := by
  obtain ⟨v, hv, hr⟩ := exists_periodic_director d.zeeman hc hp
  exact ⟨v, hv, hr, fun n m => hermite_mode d h h₀ n m hc hP hp hv hr⟩

/-- The relative phase in turns for simultaneous Cartesian excitations. -/
lemma relative_turns (d : Drive) (h : ∀ j, 0 < d.trap j) (P : ℝ) (n m : Spin → ℕ) :
    ((turns (frequency d h (n + m) - frequency d h n) P : ℝ) : AddCircle (1 : ℝ)) =
      CompactPhaseRecurrence.sumHom
        (fun j => ((turns (d.trap j) P : ℝ) : AddCircle (1 : ℝ))) m := by
  simp only [CompactPhaseRecurrence.sumHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Fin.sum_univ_three, ← AddCircle.coe_nsmul, ← AddCircle.coe_add, nsmul_eq_mul]
  congr 1
  simp [turns, frequency, energy, oscillator, QuantumMechanics.HarmonicOscillator.oneDim,
    QuantumMechanics.OneDimension.HarmonicOscillator.eigenValue, Fin.sum_univ_three]
  field_simp [ℏ_ne_zero]
  ring

/-- Exact cluster set of longitudinal Hermite multipliers, in turns, as all three quantum
numbers become large together. This also applies when the trap spacings are commensurate. -/
lemma hermite_cluster_iff (d : Drive) (h : ∀ j, 0 < d.trap j) (P : ℝ)
    (n : Spin → ℕ) (z : AddCircle (1 : ℝ)) :
    MapClusterPt z Filter.atTop (fun m => ((turns (frequency d h (n + m) - frequency d h n)
      P : ℝ) : AddCircle (1 : ℝ))) ↔ z ∈ (AddSubgroup.closure
        (range fun j => ((turns (d.trap j) P : ℝ) : AddCircle (1 : ℝ)))).topologicalClosure := by
  simp_rw [relative_turns]
  exact CompactPhaseRecurrence.mapClusterPt_sum_iff _ _

private lemma frequency_atTop (d : Drive) (h : ∀ j, 0 < d.trap j) :
    Filter.Tendsto (frequency d h) Filter.atTop Filter.atTop := by
  have hf (m : Spin → ℕ) : frequency d h m = ∑ j, ((m j : ℝ) + 1 / 2) * d.trap j := by
    unfold frequency energy
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    simp [QuantumMechanics.OneDimension.HarmonicOscillator.eigenValue,
      QuantumMechanics.HarmonicOscillator.oneDim, oscillator, field]
  apply Filter.tendsto_atTop.mpr
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt (b / d.trap 0)
  filter_upwards [Filter.eventually_ge_atTop (fun _ : Spin => N)] with m hm
  rw [hf]
  apply le_trans _ (Finset.single_le_sum
    (f := fun j => ((m j : ℝ) + 1 / 2) * d.trap j)
    (fun j _ => mul_nonneg (by positivity) (h j).le) (Finset.mem_univ 0))
  have he : (N : ℝ) ≤ m 0 := by exact_mod_cast hm 0
  exact ((div_lt_iff₀ (h 0)).mp hN).le.trans
    (mul_le_mul_of_nonneg_right (by linarith) (h 0).le)

/-- Relative phase in turns between any two levels, including levels below the reference. -/
lemma relative_turns_sub (d : Drive) (h : ∀ j, 0 < d.trap j) (P : ℝ) (n m : Spin → ℕ) :
    let a (j : Spin) : AddCircle (1 : ℝ) := turns (d.trap j) P
    let f := CompactPhaseRecurrence.sumHom a
    ((turns (frequency d h m - frequency d h n) P : ℝ) : AddCircle (1 : ℝ)) = f m - f n := by
  intro a f
  have base (k : Spin → ℕ) : ((turns (frequency d h k - frequency d h 0) P : ℝ) :
      AddCircle (1 : ℝ)) = f k := by simpa [f, a] using relative_turns d h P 0 k
  rw [← base, ← base, ← AddCircle.coe_sub]
  congr 1
  unfold turns
  ring

/-- Exact cluster set of all relative Hermite phases when only the energy tends to infinity.
The reference state is arbitrary and individual quantum numbers can stay bounded. -/
lemma hermite_energy_cluster_iff (d : Drive) (h : ∀ j, 0 < d.trap j)
    (P : ℝ) (n : Spin → ℕ) (z : AddCircle (1 : ℝ)) :
    MapClusterPt z (Filter.comap (frequency d h) Filter.atTop)
      (fun m => ((turns (frequency d h m - frequency d h n) P : ℝ) : AddCircle (1 : ℝ))) ↔
      z ∈ (AddSubgroup.closure
        (range fun j => ((turns (d.trap j) P : ℝ) : AddCircle (1 : ℝ)))).topologicalClosure := by
  let a (j : Spin) : AddCircle (1 : ℝ) := turns (d.trap j) P
  let f := CompactPhaseRecurrence.sumHom a
  let H := (AddSubgroup.closure (range a)).topologicalClosure
  have hn : f n ∈ H := (AddSubgroup.closure _).le_topologicalClosure
    (CompactPhaseRecurrence.sumHom_mem a n)
  simp_rw [relative_turns_sub]
  rw [CompactPhaseRecurrence.mapClusterPt_sub_iff a
    (Filter.map_le_iff_le_comap.mp (frequency_atTop d h))]
  exact H.add_mem_cancel_right hn

/-- Exact finite cluster set when each trap direction has a commensurate period. -/
lemma hermite_commensurate_cluster (d : Drive) (h : ∀ j, 0 < d.trap j) (P : ℝ)
    (n : Spin → ℕ) (q : Spin → ℕ) (hq : ∀ j, 0 < q j)
    (ha : ∀ j, q j • (turns (d.trap j) P : AddCircle (1 : ℝ)) = 0) (z : AddCircle (1 : ℝ)) :
    MapClusterPt z Filter.atTop (fun m => ((turns (frequency d h (n + m) - frequency d h n)
      P : ℝ) : AddCircle (1 : ℝ))) ↔
      ∃ r : ∀ j, Fin (q j), ∑ j, (r j : ℕ) • (turns (d.trap j) P : AddCircle (1 : ℝ)) = z := by
  simp_rw [relative_turns]
  exact CompactPhaseRecurrence.mapClusterPt_sum_iff_residues _ q hq ha z

/-- The closed group of all joint high-level phases lies in the full return spectrum. -/
lemma hermite_subgroup_subset_spectrum (d : Drive) (h : ∀ j, 0 < d.trap j)
    (h₀ : d.densityContact = 0) (n : Spin → ℕ) (hc : Continuous d.zeeman)
    {P : ℝ} (hP : 0 < P) (hp : Function.Periodic d.zeeman P) {v : Cartesian}
    (hv : v ⬝ᵥ v = 1) (hr : Function.Periodic (fun t => transport d.zeeman hc t v) P)
    {D : X →L[ℝ] X} (hD : IsReturn d (lifted d hc v (frequency d h n)
      (packet (oscillator d h) n)) P (phase (frequency d h n) P) D) {z : AddCircle (1 : ℝ)}
    (hz : z ∈ (AddSubgroup.closure
      (range fun j => ((turns (d.trap j) P : ℝ) : AddCircle (1 : ℝ)))).topologicalClosure) :
    (z.toCircle : ℂ) ∈ spectrum ℂ (doubled D) := by
  have hcSet : IsClosed {w : AddCircle (1 : ℝ) | (w.toCircle : ℂ) ∈ spectrum ℂ (doubled D)} :=
    (spectrum.isClosed (doubled D)).preimage
      (continuous_subtype_val.comp (AddCircle.continuous_toCircle (T := (1 : ℝ))))
  apply hcSet.mem_of_mapClusterPt ((hermite_energy_cluster_iff d h P n z).mpr hz)
  apply Filter.Eventually.of_forall
  intro m
  have he (ω : ℝ) : (AddCircle.toCircle (turns ω P : AddCircle (1 : ℝ)) : ℂ) = phase ω P := by
    simpa [ladderPhase] using ladderPhase_coe ω P 1
  change (AddCircle.toCircle _ : ℂ) ∈ spectrum ℂ (doubled D)
  rw [he]
  exact longitudinal_spectrum hc hD (subset_closure (hermite_mode d h h₀ n m hc hP hp hv hr))

/-- For a concrete nonuniform Hermite background and an irrational spacing, every point of
the unit circle is in the full doubled spectrum of any bounded return representing the
strong evolution. There is no small-coupling restriction on spin contact or dipole strength. -/
lemma hermite_circle_subset_spectrum (d : Drive) (h : ∀ j, 0 < d.trap j)
    (h₀ : d.densityContact = 0) (n : Spin → ℕ) (a : Spin) (hc : Continuous d.zeeman)
    {P : ℝ} (hP : 0 < P) (hp : Function.Periodic d.zeeman P) {v : Cartesian}
    (hv : v ⬝ᵥ v = 1) (hr : Function.Periodic (fun t => transport d.zeeman hc t v) P)
    {D : X →L[ℝ] X} (hD : IsReturn d (lifted d hc v (frequency d h n)
      (packet (oscillator d h) n)) P (phase (frequency d h n) P) D)
    (hirr : Irrational (turns (d.trap a) P)) (z : Circle) : (z : ℂ) ∈ spectrum ℂ (doubled D) := by
  obtain ⟨y, rfl⟩ := (AddCircle.homeomorphCircle one_ne_zero).surjective z
  rw [AddCircle.homeomorphCircle_apply]
  apply hermite_subgroup_subset_spectrum d h h₀ n hc hP hp hv hr hD (z := y)
  apply (CompactPhaseRecurrence.mapClusterPt_sum_iff _ _).mp
  exact CompactPhaseRecurrence.mapClusterPt_sum_of_dense _ a
    (AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hirr)) y

end ColdAtoms.DipolarHarmonicModes
