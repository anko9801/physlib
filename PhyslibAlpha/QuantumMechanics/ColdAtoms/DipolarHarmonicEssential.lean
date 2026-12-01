/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.Mathematics.Analysis.FredholmSequence
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarHarmonicModes
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Fourier.LpSpace

/-!
# Fredholm essential spectrum of the longitudinal Hermite modes

## i. Overview

High-energy Hermite eigenmodes are orthogonal before embedding into the full doubled
amplitude space. Their embedded eigenvectors give separated singular sequences at every
cluster phase, even when the transverse variational dynamics is nonnormal.

## ii. Key results

- `hermite_not_isFredholm_add_compact` puts the phase group in the full essential spectrum.
- `infinite_eigenspace_of_period` gives infinite multiplicity when one spacing has finite order.
- `eqOn_longitudinal_span` proves equality of the restricted returns for all spin couplings.

## iii. Table of contents

- A. Ordinary momentum amplitudes
- B. Particle eigenvectors
- C. High-energy essential spectrum

## iv. References

- Physlib, `QuantumMechanics.HarmonicOscillator.eigenstates_orthonormal`.
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarHarmonicEssential

open DipolarEuclidean DipolarTensor DipolarKineticHeating DipolarFloquetResolvent
open DipolarPolarFloquet DipolarPolarModes DipolarZeemanFlow DipolarHarmonicModes
open DipolarHarmonicPhases MeasureTheory Filter Matrix SchwartzMap
open scoped FourierTransform SchwartzMap InnerProductSpace Topology ComplexConjugate

local notation "S" => 𝓢(Wave, ℂ)
local notation "Amp" => Wave →₂[(volume : Measure Wave)] ℂ

/-! ## A. Ordinary momentum amplitudes -/

/-- The ordinary square-integrable momentum amplitude of a Schwartz orbital. -/
def amplitude (f : S) : Amp := (𝓕 f : S).toLp 2 volume

lemma amplitude_orthonormal (Q : QuantumMechanics.HarmonicOscillator 3) :
    Orthonormal ℂ (fun n => amplitude (packet Q n)) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro n m
  have h := Q.eigenstates_orthonormal n m
  rw [← Submodule.coe_inner, QuantumMechanics.HarmonicOscillator.eigenstate,
    QuantumMechanics.HarmonicOscillator.eigenstate,
    QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule.schwartzEquiv_inner] at h
  have hp := (Space.basis (d := 3)).measurePreserving_repr_symm
  rw [← hp.integral_comp Space.basis.repr.symm.toHomeomorph.measurableEmbedding] at h
  rw [amplitude, amplitude, ← SchwartzMap.toLp_fourier_eq, ← SchwartzMap.toLp_fourier_eq,
    Lp.inner_fourier_eq, L2.inner_def]
  have hδ : (δ[n,m] : ℂ) = if n = m then 1 else 0 := by
    by_cases he : n = m <;> simp [KroneckerDelta.kroneckerDelta, he]
  rw [← hδ, ← h]
  apply integral_congr_ae
  filter_upwards [(packet Q n).coeFn_toLp 2 volume, (packet Q m).coeFn_toLp 2 volume]
    with x hn hm
  simp only [RCLike.inner_apply, hn, hm]
  exact mul_comm _ _

/-! ## B. Particle eigenvectors -/

/-- Scalar amplitudes with a fixed spatially uniform spin director. -/
def spinAmp (v : Cartesian) : Amp →L[ℂ] X :=
  ContinuousLinearMap.pi fun i => (v i : ℂ) • ContinuousLinearMap.id ℂ _

/-- Embed a scalar amplitude in the longitudinal particle component of the doubled space. -/
def particle (v : Cartesian) : Amp →L[ℂ] Doubled := (spinAmp v).prod 0

private lemma initial_rep (d : Drive) (hc : Continuous d.zeeman) (v : Cartesian) (ν : ℝ)
    (f : S) (c : ℂ) :
    Represents (c • spinAmp v (amplitude f))
      (fun i => coeff d hc v ν 0 i • (c • profile f)) := by
  intro i
  have lift {p : Wave → Prop} (h : ∀ᵐ k ∂volume, p k) : ∀ᵐ k ∂kineticMeasure, p k :=
    (withDensity_absolutelyContinuous _ _).ae_le h
  change ⇑(c • ((v i : ℂ) • amplitude f)) =ᵐ[kineticMeasure]
    ⇑(coeff d hc v ν 0 i • (c • profile f))
  filter_upwards [lift (Lp.coeFn_smul c ((v i : ℂ) • amplitude f)),
    lift (Lp.coeFn_smul (v i : ℂ) (amplitude f)), lift ((𝓕 f : S).coeFn_toLp 2 volume),
    Lp.coeFn_smul (coeff d hc v ν 0 i) (c • profile f), Lp.coeFn_smul c (profile f),
    profile_coe f] with k h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₄]
  simp only [Pi.smul_apply, h₂, h₅, smul_eq_mul, h₆, coeff, phase, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, one_mul, transport_zero]
  change (amplitude f) k = _ at h₃
  rw [h₃]
  ring

private lemma pack_particle (a : X) :
    pack (a, (-Complex.I) • a) = (2 : ℂ) • (a, (0 : X)) := by
  have hi : Complex.I • ((-Complex.I) • a) = a := by
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  unfold pack
  rw [hi, sub_self, map_zero]
  simp [two_smul]

/-- Every Cartesian orbital is an eigenvector of the bounded doubled return in the
longitudinal particle subspace, with its physical ordinary momentum amplitude. -/
lemma particle_eigen (d : Drive) (h : ∀ j, 0 < d.trap j) (h₀ : d.densityContact = 0)
    (n m : Spin → ℕ) (hc : Continuous d.zeeman) {P : ℝ} (hP : 0 < P)
    (hp : Function.Periodic d.zeeman P) {v : Cartesian} (hv : v ⬝ᵥ v = 1)
    (hr : Function.Periodic (fun t => transport d.zeeman hc t v) P)
    {D : X →L[ℝ] X} (hD : IsReturn d (lifted d hc v (frequency d h n)
      (packet (oscillator d h) n)) P (phase (frequency d h n) P) D) :
    let x := particle v (amplitude (packet (oscillator d h) m))
    doubled D x = phase (frequency d h m - frequency d h n) P • x := by
  intro x
  let f := packet (oscillator d h) m
  have hm := longitudinal_isMode h₀ (stationary_packet d h h₀ n) (stationary_packet d h h₀ m)
    (profile_ne_zero (packet_ne_zero _ _)) (profile_ne_zero (packet_ne_zero _ _)) hc hv hP hp hr
  have ha := initial_rep d hc v (frequency d h m) f 1
  simp only [one_smul] at ha
  have he := doubled_eigen_of_mode hD hm ha (initial_rep d hc v (frequency d h m) f (-Complex.I))
  rw [pack_particle, map_smul, smul_comm _ (2 : ℂ)] at he
  exact (smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0)) he

/-! ## C. High-energy essential spectrum -/

/-- The closed group of longitudinal high-energy phases belongs to the Fredholm essential
spectrum of the full doubled return, also after any compact perturbation. -/
lemma hermite_not_isFredholm_add_compact (d : Drive) (h : ∀ j, 0 < d.trap j)
    (h₀ : d.densityContact = 0) (n : Spin → ℕ) (hc : Continuous d.zeeman) {P : ℝ} (hP : 0 < P)
    (hp : Function.Periodic d.zeeman P) {v : Cartesian} (hv : v ⬝ᵥ v = 1)
    (hr : Function.Periodic (fun t => transport d.zeeman hc t v) P)
    {D : X →L[ℝ] X} (hD : IsReturn d (lifted d hc v (frequency d h n)
      (packet (oscillator d h) n)) P (phase (frequency d h n) P) D) {z : AddCircle (1 : ℝ)}
    (hz : z ∈ (AddSubgroup.closure
      (Set.range fun j => ((turns (d.trap j) P : ℝ) : AddCircle (1 : ℝ)))).topologicalClosure)
    (K : Doubled →L[ℂ] Doubled) (hK : IsCompactOperator K) :
    ¬ (algebraMap ℂ (Doubled →L[ℂ] Doubled) (z.toCircle : ℂ) - (doubled D + K)).IsFredholm := by
  let a (m : Spin → ℕ) := amplitude (packet (oscillator d h) m)
  have ho : Orthonormal ℂ a := amplitude_orthonormal _
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hall
    simp [dotProduct, hall] at hv
  refine FredholmSequence.not_isFredholm_shift_of_cluster (doubled D) (particle v ∘ a)
    (fun m => phase (frequency d h m - frequency d h n) P) (frequency d h)
    (C := ‖particle v‖) (δ := ‖(v i : ℂ)‖) ?_ ?_ ?_ ?_ ?_ K hK
  · intro m
    simpa [Function.comp_def, ho.norm_eq_one m] using (particle v).le_opNorm (a m)
  · exact norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hi)
  · intro m k hmk
    have hmk' := norm_sub_sq (𝕜 := ℂ) (a m) (a k)
    simp only [ho.norm_eq_one, orthonormal_iff_ite.mp ho, hmk, ite_false] at hmk'
    have hd : 1 ≤ ‖a m - a k‖ := by
      simp at hmk'
      nlinarith [norm_nonneg (a m - a k)]
    rw [dist_eq_norm]
    change _ ≤ ‖particle v (a m) - particle v (a k)‖
    rw [← map_sub]
    calc
      _ ≤ ‖(v i : ℂ)‖ * ‖a m - a k‖ := le_mul_of_one_le_right (norm_nonneg _) hd
      _ = ‖spinAmp v (a m - a k) i‖ := (norm_smul _ _).symm
      _ ≤ ‖spinAmp v (a m - a k)‖ := norm_le_pi_norm _ i
      _ ≤ ‖particle v (a m - a k)‖ := le_max_left _ _
  · exact fun m => particle_eigen d h h₀ n m hc hP hp hv hr hD
  · have hz' := (hermite_energy_cluster_iff d h P n z).mpr hz
    have he (ω : ℝ) : (AddCircle.toCircle (turns ω P : AddCircle (1 : ℝ)) : ℂ) = phase ω P := by
      simpa [ladderPhase] using ladderPhase_coe ω P 1
    have hc' : Continuous (fun w : AddCircle (1 : ℝ) => (w.toCircle : ℂ)) :=
      continuous_subtype_val.comp (AddCircle.continuous_toCircle (T := (1 : ℝ)))
    simpa only [Function.comp_def, he] using hz'.continuousAt_comp hc'.continuousAt

/-- The closed group of longitudinal high-energy phases belongs to the Fredholm essential
spectrum of the full doubled return. This includes finite-order phases. -/
lemma hermite_not_isFredholm (d : Drive) (h : ∀ j, 0 < d.trap j) (h₀ : d.densityContact = 0)
    (n : Spin → ℕ) (hc : Continuous d.zeeman) {P : ℝ} (hP : 0 < P)
    (hp : Function.Periodic d.zeeman P) {v : Cartesian} (hv : v ⬝ᵥ v = 1)
    (hr : Function.Periodic (fun t => transport d.zeeman hc t v) P)
    {D : X →L[ℝ] X} (hD : IsReturn d (lifted d hc v (frequency d h n)
      (packet (oscillator d h) n)) P (phase (frequency d h n) P) D) {z : AddCircle (1 : ℝ)}
    (hz : z ∈ (AddSubgroup.closure
      (Set.range fun j => ((turns (d.trap j) P : ℝ) : AddCircle (1 : ℝ)))).topologicalClosure) :
    ¬ (algebraMap ℂ (Doubled →L[ℂ] Doubled) (z.toCircle : ℂ) - doubled D).IsFredholm := by
  simpa using hermite_not_isFredholm_add_compact d h h₀ n hc hP hp hv hr hD hz 0
    (isCompactOperator_zero : IsCompactOperator (0 : Doubled → Doubled))

/-- An irrational spacing forces the entire unit circle into the full essential spectrum. -/
lemma circle_not_isFredholm (d : Drive) (h : ∀ j, 0 < d.trap j)
    (h₀ : d.densityContact = 0) (n : Spin → ℕ) (hc : Continuous d.zeeman)
    {P : ℝ} (hP : 0 < P) (hp : Function.Periodic d.zeeman P) {v : Cartesian}
    (hv : v ⬝ᵥ v = 1) (hr : Function.Periodic (fun t => transport d.zeeman hc t v) P)
    {D : X →L[ℝ] X} (hD : IsReturn d (lifted d hc v (frequency d h n)
      (packet (oscillator d h) n)) P (phase (frequency d h n) P) D)
    (a : Spin) (hirr : Irrational (turns (d.trap a) P)) (z : Circle) :
    ¬ (algebraMap ℂ (Doubled →L[ℂ] Doubled) (z : ℂ) - doubled D).IsFredholm := by
  obtain ⟨y, rfl⟩ := (AddCircle.homeomorphCircle one_ne_zero).surjective z
  rw [AddCircle.homeomorphCircle_apply]
  apply hermite_not_isFredholm d h h₀ n hc hP hp hv hr hD (z := y)
  apply (CompactPhaseRecurrence.mapClusterPt_sum_iff _ _).mp
  exact CompactPhaseRecurrence.mapClusterPt_sum_of_dense _ a
    (AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hirr)) y

/-- A finite-order spacing in any one direction gives infinite geometric multiplicity
to every longitudinal orbital multiplier, including when other spacings are irrational. -/
lemma infinite_eigenspace_of_period (d : Drive) (h : ∀ j, 0 < d.trap j)
    (h₀ : d.densityContact = 0) (n m : Spin → ℕ) (hc : Continuous d.zeeman)
    {P : ℝ} (hP : 0 < P) (hp : Function.Periodic d.zeeman P) {v : Cartesian}
    (hv : v ⬝ᵥ v = 1) (hr : Function.Periodic (fun t => transport d.zeeman hc t v) P)
    {D : X →L[ℝ] X} (hD : IsReturn d (lifted d hc v (frequency d h n)
      (packet (oscillator d h) n)) P (phase (frequency d h n) P) D)
    (i : Spin) {q : ℕ} (hq : 0 < q) (hper : q • (turns (d.trap i) P : AddCircle (1 : ℝ)) = 0) :
    ¬ FiniteDimensional ℂ (Module.End.eigenspace (doubled D).toLinearMap
      (phase (frequency d h m - frequency d h n) P)) := by
  let j (k : ℕ) := level m i (k * q)
  have hinj : Function.Injective j := by
    intro k l hkl
    exact Nat.eq_of_mul_eq_mul_right hq (by simpa [j, level] using congrFun hkl i)
  let z := phase (frequency d h m - frequency d h n) P
  have hphase (k : ℕ) : phase (frequency d h (j k) - frequency d h n) P = z := by
    have he := energy_level (oscillator d h).oneDim m i (k * q)
    change (_ - _) / Constants.ℏ = ((k*q : ℕ) : ℝ) * d.trap i at he
    rw [sub_div] at he
    have hf : frequency d h (j k) - frequency d h n =
        frequency d h m - frequency d h n + ((k*q : ℕ) : ℝ) * d.trap i := by
      unfold frequency j; linarith
    have hone : phase (((k*q : ℕ) : ℝ) * d.trap i) P = 1 := by
      rw [← ladderPhase_coe, ladderPhase, Nat.mul_comm k q, mul_nsmul, hper, nsmul_zero]
      simp
    rw [hf]
    simpa [phase, Complex.ofReal_add, mul_add, Complex.exp_add, z] using
      hone
  let A (k : ℕ) := amplitude (packet (oscillator d h) (j k))
  have ha : LinearIndependent ℂ A :=
    (amplitude_orthonormal (oscillator d h)).linearIndependent.comp j hinj
  have hJ : Function.Injective (particle v) := by
    obtain ⟨b, hb⟩ : ∃ b, v b ≠ 0 := by
      by_contra! hz; simp [dotProduct, hz] at hv
    intro x y he
    exact (smul_right_injective _ (Complex.ofReal_ne_zero.mpr hb))
      (congrArg (fun p : Doubled => p.1 b) he)
  let V := Module.End.eigenspace (doubled D).toLinearMap z
  let w (k : ℕ) : V := ⟨particle v (A k), Module.End.mem_eigenspace_iff.mpr (by
    change doubled D (particle v (A k)) = z • particle v (A k)
    rw [← hphase k]
    exact particle_eigen d h h₀ n (j k) hc hP hp hv hr hD)⟩
  have hw : LinearIndependent ℂ w := LinearIndependent.of_comp V.subtype
    (ha.map' (particle v).toLinearMap (LinearMap.ker_eq_bot.mpr hJ))
  intro hV
  exact (not_lt_of_ge hw.aleph0_le_rank) (Module.rank_lt_aleph0 ℂ V)

/-- Changing both spin interaction strengths leaves the return identical on the closed
complex span of the longitudinal particle amplitudes. -/
lemma eqOn_longitudinal_span (d : Drive) (h : ∀ j, 0 < d.trap j) (h₀ : d.densityContact = 0)
    (n : Spin → ℕ) (hc : Continuous d.zeeman) {P : ℝ} (hP : 0 < P)
    (hp : Function.Periodic d.zeeman P) {v : Cartesian} (hv : v ⬝ᵥ v = 1)
    (hr : Function.Periodic (fun t => transport d.zeeman hc t v) P)
    {D F : X →L[ℝ] X} (c g : ℝ)
    (hD : IsReturn d (lifted d hc v (frequency d h n)
      (packet (oscillator d h) n)) P (phase (frequency d h n) P) D)
    (hF : IsReturn {d with spinContact := c, dipole := g} (lifted d hc v (frequency d h n)
      (packet (oscillator d h) n)) P (phase (frequency d h n) P) F) :
    Set.EqOn (doubled D) (doubled F) (closure (Submodule.span ℂ
      (Set.range fun m => particle v (amplitude (packet (oscillator d h) m))) : Set Doubled)) := by
  apply ContinuousLinearMap.eqOn_closure_span
  rintro _ ⟨m, rfl⟩
  exact (particle_eigen d h h₀ n m hc hP hp hv hr hD).trans
    (particle_eigen {d with spinContact := c, dipole := g} h h₀ n m hc hP hp hv hr hF).symm

end ColdAtoms.DipolarHarmonicEssential
