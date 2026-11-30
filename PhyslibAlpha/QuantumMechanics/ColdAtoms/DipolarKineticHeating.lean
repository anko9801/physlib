/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarHarmonicTrap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Kinetic work in a driven three-dimensional dipolar condensate

The spinor Gross–Pitaevskii equation gives a momentum-resolved kinetic-energy balance.

## i. Overview

Use units with mass and reduced Planck constant equal to one and Fourier frequencies in
cycles per unit length. The Fourier profile is differentiable in the kinetic-energy norm.
The force contains the harmonic trap, both contact interactions, the uniform Zeeman field
and the dipolar convolution. Time integration gives work accumulated over any number of
drive periods, including in a perturbed state.

## ii. Key results

- `kinetic_power` gives instantaneous transfer into kinetic energy.
- `period_work` identifies the integrated power with the net kinetic energy gain.
- `kinetic_power_internal` cancels the uniform Zeeman drive directly at every momentum.
- `net_rate_iff_above_cutoff` localizes the asymptotic net rate above any fixed kinetic cutoff.
- `work_rate_of_correlations` computes the long-time mean power from cycle increments.
- `rate_all_times` transfers that rate to continuous time under sublinear intracycle work.

## iii. Table of contents

- A. Kinetic energy and interaction force
- B. Kinetic energy balance
- C. Long-time absorption outside bounded momenta
- D. Finite-amplitude heating from cycle correlations
- E. Observation between drive periods

## iv. References

- D. Baillie and P. B. Blakie, *Rotational tuning of the dipole-dipole interaction in a Bose
  gas of magnetic atoms*. https://arxiv.org/abs/1906.06115
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarKineticHeating

open DipolarEuclidean DipolarTensor MeasureTheory Matrix Filter
open scoped FourierTransform Topology InnerProductSpace NNReal ENNReal

/-! ## A. Kinetic energy and interaction force -/

/-- Fourier kinetic energy per particle, in oscillator units. -/
def dispersion (k : Wave) : ℝ≥0 := (2 * Real.pi ^ 2 * ‖k‖ ^ 2 : ℝ).toNNReal

/-- Weighted three-dimensional momentum measure used by the kinetic-energy form. -/
def kineticMeasure : Measure Wave := volume.withDensity (fun k => (dispersion k : ℝ≥0∞))

/-- A single spin component in the homogeneous kinetic-energy norm. -/
abbrev Profile := Wave →₂[kineticMeasure] ℂ

/-- Driven spin-one parameters; trap entries are angular frequencies in each direction. -/
structure Drive where
  /-- Angular frequencies of the three principal trap axes. -/
  trap : Fin 3 → ℝ
  /-- Spatially uniform effective Zeeman field as a function of time. -/
  zeeman : ℝ → Cartesian
  /-- Spin-independent contact coupling. -/
  densityContact : ℝ
  /-- Spin-dependent contact coupling. -/
  spinContact : ℝ
  /-- Coupling strength of the Fourier dipolar tensor. -/
  dipole : ℝ

/-- Position-space nonkinetic part of the full spinor Hamiltonian applied to a state. -/
def force (d : Drive) (t : ℝ) (ψ : Wave → Spin → ℂ) (i : Spin) (x : Wave) : ℂ :=
  let S := DipolarSpinor.spinDensity DipolarSpinor.spinOne (fun z : Spin × Wave => ψ z.2 z.1)
  let V := (∑ j, (d.trap j * x j) ^ 2) / 2
  ((V + d.densityContact * ∑ j, ‖ψ x j‖ ^ 2 : ℝ) : ℂ) * ψ x i +
    (DipolarSpinor.fieldCoupling DipolarSpinor.spinOne (d.zeeman t) *ᵥ ψ x) i +
    ∑ b, DipolarHarmonicTrap.interactionField d.spinContact d.dipole S x b *
      (DipolarSpinor.spinOne b *ᵥ ψ x) i

/-- A regular solution of the GP equation at a time, expressed in momentum coordinates.
The Bochner integrals specifying the density field and its inverse must exist. -/
structure IsStrongAt (d : Drive) (ψ : ℝ → Wave → Spin → ℂ) (u : ℝ → Spin → Profile)
    (t : ℝ) : Prop where
  integrable_wave : ∀ i, Integrable (fun x => ψ t x i)
  integrable_force : ∀ i, Integrable (force d t (ψ t) i)
  spin_integrable : ∀ b, Integrable (fun x =>
    (DipolarSpinor.spinDensity DipolarSpinor.spinOne (fun z : Spin × Wave => ψ t z.2 z.1) x b : ℂ))
  field_integrable : ∀ b, Integrable (fun k : Wave => ∑ a : Fin 3, (dipoleEntry b a k : ℂ) *
    𝓕 (fun x => (DipolarSpinor.spinDensity DipolarSpinor.spinOne
      (fun z : Spin × Wave => ψ t z.2 z.1) x a : ℂ)) k)
  represents : ∀ i, ⇑(u t i) =ᵐ[kineticMeasure] 𝓕 (fun x => ψ t x i)
  equation : ∀ i, ∃ v : Profile, HasDerivAt (fun s => u s i) v t ∧
    ⇑v =ᵐ[kineticMeasure] fun k => -Complex.I *
      ((dispersion k : ℝ) * u t i k + 𝓕 (force d t (ψ t) i) k)

/-- Kinetic energy summed over the three spin components. -/
def kinetic (u : Spin → Profile) : ℝ := ∑ i, ‖u i‖ ^ 2

/-- Work transferred per unit time by all nonkinetic Hamiltonian terms. -/
def power (d : Drive) (ψ : ℝ → Wave → Spin → ℂ) (t : ℝ) : ℝ :=
  ∑ i : Spin, 2 * ∫ k, (dispersion k : ℝ) *
    ((star (𝓕 (fun x => ψ t x i) k)) * 𝓕 (force d t (ψ t) i) k).im

/-! ## B. Kinetic energy balance -/

private lemma real_work (e : ℝ) (z f : ℂ) :
    inner ℝ z (-Complex.I * (e * z + f)) = ((star z) * f).im := by
  rw [real_inner_eq_re_inner ℂ]
  simp [RCLike.inner_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  ring

/-- Differentiation of the kinetic form cancels the free dispersion exactly. The remaining
integral depends on the phases of the nonlinear solution and its self-consistent force. -/
lemma kinetic_power {d : Drive} {ψ : ℝ → Wave → Spin → ℂ} {u : ℝ → Spin → Profile} {t : ℝ}
    (h : IsStrongAt d ψ u t) : HasDerivAt (fun s => kinetic (u s)) (power d ψ t) t := by
  apply HasDerivAt.fun_sum
  intro i _
  obtain ⟨v, hv, he⟩ := h.equation i
  apply hv.norm_sq.congr_deriv
  congr 1
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ k, ((star (𝓕 (fun x => ψ t x i) k)) * 𝓕 (force d t (ψ t) i) k).im ∂kineticMeasure := by
      apply integral_congr_ae
      filter_upwards [h.represents i, he] with k hk hvk
      rw [hvk, hk, real_work]
    _ = _ := by
      rw [kineticMeasure, integral_withDensity_eq_integral_smul]
      · rfl
      · unfold dispersion; fun_prop

/-- The trap and self-consistent interaction force after removing the spatially uniform
Zeeman term. -/
def internalForce (d : Drive) (t : ℝ) (ψ : Wave → Spin → ℂ) (i : Spin) (x : Wave) : ℂ :=
  force d t ψ i x - (DipolarSpinor.fieldCoupling DipolarSpinor.spinOne (d.zeeman t) *ᵥ ψ x) i

/-- Fourier transform of the force after subtracting the homogeneous Zeeman generator. -/
lemma fourier_internal {d ψ u t} (h : IsStrongAt d ψ u t) (i : Spin) (k : Wave) :
    let H := DipolarSpinor.fieldCoupling DipolarSpinor.spinOne (d.zeeman t)
    𝓕 (internalForce d t (ψ t) i) k =
      𝓕 (force d t (ψ t) i) k - (H *ᵥ fun j => 𝓕 (fun x => ψ t x j) k) i := by
  let H := DipolarSpinor.fieldCoupling DipolarSpinor.spinOne (d.zeeman t)
  let C := fun x : Wave => ((Real.fourierChar (-inner ℝ x k) : _) : ℂ)
  have hi (f : Wave → ℂ) (hf : Integrable f) : Integrable (fun x => C x * f x) := by
    simpa only [C, Circle.smul_def, smul_eq_mul] using
      (Real.fourierIntegral_convergent_iff k).mpr hf
  have hj (j) := (hi _ (h.integrable_wave j)).const_mul (H i j)
  simp only [internalForce, Real.fourier_eq, Circle.smul_def, smul_eq_mul, mul_sub,
    mulVec, dotProduct, Finset.mul_sum]
  change (∫ x, C x * force d t (ψ t) i x - ∑ j, C x * (H i j * ψ t x j)) = _
  simp_rw [mul_left_comm (C _) (H i _)]
  rw [integral_sub (hi _ (h.integrable_force i)) (integrable_finsetSum _ fun j _ => hj j),
    integral_finsetSum _ (fun j _ => hj j)]
  simp only [integral_const_mul]; rfl

/-- A spatially uniform Zeeman drive contributes exactly zero *direct* kinetic work
after summing spin components at each momentum. The trap and the full interacting
condensate determine the instantaneous transfer for arbitrary strong trajectories. -/
lemma kinetic_power_internal {d ψ u t} (h : IsStrongAt d ψ u t) :
    HasDerivAt (fun s => kinetic (u s))
      (2 * ∫ k, ∑ i : Spin, ((star (𝓕 (fun x => ψ t x i) k)) *
        𝓕 (internalForce d t (ψ t) i) k).im ∂kineticMeasure) t := by
  let U (i : Spin) (k : Wave) := 𝓕 (fun x => ψ t x i) k
  let F (i : Spin) (k : Wave) := 𝓕 (force d t (ψ t) i) k
  let G (i : Spin) (k : Wave) := (star (U i k) * F i k).im
  have hg (i) : Integrable (G i) kineticMeasure := by
    obtain ⟨v, _, hv⟩ := h.equation i
    apply (L2.integrable_inner (𝕜 := ℝ) (u t i) v).congr
    filter_upwards [h.represents i, hv] with k hk he
    rw [he, hk, real_work]
  apply (kinetic_power h).congr_deriv
  have he (i) : (∫ k, (dispersion k : ℝ) * G i k) = ∫ k, G i k ∂kineticMeasure := by
    rw [kineticMeasure, integral_withDensity_eq_integral_smul]
    · rfl
    · unfold dispersion; fun_prop
  change (∑ i, 2 * ∫ k, (dispersion k : ℝ) * G i k) = _
  simp_rw [he]
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => hg i)]
  congr 1
  apply integral_congr_ae
  filter_upwards with k
  let H := DipolarSpinor.fieldCoupling DipolarSpinor.spinOne (d.zeeman t)
  have hz := (DipolarSpinor.fieldCoupling_isHermitian DipolarSpinor.spinOne_isHermitian
    (d.zeeman t)).im_star_dotProduct_mulVec_self (fun i => U i k)
  change (∑ i, star (U i k) * (H *ᵥ fun j => U j k) i).im = 0 at hz
  rw [Complex.im_sum] at hz
  simp_rw [fourier_internal h, mul_sub, Complex.sub_im, Finset.sum_sub_distrib]
  change _ = (∑ i, G i k) - ∑ i, (star (U i k) * (H *ᵥ fun j => U j k) i).im
  rw [hz, sub_zero]

/-- Exact net work at every observation period along a regular solution. -/
lemma period_work {d : Drive} {ψ : ℝ → Wave → Spin → ℂ} {u : ℝ → Spin → Profile}
    (h : ∀ t, IsStrongAt d ψ u t) (hc : Continuous (power d ψ)) (P : ℝ) (n : ℕ) :
    kinetic (u (n * P)) - kinetic (u 0) = ∫ t in 0..(n * P), power d ψ t :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => kinetic_power (h t))
    (hc.intervalIntegrable _ _)).symm

/-- A long-time kinetic absorption rate exists with value `r` exactly when the
time-averaged momentum-resolved interaction work tends to `r`. -/
lemma net_rate_iff {d : Drive} {ψ : ℝ → Wave → Spin → ℂ} {u : ℝ → Spin → Profile}
    (h : ∀ t, IsStrongAt d ψ u t) (hc : Continuous (power d ψ)) (P r : ℝ) :
    Tendsto (fun n : ℕ => (kinetic (u (n * P)) - kinetic (u 0)) / (n * P)) atTop (𝓝 r) ↔
      Tendsto (fun n : ℕ => (∫ t in 0..(n * P), power d ψ t) / (n * P)) atTop (𝓝 r) := by
  simp_rw [period_work h hc]

/-- A spatial phase recurrence transfers to the kinetic Hilbert space. -/
lemma profile_return {ψ : ℝ → Wave → Spin → ℂ} {u : ℝ → Spin → Profile} {P : ℝ} {ζ : ℂ}
    (h : ∀ t i, ⇑(u t i) =ᵐ[kineticMeasure] 𝓕 (fun x => ψ t x i))
    (hp : ∀ t x i, ψ (t + P) x i = ζ * ψ t x i) (t : ℝ) (i : Spin) :
    u (t + P) i = ζ • u t i := by
  apply Lp.ext
  filter_upwards [h (t + P) i, h t i,
    Lp.coeFn_smul ζ (u t i)] with k hk hk' hζ
  rw [hk, hζ, Pi.smul_apply, hk']
  have hf : (fun x => ψ (t + P) x i) = ζ • (fun x => ψ t x i) :=
    funext fun x => hp t x i
  rw [hf, Real.fourier_eq, Real.fourier_eq, ← integral_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp [Circle.smul_def, smul_eq_mul, mul_left_comm]

/-- A relative-periodic nonlinear condensate transfers exactly zero net kinetic energy
over each full period. The proof uses the spatial spinor recurrence and the GP work identity. -/
lemma relative_period_work {d : Drive} {ψ : ℝ → Wave → Spin → ℂ} {u : ℝ → Spin → Profile}
    (h : ∀ t, IsStrongAt d ψ u t) (hc : Continuous (power d ψ))
    {P : ℝ} {ζ : ℂ} (hz : ‖ζ‖ = 1) (hp : ∀ t x i, ψ (t + P) x i = ζ * ψ t x i) (n : ℕ) :
    kinetic (u (n * P)) = kinetic (u 0) ∧ (∫ t in 0..(n * P), power d ψ t) = 0 := by
  have hper (t : ℝ) : kinetic (u (t + P)) = kinetic (u t) := by
    apply Finset.sum_congr rfl
    intro i _
    have he := profile_return (fun s => (h s).represents) hp t i
    simp [he, norm_smul, hz]
  have hn : kinetic (u (n * P)) = kinetic (u 0) := by
    have hp' : Function.Periodic (fun t => kinetic (u t)) P := hper
    simpa [nsmul_eq_mul] using (hp'.nsmul n) 0
  exact ⟨hn, by rw [← period_work h hc, hn, sub_self]⟩

/-! ## C. Long-time absorption outside bounded momenta -/

/-- Kinetic energy carried by a measurable momentum region. -/
def bandEnergy (S : Set Wave) (ψ : Wave → Spin → ℂ) : ℝ :=
  ∑ i, ∫ k in S, ‖𝓕 (fun x => ψ x i) k‖ ^ 2 ∂kineticMeasure

/-- Kinetic energy splits exactly over complementary momentum bands. -/
lemma bandEnergy_add_compl {d ψ u t} (h : IsStrongAt d ψ u t) {S : Set Wave}
    (hS : MeasurableSet S) : bandEnergy S (ψ t) + bandEnergy Sᶜ (ψ t) = kinetic (u t) := by
  simp only [bandEnergy, kinetic, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let v := u t i
  have hx := MemLp.ae_eq (h.represents i) (Lp.memLp v)
  have hm := ((Lp.memLp v).aestronglyMeasurable.congr (h.represents i))
  rw [integral_add_compl hS ((memLp_two_iff_integrable_sq_norm hm).mp hx)]
  rw [← real_inner_self_eq_norm_sq (u t i), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.represents i] with k he
  rw [he, real_inner_self_eq_norm_sq]

/-- No fixed kinetic band can sustain nonzero long-time net absorption at bounded
particle number. Consequently any finite long-time rate is exactly the rate of energy
transfer above *every* fixed momentum threshold, even for nonlinear nonperiodic states. -/
lemma net_rate_iff_above_cutoff {d ψ u} (h : ∀ t, IsStrongAt d ψ u t)
    (hm : ∀ t i, MemLp (𝓕 (fun x => ψ t x i)) 2 volume)
    {N : ℝ} (hN : ∀ t, (∑ i : Spin, ∫ k, ‖𝓕 (fun x => ψ t x i) k‖ ^ 2) ≤ N)
    {P : ℝ} (hP : 0 < P) (E : ℝ≥0) (r : ℝ) :
    Tendsto (fun n : ℕ => (kinetic (u (n * P)) - kinetic (u 0)) / (n * P)) atTop (𝓝 r) ↔
      Tendsto (fun n : ℕ => (bandEnergy {k | E < dispersion k} (ψ (n * P)) -
        bandEnergy {k | E < dispersion k} (ψ 0)) / (n * P)) atTop (𝓝 r) := by
  let S := {k | dispersion k ≤ E}
  have hd : Measurable dispersion := by unfold dispersion; fun_prop
  have hS : MeasurableSet S := measurableSet_le hd measurable_const
  let L (t : ℝ) := bandEnergy S (ψ t)
  have hlo (t) : 0 ≤ L t := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hhi (t) : L t ≤ E * N := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hN t) E.coe_nonneg)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    let F := 𝓕 (fun x => ψ t x i)
    have hs := (memLp_two_iff_integrable_sq_norm (hm t i).aestronglyMeasurable).mp (hm t i)
    have hi := MemLp.ae_eq ((h t).represents i) (Lp.memLp (u t i))
    have hw := (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi
    rw [kineticMeasure, restrict_withDensity hS, integral_withDensity_eq_integral_smul hd]
    rw [← integral_const_mul]
    refine (integral_mono_ae ?_ ((hs.const_mul (E : ℝ)).integrableOn) ?_).trans
      (setIntegral_le_integral (hs.const_mul (E : ℝ)) (ae_of_all _ fun _ =>
        mul_nonneg E.coe_nonneg (sq_nonneg _)))
    · exact ((integrable_withDensity_iff_integrable_smul hd).mp hw).integrableOn
    · filter_upwards [ae_restrict_mem hS] with k hk
      exact mul_le_mul_of_nonneg_right (show (dispersion k : ℝ) ≤ E from hk) (sq_nonneg _)
  have hlow : Tendsto (fun n : ℕ => (L (n * P) - L 0) / (n * P)) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (b := -L 0) (B := E * N)
      (Eventually.of_forall fun n => by linarith [hlo ((n : ℝ) * P)])
      (Eventually.of_forall fun n => by linarith [hhi ((n : ℝ) * P), hlo 0])
      (Tendsto.atTop_mul_const hP tendsto_natCast_atTop_atTop)
  have hs (t) : L t + bandEnergy {k | E < dispersion k} (ψ t) = kinetic (u t) := by
    simpa only [S, Set.compl_ofPred, not_le, L] using bandEnergy_add_compl (h t) hS
  constructor
  · intro ht
    convert ht.sub hlow using 1
    · funext n; rw [← hs, ← hs]; ring
    · simp
  · intro ht
    convert hlow.add ht using 1
    · funext n; rw [← hs, ← hs]; ring
    · simp

/-! ## D. Finite-amplitude heating from cycle correlations -/

/-- All three components of a perturbation or condensate in the kinetic norm. -/
abbrev KineticSpace := PiLp 2 (fun _ : Spin => Profile)

/-- Fourier amplitude at a stroboscopic observation time, with its physical kinetic norm. -/
def sample (u : ℝ → Spin → Profile) (P : ℝ) (n : ℕ) : KineticSpace :=
  WithLp.toLp 2 (u (n * P))

/-- Change of the full amplitude over one cycle along a single trajectory. -/
def kick (u : ℝ → Spin → Profile) (P : ℝ) (n : ℕ) : KineticSpace :=
  sample u P (n + 1) - sample u P n

/-- Contribution of kick number `j` and an earlier kick at a specified lag. -/
def lagTerm (b : ℕ → KineticSpace) (j : ℕ) : ℕ → ℝ
  | 0 => ‖b j‖ ^ 2
  | k + 1 => if k < j then 2 * inner ℝ (b (j - 1 - k)) (b j) else 0

/-- Empirical lag contribution per cycle. Positive lags include both orders of
the real inner product; pairs beyond the observation window have weight zero. -/
def lagCorrelation (b : ℕ → KineticSpace) (n k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range n, lagTerm b j k) / n

private lemma row_sum (b : ℕ → KineticSpace) {j n : ℕ} (hj : j < n) :
    ∑ k ∈ Finset.range n, lagTerm b j k =
      ‖b j‖ ^ 2 + 2 * inner ℝ (∑ i ∈ Finset.range j, b i) (b j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.sum_range_succ']
  simp only [lagTerm]
  have hr : (∑ k ∈ Finset.range m,
      if k < j then 2 * inner ℝ (b (j - 1 - k)) (b j) else 0) =
      ∑ k ∈ Finset.range j, 2 * inner ℝ (b (j - 1 - k)) (b j) := by
    symm
    apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
    · intro k hk
      simp [show ¬ k < j by simpa using (Finset.mem_sdiff.mp hk).2]
    · intro k hk; simp [Finset.mem_range.mp hk]
  rw [hr, Finset.sum_range_reflect (fun k => 2 * inner ℝ (b k) (b j)) j,
    ← Finset.mul_sum, sum_inner, add_comm]

private lemma displacement_sum (b : ℕ → KineticSpace) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, b j‖ ^ 2 / n = ∑' k, lagCorrelation b n k := by
  classical
  rw [tsum_eq_sum (s := Finset.range n)]
  · simp only [lagCorrelation, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_congr rfl (fun j hj => row_sum b (Finset.mem_range.mp hj))]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, norm_add_sq_real, ih]
      ring
  · intro k hk
    have hkn : n ≤ k := by simpa using hk
    apply div_eq_zero_iff.mpr; left
    apply Finset.sum_eq_zero
    intro j hj
    have hjn := Finset.mem_range.mp hj
    cases k with
    | zero => omega
    | succ k => simp [lagTerm, show ¬ k < j by omega]

private lemma norm_rate_shift (v : ℕ → KineticSpace) {c : ℝ}
    (hc : Tendsto (fun n : ℕ => ‖v n - v 0‖ ^ 2 / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (‖v n‖ ^ 2 - ‖v 0‖ ^ 2) / n) atTop (𝓝 c) := by
  have hpos : 0 ≤ c := le_of_tendsto_of_tendsto' tendsto_const_nhds hc (fun n => by positivity)
  have hroot : Tendsto (fun n : ℕ => ‖v n - v 0‖ / Real.sqrt n) atTop (𝓝 (Real.sqrt c)) := by
    simpa only [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] using hc.sqrt
  have hnorm : Tendsto (fun n : ℕ => ‖v n‖ / Real.sqrt n) atTop (𝓝 (Real.sqrt c)) := by
    apply hroot.congr_dist
    apply squeeze_zero (fun _ => dist_nonneg) _ (tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) : Tendsto
        (fun n : ℕ => ‖v 0‖ / Real.sqrt n) atTop (𝓝 0))
    intro n
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    simpa only [sub_sub_cancel_left, norm_neg] using abs_norm_sub_norm_le (v n - v 0) (v n)
  have hsq := (hnorm.pow 2).sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => ‖v 0‖ ^ 2 / n) atTop (𝓝 0))
  simpa only [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hpos, sub_zero,
    sub_div] using hsq

/-- A deterministic correlation formula for the net kinetic heating of a trajectory
of any amplitude. Fixed-lag limits and a summable envelope imply existence of the rate.
No linearization, eigenmode expansion, ensemble average or periodic state is required. -/
lemma net_rate_of_correlations (u : ℝ → Spin → Profile) {P : ℝ} (hP : 0 < P)
    {c B : ℕ → ℝ} (hc : ∀ k, Tendsto (fun n => lagCorrelation (kick u P) n k) atTop (𝓝 (c k)))
    (hB : Summable B) (hb : ∀ᶠ n in atTop, ∀ k, ‖lagCorrelation (kick u P) n k‖ ≤ B k) :
    Tendsto (fun n : ℕ => (kinetic (u (n * P)) - kinetic (u 0)) / (n * P)) atTop
      (𝓝 ((∑' k, c k) / P)) := by
  have h := tendsto_tsum_of_dominated_convergence hB hc hb
  have he (n) : (∑ j ∈ Finset.range n, kick u P j) = sample u P n - sample u P 0 :=
    Finset.sum_range_sub (sample u P) n
  have hd := norm_rate_shift (sample u P) (c := ∑' k, c k) (h.congr fun n => by
    rw [← displacement_sum, he])
  have hK (n) : ‖sample u P n‖ ^ 2 = kinetic (u (n * P)) := PiLp.norm_sq_eq_of_L2 _ _
  simpa only [Pi.div_def, hK, Nat.cast_zero, zero_mul, ← div_mul_eq_div_div] using
    hd.div (tendsto_const_nhds (x := P)) hP.ne'

/-- The same lag series determines the long-time mean of the integrated physical
kinetic power for an exact nonlinear strong GP trajectory. -/
lemma work_rate_of_correlations {d ψ u} (h : ∀ t, IsStrongAt d ψ u t)
    (hp : Continuous (power d ψ)) {P : ℝ} (hP : 0 < P) {c B : ℕ → ℝ}
    (hc : ∀ k, Tendsto (fun n => lagCorrelation (kick u P) n k) atTop (𝓝 (c k)))
    (hB : Summable B) (hb : ∀ᶠ n in atTop, ∀ k, ‖lagCorrelation (kick u P) n k‖ ≤ B k) :
    Tendsto (fun n : ℕ => (∫ t in 0..(n * P), power d ψ t) / (n * P)) atTop
      (𝓝 ((∑' k, c k) / P)) :=
  (net_rate_iff h hp ..).mp (net_rate_of_correlations u hP hc hB hb)

/-! ## E. Observation between drive periods -/

/-- Total absolute kinetic work during one complete cycle, including all micromotion. -/
def cycleWork (p : ℝ → ℝ) (P : ℝ) (n : ℕ) : ℝ :=
  ∫ t in (n * P)..((n + 1) * P), |p t|

/-- The total work bounds the kinetic excursion at every time within a cycle. -/
lemma within_cycle {d ψ u} (h : ∀ t, IsStrongAt d ψ u t) (hc : Continuous (power d ψ))
    {P t : ℝ} {n : ℕ} (ht : t ∈ Set.Icc (n * P) ((n + 1) * P)) :
    |kinetic (u t) - kinetic (u (n * P))| ≤ cycleWork (power d ψ) P n := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => kinetic_power (h s))
    (hc.intervalIntegrable _ _)]
  exact (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
    (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_of_all _ fun s => abs_nonneg (power d ψ s)) (hc.abs.intervalIntegrable _ _))

/-- Replacing the numerator by its last sampled value preserves a sampled net rate. -/
lemma floor_rate {b : ℕ → ℝ} {P r : ℝ} (hP : 0 < P)
    (h : Tendsto (fun n : ℕ => b n / (n * P)) atTop (𝓝 r)) :
    Tendsto (fun s : ℝ => b ⌊s⌋₊ / (s * P)) atTop (𝓝 r) := by
  have h' := (h.comp (tendsto_nat_floor_atTop (α := ℝ))).mul (tendsto_nat_floor_div_atTop (R := ℝ))
  rw [mul_one] at h'
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  have hn : (⌊s⌋₊ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.floor_pos.mpr hs).ne'
  change b _ / (_ * P) * (⌊s⌋₊ / s) = _
  field_simp

/-- A stroboscopic finite-amplitude rate also holds at all real observation times
if the total absolute work in one cycle is sublinear in its elapsed time. -/
lemma rate_all_times {d ψ u} (h : ∀ t, IsStrongAt d ψ u t) (hc : Continuous (power d ψ))
    {P r : ℝ} (hP : 0 < P)
    (hr : Tendsto (fun n : ℕ => (kinetic (u (n * P)) - kinetic (u 0)) / (n * P)) atTop (𝓝 r))
    (hw : Tendsto (fun n : ℕ => cycleWork (power d ψ) P n / (n * P)) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => (kinetic (u t) - kinetic (u 0)) / t) atTop (𝓝 r) := by
  have hs := floor_rate hP hr
  have hd : Tendsto (fun s : ℝ => (kinetic (u (s * P)) - kinetic (u 0)) / (s * P))
      atTop (𝓝 r) := by
    apply hs.congr_dist
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (floor_rate hP hw)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs'
    rw [Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_sub_comm,
      abs_of_pos (mul_pos hs' hP)]
    apply div_le_div_of_nonneg_right _ (mul_pos hs' hP).le
    exact within_cycle h hc ⟨mul_le_mul_of_nonneg_right (Nat.floor_le hs'.le) hP.le,
      mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one s).le hP.le⟩
  simpa [Function.comp_def, hP.ne'] using hd.comp (Tendsto.atTop_div_const hP tendsto_id)

end ColdAtoms.DipolarKineticHeating
