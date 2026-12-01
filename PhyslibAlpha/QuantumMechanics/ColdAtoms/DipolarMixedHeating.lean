/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.ContactKineticHeating
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarBogoliubovGenerator
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Kinetic heating for mixed dipolar spin densities

Spin components parallel and perpendicular to the wave vector may coexist and change in time.

## i. Overview

The least eigenvalue of the dipolar symbol shifts the local spin-exchange coupling.
The remaining Fourier quadratic form is positive. Its first variation is the nonlocal
field paired with the spin velocity. The energy change is the work of the applied field.

## ii. Key results

- `residual_nonneg` controls the entire mixed Fourier spectrum.
- `energy_rate` identifies the instantaneous external power.
- `zero_heating_of_sublinear_variation` rules out sustained absorption for slow total variation.
- `periodic_heating_ceiling` bounds the heating rate, including between full periods.

## iii. Table of contents

- A. The residual dipolar energy
- B. Regular trajectories and external work
- C. Long-time heating

## iv. References

- R. Carles, P. Markowich and C. Sparber, *On the Gross–Pitaevskii equation for trapped
  dipolar quantum gases*, Section 2. https://arxiv.org/abs/0805.0716
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarMixedHeating

open DipolarEuclidean DipolarKineticHeating ContactKineticHeating MeasureTheory Matrix Filter
open DipolarBogoliubovGenerator (Amp)
open scoped FourierTransform Topology InnerProductSpace SchwartzMap NNReal ENNReal ContDiff

/-! ## A. The residual dipolar energy -/

/-- The smallest dipolar eigenvalue away from zero momentum. -/
def floorCoupling (c : ℝ) : ℝ := min (-c) (2 * c)

/-- Local reference Hamiltonian, including the part subtracted from the nonlocal tensor. -/
def reference (d : Drive) : Drive :=
  { d with zeeman := fun _ => 0, dipole := 0,
           spinContact := d.spinContact + floorCoupling d.dipole }

/-- Bounded scalar Fourier multiplier for a Cartesian tensor entry. -/
def entry (a b : Spin) : Symbol where
  toFun k := (dipoleEntry a b k : ℂ)
  measurable := Complex.continuous_ofReal.measurable.comp (measurable_dipoleEntry a b)
  bound := 4
  norm_le k := by simpa using abs_dipoleEntry_le a b k

/-- Fourier-conjugated spin interaction with the least eigenvalue removed. -/
def residual (c : ℝ) (s : Spin → Amp) (b : Spin) : Amp :=
  c • (∑ a, DipolarBogoliubovGenerator.transfer (entry b a) (s a)) - floorCoupling c • s b

/-- Pointwise action of the shifted multiplier on all three complex amplitudes. -/
def mode (c : ℝ) (k : Wave) (z : Spin → ℂ) (b : Spin) : ℂ :=
  (c : ℂ) * (∑ a, (dipoleEntry b a k : ℂ) * z a) - (floorCoupling c : ℂ) * z b

private lemma transfer_hat (a b : Spin) (s : Amp) :
    ⇑(𝓕 (DipolarBogoliubovGenerator.transfer (entry b a) s) : Amp) =ᵐ[volume]
      fun k => (dipoleEntry b a k : ℂ) * (𝓕 s) k := by
  let m := entry b a
  let f := (DipolarBogoliubovGenerator.symbol_mem m).toLp m.toFun
  change ⇑(𝓕 (𝓕⁻ (DipolarBogoliubovGenerator.mult f (𝓕 s)) : Amp) : Amp) =ᵐ[volume] _
  rw [FourierTransform.fourier_fourierInv_eq]
  filter_upwards [DipolarBogoliubovGenerator.mult_ae f (𝓕 s),
    (DipolarBogoliubovGenerator.symbol_mem m).coeFn_toLp] with k hk hm
  rw [hk, hm]
  rfl

private lemma residual_hat (c : ℝ) (s : Spin → Amp) (b : Spin) :
    ⇑(𝓕 (residual c s b) : Amp) =ᵐ[volume] fun k => mode c k (fun a => (𝓕 (s a) : Amp) k) b := by
  have he (r : ℝ) (x : Amp) : 𝓕 (r • x) = r • 𝓕 x :=
    (Lp.fourierTransformₗᵢ Wave ℂ).toContinuousLinearEquiv.toContinuousLinearMap
      |>.restrictScalars ℝ |>.map_smul r x
  simp only [residual, FourierTransform.fourier_sub, he, FourierTransform.fourier_sum]
  let f (a : Spin) : Amp := 𝓕 (DipolarBogoliubovGenerator.transfer (entry b a) (s a))
  filter_upwards [Lp.coeFn_sub (c • ∑ a, f a) (floorCoupling c • 𝓕 (s b)),
    Lp.coeFn_smul c (∑ a, f a), Lp.coeFn_smul (floorCoupling c) (𝓕 (s b)),
    Lp.coeFn_finsetSum Finset.univ f,
    ae_all_iff.mpr (fun a => transfer_hat a b (s a))] with k h₁ h₂ h₃ h₄ h₅
  rw [h₁]
  change (c • ∑ a, f a : Amp) k - (floorCoupling c • 𝓕 (s b) : Amp) k = _
  rw [h₂, h₃]
  change c • (∑ a, f a : Amp) k - floorCoupling c • _ = _
  rw [h₄]
  simp only [Finset.sum_apply, f, h₅, mode, Complex.real_smul]

private lemma dipole_symm (a b : Spin) (k : Wave) : dipoleEntry a b k = dipoleEntry b a k := by
  by_cases h : a = b
  · simp [h]
  · simp [dipoleEntry, h, Ne.symm h, mul_comm (k a / ‖k‖)]

/-- The residual multiplier is symmetric for the real inner product at every wave number. -/
lemma mode_symm (c : ℝ) (k : Wave) (y z : Spin → ℂ) :
    (∑ b, inner ℝ (y b) (mode c k z b)) = ∑ b, inner ℝ (mode c k y b) (z b) := by
  simp only [mode, ← Complex.real_smul, inner_sub_right, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, inner_sum, sum_inner, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 2
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [dipole_symm]

/-- Subtracting the lowest dipolar eigenvalue leaves a positive semidefinite Fourier symbol. -/
lemma mode_nonneg (c : ℝ) {k : Wave} (hk : k ≠ 0) (z : Spin → ℂ) :
    0 ≤ ∑ b, inner ℝ (z b) (mode c k z b) := by
  let n (i : Spin) := k i / ‖k‖
  let p := ∑ i, n i • z i
  have hn : ∑ i, n i ^ 2 = 1 := by
    have he := PiLp.norm_sq_eq_of_L2 (fun _ : Spin => ℝ) k
    simp only [Real.norm_eq_abs, sq_abs] at he
    simp [n, div_pow, ← Finset.sum_div, ← he, norm_ne_zero_iff.mpr hk]
  have hproj : (∑ b, inner ℝ (z b) (n b • p)) = ‖p‖ ^ 2 := by
    simp_rw [real_inner_smul_right, ← real_inner_smul_left, ← sum_inner]
    exact real_inner_self_eq_norm_sq p
  have hle : ‖p‖ ^ 2 ≤ ∑ b, ‖z b‖ ^ 2 := by
    have h := Finset.sum_nonneg (s := Finset.univ) (fun b _ => sq_nonneg ‖z b - n b • p‖)
    simp_rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hproj,
      ← Finset.sum_mul, hn, one_mul] at h
    linarith
  have he b : mode c k z b =
      (3*c) • (n b • p) - (c + floorCoupling c) • z b := by
    simp [mode, tensor_action k hk, p, n, Complex.real_smul]
    ring
  simp_rw [he, inner_sub_right, real_inner_smul_right (z _) _ (3*c), real_inner_smul_right,
    real_inner_self_eq_norm_sq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have he' : (∑ b, n b * inner ℝ (z b) p) = ‖p‖ ^ 2 := by
    simpa only [real_inner_smul_right] using hproj
  rw [he']
  by_cases hc : 0 ≤ c
  · rw [floorCoupling, min_eq_left (by linarith)]
    nlinarith [mul_nonneg hc (sq_nonneg ‖p‖)]
  · rw [floorCoupling, min_eq_right (by linarith)]
    nlinarith [mul_nonneg (neg_nonneg.mpr (le_of_not_ge hc)) (sub_nonneg.mpr hle)]

private def pairing (y z : Spin → Amp) := ∑ b, inner ℝ (y b) (z b)

private lemma pairing_hat (y z : Spin → Amp) :
    pairing y z = ∫ k, ∑ b, inner ℝ ((𝓕 (y b) : Amp) k) ((𝓕 (z b) : Amp) k) := by
  rw [integral_finsetSum _ (fun b _ => L2.integrable_inner (𝕜 := ℝ) _ _)]
  apply Finset.sum_congr rfl
  intro b _
  rw [← L2.inner_def]
  have hf (a b : Amp) : inner ℝ a b = RCLike.re (inner ℂ a b) := by
    rw [L2.inner_def, L2.inner_def]
    simp_rw [real_inner_eq_re_inner ℂ]
    exact integral_re (L2.integrable_inner (𝕜 := ℂ) a b)
  rw [hf, hf, Lp.inner_fourier_eq]

private lemma pairing_symm (c : ℝ) (y z : Spin → Amp) :
    pairing y (residual c z) = pairing (residual c y) z := by
  rw [pairing_hat, pairing_hat]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (residual_hat c z), ae_all_iff.mpr (residual_hat c y)]
    with k hz hy
  simp only [hy, hz]
  exact mode_symm c k (fun b => (𝓕 (y b) : Amp) k) (fun b => (𝓕 (z b) : Amp) k)

/-- Nonnegative remainder for arbitrary mixed longitudinal and transverse Fourier modes. -/
lemma residual_nonneg (c : ℝ) (s : Spin → Amp) :
    0 ≤ ∑ b, inner ℝ (s b) (residual c s b) := by
  change 0 ≤ pairing _ _
  rw [pairing_hat]
  apply integral_nonneg_of_ae
  have hn : ∀ᵐ k : Wave, k ≠ 0 := by simp [ae_iff]
  filter_upwards [hn, ae_all_iff.mpr (residual_hat c s)] with k hk hs
  simp only [hs]
  exact mode_nonneg c hk (fun b => (𝓕 (s b) : Amp) k)

private lemma inverse_rep {u : Amp} {g : Wave → ℂ} (hg : Integrable g)
    (hu : ⇑(𝓕 u : Amp) =ᵐ[volume] g) : (u : Wave → ℂ) =ᵐ[volume] 𝓕⁻ g := by
  have hc : Continuous (𝓕⁻ g : Wave → ℂ) := by
    change Continuous (fun x => 𝓕⁻ g x)
    simp_rw [Real.fourierInv_eq_fourier_neg]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg).comp continuous_neg
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp u).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro h hd hs
  have h₁ : HasCompactSupport (Complex.ofRealCLM ∘ h) := hs.comp_left rfl
  have h₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ h) := Complex.ofRealCLM.contDiff.comp hd
  let f := h₁.toSchwartzMap h₂
  have he (x : Wave) (z : ℂ) : inner ℂ (f x) z = h x • z := by
    change inner ℂ (h x : ℂ) z = _
    simp [RCLike.inner_apply, Complex.real_smul, mul_comm]
  calc
    _ = inner ℂ (f.toLp 2 volume) u := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [f.coeFn_toLp 2 volume] with x hx
      rw [hx, he]
    _ = inner ℂ ((𝓕 f).toLp 2 volume) (𝓕 u : Amp) := by
      rw [← SchwartzMap.toLp_fourier_eq, Lp.inner_fourier_eq]
    _ = ∫ k, inner ℂ (𝓕 f k) (g k) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(𝓕 f).coeFn_toLp 2 volume, hu] with k hk hu'
      rw [hk, hu']
    _ = ∫ x, inner ℂ (f x) (𝓕⁻ g x) := by
      simpa using! VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ)
        (L := innerₗ Wave) Real.continuous_fourierChar continuous_inner f.integrable hg
    _ = _ := by simp only [he]

private def spinSymbol (s : Spin → 𝓢(Wave, ℂ)) (b : Spin) (k : Wave) : ℂ :=
  ∑ a, (dipoleEntry b a k : ℂ) * 𝓕 (s a) k

private lemma raw_field (s : Spin → 𝓢(Wave, ℂ)) (b : Spin) :
    ⇑(∑ a, DipolarBogoliubovGenerator.transfer (entry b a) ((s a).toLp 2 volume) : Amp)
      =ᵐ[volume] 𝓕⁻ (spinSymbol s b) := by
  apply inverse_rep
  · apply integrable_finsetSum
    intro a _
    refine (((𝓕 (s a)).integrable.norm).const_mul 4).mono' ?_ ?_
    · exact (((entry b a).measurable.mul (𝓕 (s a)).continuous.measurable)).aestronglyMeasurable
    · filter_upwards with k
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((entry b a).norm_le k) (norm_nonneg _)
  · rw [FourierTransform.fourier_sum]
    let f a : Amp := 𝓕 (DipolarBogoliubovGenerator.transfer (entry b a) ((s a).toLp 2 volume))
    filter_upwards [Lp.coeFn_finsetSum Finset.univ f,
      ae_all_iff.mpr (fun a => transfer_hat a b ((s a).toLp 2 volume)),
      ae_all_iff.mpr (fun a => (𝓕 (s a)).coeFn_toLp 2 volume)] with k h₁ h₂ h₃
    change (∑ a, f a : Amp) k = _
    rw [h₁]
    simp only [Finset.sum_apply, f, h₂, SchwartzMap.toLp_fourier_eq, h₃, spinSymbol]

private lemma real_field {s : Spin → 𝓢(Wave, ℂ)} (hs : ∀ a x, (starRingEnd ℂ) (s a x) = s a x)
    (b : Spin) (x : Wave) :
    star (𝓕⁻ (spinSymbol s b) x) = 𝓕⁻ (spinSymbol s b) x := by
  have htwo : (starRingEnd ℂ) 2 = 2 := by norm_num [map_ofNat]
  have hf a k : (starRingEnd ℂ) (𝓕 (s a) k) = 𝓕 (s a) (-k) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards with y
    simp [inner_neg_right, ← Complex.exp_conj, smul_eq_mul, htwo, hs]
  have hm k : (starRingEnd ℂ) (spinSymbol s b k) = spinSymbol s b (-k) := by
    simp [spinSymbol, hf, dipoleEntry, neg_div, PiLp.neg_apply]
  rw [Real.fourierInv_eq']
  change (starRingEnd ℂ) _ = _
  rw [← integral_conj, ← integral_neg_eq_self (fun k : Wave =>
    Complex.exp ((2 * Real.pi * inner ℝ k x : ℝ) * Complex.I) • spinSymbol s b k)]
  apply integral_congr_ae
  filter_upwards with k
  simp [inner_neg_left, ← Complex.exp_conj, smul_eq_mul, htwo, hm]

/-! ## B. Regular trajectories and external work -/

/-- Real laboratory spin velocity at a point, in the Cartesian spin-one basis. -/
def spinSlope (z v : Spin → ℂ) (b : Spin) : ℝ :=
  2 * ∑ i, inner ℝ ((DipolarSpinor.spinOne b *ᵥ z) i) (v i)

/-- Regular laboratory wave, full force, and spin-density profiles. The spin path is
differentiable in both ordinary L¹ and L². The mean field is reconstructed from this density.
The hypotheses concern spatial decay, local time regularity and the laboratory GP equation. -/
structure Trajectory (d : Drive) where
  /-- Position-space laboratory state. -/
  wave : ℝ → Wave → Spin → ℂ
  /-- Momentum profile for the kinetic observable. -/
  u : ℝ → Spin → Profile
  /-- Spatial wave profile for the ordinary particle norm. -/
  orbital : ℝ → Spin → 𝓢(Wave, ℂ)
  /-- Ordinary wave representative. -/
  wave_eq : ∀ t i x, orbital t i x = wave t x i
  /-- Local reference force. -/
  q : ℝ → Spin → 𝓢(Wave, ℂ)
  /-- Full laboratory force. -/
  f : ℝ → Spin → 𝓢(Wave, ℂ)
  /-- Laboratory wave velocity. -/
  w : ℝ → Spin → 𝓢(Wave, ℂ)
  /-- Strong time derivative in the ordinary particle norm. -/
  wave_deriv : ∀ t i, HasDerivAt (fun z => (orbital z i).toLp 2 volume) ((w t i).toLp 2 volume) t
  /-- Spin density represented in position space. -/
  s : ℝ → Spin → 𝓢(Wave, ℂ)
  /-- Laboratory spin-density velocity. -/
  ds : ℝ → Spin → 𝓢(Wave, ℂ)
  /-- Local analytic regularity in the laboratory coordinates. -/
  regular : Regular (reference d) wave u q w
  /-- Full driven GP equation. -/
  strong : ∀ t ≥ 0, IsStrongAt d wave u t
  /-- Full nonkinetic GP force as a spatial Schwartz profile. -/
  full : ∀ t i, (f t i : Wave → ℂ) = force d t (wave t) i
  /-- Physical spin density. -/
  density_eq : ∀ t b x, s t b x = (spin (wave t) x b : ℂ)
  /-- First variation of the physical spin density with the laboratory velocity. -/
  slope_eq : ∀ t b x, ds t b x = (spinSlope (wave t x) (fun i => w t i x) b : ℂ)
  /-- Spin evolution in the integrable norm. -/
  deriv_one : ∀ t b, HasDerivAt (fun z => (s z b).toLp 1 volume) ((ds t b).toLp 1 volume) t
  /-- Spin evolution in the square-integrable norm. -/
  deriv_two : ∀ t b, HasDerivAt (fun z => (s z b).toLp 2 volume) ((ds t b).toLp 2 volume) t

variable {d : Drive}

private abbrev state (p : Trajectory d) (t : ℝ) (b : Spin) := (p.s t b).toLp 2 volume
private abbrev slope (p : Trajectory d) (t : ℝ) (b : Spin) := (p.ds t b).toLp 2 volume
private abbrev remainder (p : Trajectory d) (t : ℝ) := residual d.dipole (state p t)

private lemma field_eq (p : Trajectory d) (t : ℝ) (b : Spin) : ∀ᵐ x : Wave,
    let v := remainder p t b x
    (v.re : ℂ) = v ∧ DipolarHarmonicTrap.interactionField d.spinContact d.dipole
      (spin (p.wave t)) x b = ((reference d).spinContact : ℂ) * spin (p.wave t) x b + v := by
  let G := spinSymbol (p.s t) b
  let F := ∑ a, DipolarBogoliubovGenerator.transfer (entry b a) (state p t a)
  have hf : (F : Wave → ℂ) =ᵐ[volume] 𝓕⁻ G := raw_field (p.s t) b
  have hs a : (fun x => (spin (p.wave t) x a : ℂ)) = (p.s t a : Wave → ℂ) :=
    funext fun x => (p.density_eq t a x).symm
  have hG : (fun k : Wave => ∑ a, (dipoleEntry b a k : ℂ) *
      𝓕 (fun x => (spin (p.wave t) x a : ℂ)) k) = G := by
    funext k
    simp only [G, spinSymbol, hs, SchwartzMap.fourier_coe]
  have hr x : (𝓕⁻ G x).im = 0 := by
    have hz := congrArg Complex.im (real_field (s := p.s t)
      (fun a x => by rw [p.density_eq]; simp) b x)
    change -(𝓕⁻ G x).im = (𝓕⁻ G x).im at hz
    linarith
  filter_upwards [Lp.coeFn_sub (d.dipole • F) (floorCoupling d.dipole • state p t b),
    Lp.coeFn_smul d.dipole F, Lp.coeFn_smul (floorCoupling d.dipole) (state p t b), hf,
    (p.s t b).coeFn_toLp 2 volume] with x h₁ h₂ h₃ h₄ h₅
  dsimp only
  have he : remainder p t b x =
      (d.dipole : ℂ) * 𝓕⁻ G x - (floorCoupling d.dipole : ℂ) * spin (p.wave t) x b := by
    change (d.dipole • F - floorCoupling d.dipole • state p t b : Amp) x = _
    rw [h₁]
    change (d.dipole • F : Amp) x - (floorCoupling d.dipole • state p t b : Amp) x = _
    rw [h₂, h₃]
    change d.dipole • F x - floorCoupling d.dipole • ((p.s t b).toLp 2 volume) x = _
    rw [h₄, h₅, p.density_eq]
    rfl
  rw [he]
  simp only [DipolarHarmonicTrap.interactionField, hG, reference, Complex.ofReal_add]
  constructor
  · apply Complex.ext <;> simp [Complex.mul_im, hr]
  · ring

/-- Nonnegative part of the nonlocal interaction energy. -/
def nonlocalEnergy (p : Trajectory d) (t : ℝ) : ℝ :=
  (∑ b, inner ℝ ((p.s t b).toLp 2 volume)
    (residual d.dipole (fun j => (p.s t j).toLp 2 volume) b)) / 2

/-- Total magnetization along one Cartesian axis. -/
def magnetization (p : Trajectory d) (t : ℝ) (b : Spin) : ℝ := (∫ x, p.s t b x).re

/-- Energy of the full laboratory Hamiltonian, including the external Zeeman term. -/
def energy (p : Trajectory d) (t : ℝ) : ℝ :=
  kinetic (p.u t) + (∫ x, stored (reference d) (p.wave t) x) + nonlocalEnergy p t +
    ∑ b, d.zeeman t b * magnetization p t b

/-- First variation of the residual energy along an arbitrary differentiable density path. -/
lemma residual_variation (c : ℝ) {s : ℝ → Spin → Amp} {v : Spin → Amp} {t : ℝ}
    (h : ∀ b, HasDerivAt (fun z => s z b) (v b) t) :
    HasDerivAt (fun z => (∑ b, inner ℝ (s z b) (residual c (s z) b)) / 2)
      (∑ b, inner ℝ (residual c (s t) b) (v b)) t := by
  have hd b : HasDerivAt (fun z => residual c (s z) b) (residual c v b) t := by
    apply HasDerivAt.sub
    · have ht a :=
        (DipolarBogoliubovGenerator.transfer (entry b a)).hasFDerivAt.comp_hasDerivAt t (h a)
      simpa only [Pi.smul_def, Function.comp_def] using
        (HasDerivAt.fun_sum (u := Finset.univ) fun a _ => ht a).const_smul c
    · simpa only [Pi.smul_def] using (h b).const_smul (floorCoupling c)
  apply ((HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
    (h b).inner ℝ (hd b)).div_const 2).congr_deriv
  rw [Finset.sum_add_distrib]
  change (pairing (s t) (residual c v) + pairing v (residual c (s t))) / 2 = _
  rw [pairing_symm]
  simp only [pairing, real_inner_comm (v _) (residual _ _ _)]
  ring

private lemma nonlocal_rate (p : Trajectory d) (t : ℝ) :
    HasDerivAt (nonlocalEnergy p) (pairing (remainder p t) (slope p t)) t :=
  residual_variation d.dipole (p.deriv_two t)

private lemma integral_one (f : 𝓢(Wave, ℂ)) :
    L1.integralCLM (f.toLp 1 volume) = ∫ x, f x := by
  rw [← L1.integral_eq, L1.integral_eq_integral]
  exact integral_congr_ae (f.coeFn_toLp 1 volume)

/-- Differentiate the integrated spin density in the particle's laboratory frame. -/
lemma mag_rate (p : Trajectory d) (t : ℝ) (b : Spin) :
    HasDerivAt (fun z => magnetization p z b) ((∫ x, p.ds t b x).re) t := by
  have h := (L1.integralCLM (α := Wave) (μ := volume) (E := ℂ)).hasFDerivAt.comp_hasDerivAt t
    (p.deriv_one t b)
  simpa only [Function.comp_def, integral_one, magnetization, Complex.reCLM_apply] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

/-- The strong equation in the ordinary Fourier coordinates of a Schwartz velocity. -/
lemma laboratory_fourier (p : Trajectory d) {t : ℝ} (ht : 0 ≤ t) (i : Spin) :
    ∀ᵐ k : Wave, 𝓕 (p.w t i) k = -Complex.I *
      ((dispersion k : ℝ) * 𝓕 (fun x => p.wave t x i) k + 𝓕 (p.f t i) k) := by
  have h := p.strong t ht
  obtain ⟨v, hv, he⟩ := p.regular.momentum t ht i
  obtain ⟨v', hv', he'⟩ := h.equation i
  rw [← hv.unique hv'] at he'
  apply volume_kinetic.ae_le
  filter_upwards [he, he', h.represents i] with k hk hk' hu
  rw [hu, hk, ← p.full t i, ← SchwartzMap.fourier_coe] at hk'
  simpa [field, reference, DipolarSpinor.fieldCoupling] using hk'

private lemma kinetic_rate (p : Trajectory d) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun z => kinetic (p.u z))
      (-(2 * ∫ x, ∑ i, inner ℝ (p.f t i x) (p.w t i x))) t := by
  have h := p.strong t ht
  have hw := laboratory_fourier p ht
  apply (kinetic_power h).congr_deriv
  rw [integral_finsetSum _ (fun i _ => integrable_pair _ _), Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← parseval_pair (p.f t i) (p.w t i), ← mul_neg, ← integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards [hw i] with k hk
  rw [hk, ← p.full t i, ← SchwartzMap.fourier_coe]
  simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.mul_re, Complex.mul_im]
  ring

private lemma force_split (p : Trajectory d) (t : ℝ) :
    ∀ᵐ x : Wave, ∀ i, p.f t i x = p.q t i x + ∑ b,
      (d.zeeman t b + (remainder p t b x).re) • (DipolarSpinor.spinOne b *ᵥ p.wave t x) i := by
  filter_upwards [ae_all_iff.mpr (field_eq p t)] with x hx i
  have hq := congrFun (p.regular.orbital t i) x
  rw [← internal_contact (reference d) rfl (p.wave t) t] at hq
  rw [congrFun (p.full t i) x, hq]
  change force d t (p.wave t) i x = internalForce (reference d) t (p.wave t) i x + _
  simp only [internalForce, force, ← spin.eq_def, DipolarSpinor.fieldCoupling,
    sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply]
  simp_rw [fun b => (hx b).2]
  simp [reference, DipolarHarmonicTrap.interactionField, Complex.real_smul, Fin.sum_univ_three,
    (hx 0).1, (hx 1).1, (hx 2).1, remainder]
  ring

private lemma work_pointwise (p : Trajectory d) (t : ℝ)
    (w ds : Spin → 𝓢(Wave, ℂ))
    (hds : ∀ b x, ds b x = (spinSlope (p.wave t x) (fun i => w i x) b : ℂ)) :
    ∀ᵐ x : Wave, 2 * ∑ i, inner ℝ (p.f t i x) (w i x) =
      2 * (∑ i, inner ℝ (p.q t i x) (w i x)) +
      (∑ b, d.zeeman t b * (ds b x).re) +
      ∑ b, inner ℝ (remainder p t b x) (ds b x) := by
  filter_upwards [force_split p t] with x hx
  simp_rw [hx, inner_add_left, sum_inner, real_inner_smul_left, hds, Complex.ofReal_re]
  have he (z : ℂ) (a : ℝ) : inner ℝ z (a : ℂ) = z.re * a := by
    simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply, mul_comm]
  simp only [he, spinSlope, Fin.sum_univ_three]
  ring

/-- First variation of the nonkinetic force in an arbitrary spatial direction. -/
lemma force_pairing (p : Trajectory d) (t : ℝ)
    (w ds : Spin → 𝓢(Wave, ℂ))
    (hds : ∀ b x, ds b x = (spinSlope (p.wave t x) (fun i => w i x) b : ℂ)) :
    2 * (∫ x, ∑ i, inner ℝ (p.f t i x) (w i x)) =
      2 * (∫ x, ∑ i, inner ℝ (p.q t i x) (w i x)) +
      (∑ b, d.zeeman t b * (∫ x, ds b x).re) +
      ∑ b, inner ℝ (residual d.dipole (fun j => (p.s t j).toLp 2 volume) b)
        ((ds b).toLp 2 volume) := by
  have hi b : Integrable (fun x => inner ℝ (remainder p t b x) (ds b x)) := by
    apply (L2.integrable_inner (𝕜 := ℝ) (remainder p t b) ((ds b).toLp 2 volume)).congr
    filter_upwards [(ds b).coeFn_toLp 2 volume] with x hx
    rw [hx]
  have hq := (integrable_finsetSum Finset.univ (fun i _ => integrable_pair (p.q t i) (w i)))
  have hz (b : Spin) : Integrable (fun x => d.zeeman t b * (ds b x).re) :=
    (ds b).integrable.re.const_mul _
  have hl b : (∫ x, inner ℝ (remainder p t b x) (ds b x)) =
      inner ℝ (remainder p t b) ((ds b).toLp 2 volume) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(ds b).coeFn_toLp 2 volume] with x hx
    rw [hx]
  have hsum : Integrable (fun x => 2 * (∑ i, inner ℝ (p.q t i x) (w i x)) +
      ∑ b, d.zeeman t b * (ds b x).re) :=
    (hq.const_mul 2).add (integrable_finsetSum Finset.univ (fun b _ => hz b))
  rw [← integral_const_mul, integral_congr_ae (work_pointwise p t w ds hds),
    integral_add hsum (integrable_finsetSum Finset.univ (fun b _ => hi b)),
    integral_add (hq.const_mul 2) (integrable_finsetSum _ (fun b _ => hz b)),
    integral_const_mul, integral_finsetSum _ (fun b _ => hz b),
    integral_finsetSum _ (fun b _ => hi b)]
  simp_rw [integral_const_mul, hl]
  have hr b : (∫ x, (ds b x).re) = (∫ x, ds b x).re :=
    integral_re (ds b).integrable
  simp only [hr, remainder]

/-- Exact work law. Only explicit time variation of the applied Zeeman field remains in the
laboratory Hamiltonian, for arbitrary mixed spin density and either sign of both interactions. -/
lemma energy_rate (p : Trajectory d) {t : ℝ} (ht : 0 ≤ t) {v : Spin → ℝ}
    (hb : ∀ b, HasDerivAt (fun z => d.zeeman z b) (v b) t) :
    HasDerivAt (energy p) (∑ b, v b * magnetization p t b) t := by
  apply ((((kinetic_rate p ht).add (stored_rate p.regular t)).add (nonlocal_rate p t)).add
    (HasDerivAt.fun_sum (u := Finset.univ) fun b _ => (hb b).mul (mag_rate p t b))).congr_deriv
  simp only [Finset.sum_add_distrib, pairing, remainder, slope]
  linarith only [force_pairing p t (p.w t) (p.ds t) (p.slope_eq t)]

/-! ## C. Long-time heating -/

/-- Total particle number in the ordinary, unweighted spatial norm. -/
def mass (p : Trajectory d) (t : ℝ) : ℝ := ∑ i, ‖(p.orbital t i).toLp 2 volume‖ ^ 2

/-- The conserved particle number is the spatial integral of the spinor density. -/
lemma mass_integral (p : Trajectory d) (t : ℝ) :
    mass p t = ∫ x, density (p.wave t) x := by
  have hi i : Integrable (fun x => ‖p.orbital t i x‖ ^ 2) := by
    simpa only [← real_inner_self_eq_norm_sq] using integrable_pair (p.orbital t i) (p.orbital t i)
  unfold density
  simp_rw [← p.wave_eq]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(p.orbital t i).coeFn_toLp 2 volume] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- The full multiplicative force contributes no local particle source. -/
lemma particle_work (p : Trajectory d) (t : ℝ) :
    ∀ᵐ x : Wave, ∑ i, inner ℝ (Complex.I * p.wave t x i) (p.f t i x) = 0 := by
  filter_upwards [ae_all_iff.mpr (field_eq p t)] with x hx
  let z := p.wave t x
  let A b := d.zeeman t b + (reference d).spinContact * spin (p.wave t) x b +
    (remainder p t b x).re
  let H := DipolarSpinor.fieldCoupling DipolarSpinor.spinOne A
  have hf i : p.f t i x =
      ((trap d x + d.densityContact * density (p.wave t) x : ℝ) : ℂ) * z i + (H *ᵥ z) i := by
    rw [congrFun (p.full t i) x]
    simp only [force, ← spin.eq_def, H, DipolarSpinor.fieldCoupling, sum_mulVec, smul_mulVec,
      Finset.sum_apply, Pi.smul_apply]
    simp_rw [fun b => (hx b).2]
    simp [A, z, trap, density, Fin.sum_univ_three, Complex.real_smul, remainder,
      (hx 0).1, (hx 1).1, (hx 2).1]
    ring
  have hz := (DipolarSpinor.fieldCoupling_isHermitian DipolarSpinor.spinOne_isHermitian
    A).im_star_dotProduct_mulVec_self z
  change (∑ i, star (z i) * (H *ᵥ z) i).im = 0 at hz
  rw [Complex.im_sum] at hz
  rw [← hz]
  apply Finset.sum_congr rfl
  intro i _
  rw [hf]
  change inner ℝ (Complex.I * z i) _ = _
  simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- The laboratory dynamics conserve the ordinary particle number, including spin mixing. -/
lemma mass_conserved (p : Trajectory d) {t : ℝ} (ht : 0 ≤ t) : mass p t = mass p 0 := by
  have hd z (hz : 0 ≤ z) : HasDerivAt (mass p) 0 z := by
    apply (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (p.wave_deriv z i).norm_sq).congr_deriv
    have he i : inner ℝ ((p.orbital z i).toLp 2 volume) ((p.w z i).toLp 2 volume) =
        ∫ x, inner ℝ (Complex.I * p.wave z x i) (p.f z i x) := by
      rw [L2.inner_def]
      have rep : (∫ x, inner ℝ (((p.orbital z i).toLp 2 volume) x)
          (((p.w z i).toLp 2 volume) x)) = ∫ x, inner ℝ (p.orbital z i x) (p.w z i x) := by
        apply integral_congr_ae
        filter_upwards [(p.orbital z i).coeFn_toLp 2 volume, (p.w z i).coeFn_toLp 2 volume]
          with x hh hw
        rw [hh, hw]
      rw [rep, ← parseval_pair (p.orbital z i) (p.w z i)]
      have hi := parseval_pair (Complex.I • p.orbital z i) (p.f z i)
      simp only [FourierTransform.fourier_smul, smul_apply, smul_eq_mul] at hi
      simp_rw [← p.wave_eq z i]
      rw [← hi]
      apply integral_congr_ae
      filter_upwards [laboratory_fourier p hz i] with k hk
      rw [hk]
      have hw : (fun x => p.wave z x i) = (p.orbital z i : Wave → ℂ) :=
        funext fun x => (p.wave_eq z i x).symm
      rw [hw, ← SchwartzMap.fourier_coe]
      simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.mul_re, Complex.mul_im]
      ring
    have hi i : Integrable (fun x => inner ℝ (Complex.I * p.wave z x i) (p.f z i x)) := by
      simpa only [smul_apply, smul_eq_mul, p.wave_eq] using
        integrable_pair (Complex.I • p.orbital z i) (p.f z i)
    simp_rw [he, ← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => hi i)]
    rw [integral_congr_ae (particle_work p z)]
    simp
  exact constant_of_has_deriv_right_zero (f := mass p) (a := 0) (b := t)
    (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hd s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩

private lemma spin_bound (ψ : Wave → Spin → ℂ) (x : Wave) (b : Spin) :
    |spin ψ x b| ≤ density ψ x := by
  have hh (a b c d : ℝ) : |2 * (a * d - b * c)| ≤ a^2 + b^2 + c^2 + d^2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a+d), sq_nonneg (a-d), sq_nonneg (b+c), sq_nonneg (b-c)]
  have hs (i j : Spin) := abs_le.mp (hh (ψ x i).re (ψ x i).im (ψ x j).re (ψ x j).im)
  fin_cases b <;>
    simp [spin, DipolarSpinor.spinDensity, DipolarSpinor.spinOne, mulVec, dotProduct, density,
      Fin.sum_univ_three, Complex.mul_re, Complex.mul_im, Complex.sq_norm, Complex.normSq_apply,
      abs_le] <;>
    constructor <;> nlinarith [(hs 0 1).1, (hs 0 1).2, (hs 1 2).1, (hs 1 2).2,
      (hs 2 0).1, (hs 2 0).2, sq_nonneg (ψ x 0).re, sq_nonneg (ψ x 0).im,
      sq_nonneg (ψ x 1).re, sq_nonneg (ψ x 1).im, sq_nonneg (ψ x 2).re, sq_nonneg (ψ x 2).im]

/-- Each Cartesian component of the magnetization is bounded by the particle number. -/
lemma mag_bound (p : Trajectory d) {t : ℝ} (ht : 0 ≤ t) (b : Spin) :
    |magnetization p t b| ≤ mass p 0 := by
  rw [← mass_conserved p ht, mass_integral]
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  apply integral_mono ((p.s t b).integrable.norm)
  · unfold density
    apply integrable_finsetSum
    intro i _
    simpa only [real_inner_self_eq_norm_sq, p.wave_eq] using
      integrable_pair (p.orbital t i) (p.orbital t i)
  · intro x
    simpa only [p.density_eq, Complex.norm_real, Real.norm_eq_abs] using spin_bound (p.wave t) x b

/-- Cumulative applied-field variation, in the sum of the absolute Cartesian components. -/
def variation (v : ℝ → DipolarTensor.Cartesian) (t : ℝ) : ℝ :=
  ∫ z in 0..t, ∑ b, |v z b|

lemma abs_dot_le (a m : Spin → ℝ) {N : ℝ} (hm : ∀ b, |m b| ≤ N) :
    |∑ b, a b * m b| ≤ N * ∑ b, |a b| := by
  calc
    _ ≤ ∑ b, |a b * m b| := Finset.abs_sum_le_sum_abs ..
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ => by rw [abs_mul, mul_comm N]; gcongr; exact hm b

private lemma field_bound {v : ℝ → DipolarTensor.Cartesian} (hv : Continuous v)
    (hB : ∀ s b, HasDerivAt (fun z => d.zeeman z b) (v s b) s) {t : ℝ} (ht : 0 ≤ t) :
    (∑ b, |d.zeeman t b|) ≤ (∑ b, |d.zeeman 0 b|) + variation v t := by
  have hc b : Continuous (fun s => v s b) := (continuous_apply b).comp hv
  have hb b : |d.zeeman t b| ≤ |d.zeeman 0 b| + ∫ z in 0..t, |v z b| := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ => hB s b) ((hc b).intervalIntegrable ..)
    calc
      _ = |d.zeeman 0 b + ∫ s in 0..t, v s b| := by rw [he]; ring_nf
      _ ≤ _ := (abs_add_le ..).trans
        (add_le_add le_rfl (intervalIntegral.abs_integral_le_integral_abs ht))
  have hh := Finset.sum_le_sum (s := Finset.univ) fun b _ => hb b
  simpa only [Finset.sum_add_distrib, variation,
    intervalIntegral.integral_finsetSum (fun b _ => (hc b).abs.intervalIntegrable 0 t)] using hh

private lemma energy_bound (p : Trajectory d) {v : ℝ → DipolarTensor.Cartesian}
    (hv : Continuous v) (hB : ∀ s b, HasDerivAt (fun z => d.zeeman z b) (v s b) s)
    {t : ℝ} (ht : 0 ≤ t) :
    |energy p t - energy p 0| ≤ mass p 0 * variation v t := by
  have hc b : Continuous (fun s => v s b) := (continuous_apply b).comp hv
  have hm b : Continuous (fun s => magnetization p s b) :=
    continuous_iff_continuousAt.mpr fun s => (mag_rate p s b).continuousAt
  have hw : Continuous (fun s => ∑ b, v s b * magnetization p s b) :=
    continuous_finsetSum _ fun b _ => (hc b).mul (hm b)
  have ha : Continuous (fun s => ∑ b, |v s b|) := continuous_finsetSum _ fun b _ => (hc b).abs
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => energy_rate p ((Set.uIcc_of_le ht ▸ hs).1) (hB s))
    (hw.intervalIntegrable 0 t), variation, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
  apply intervalIntegral.integral_mono_on ht (hw.abs.intervalIntegrable ..)
    ((ha.const_mul _).intervalIntegrable ..)
  intro s hs
  exact abs_dot_le _ _ (mag_bound p hs.1)

/-- Separates the final Zeeman amplitude from the accumulated work estimate. -/
lemma kinetic_bound_at_endpoint (p : Trajectory d) {v : ℝ → DipolarTensor.Cartesian}
    (hv : Continuous v) (hB : ∀ s b, HasDerivAt (fun z => d.zeeman z b) (v s b) s)
    (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    {t : ℝ} (ht : 0 ≤ t) :
    kinetic (p.u t) ≤ energy p 0 + mass p 0 * ((∑ b, |d.zeeman t b|) + variation v t) := by
  have hl : 0 ≤ ∫ x, stored (reference d) (p.wave t) x :=
    integral_nonneg fun x => (stored_nonneg_iff (reference d)).2 ⟨hc, hs⟩ _ x
  have hd : 0 ≤ nonlocalEnergy p t :=
    div_nonneg (residual_nonneg d.dipole (state p t)) (by norm_num)
  have hz := abs_dot_le (d.zeeman t) _ (mag_bound p ht)
  have he := (le_abs_self _).trans (energy_bound p hv hB ht)
  unfold energy at he ⊢
  linarith [neg_le_of_abs_le hz]

/-- The initial laboratory energy and the magnetic variation alone bound the kinetic energy
at every future time. No condition on the Fourier polarization of the spin density is needed. -/
lemma kinetic_bound (p : Trajectory d) {v : ℝ → DipolarTensor.Cartesian}
    (hv : Continuous v) (hB : ∀ s b, HasDerivAt (fun z => d.zeeman z b) (v s b) s)
    (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    {t : ℝ} (ht : 0 ≤ t) :
    kinetic (p.u t) ≤ energy p 0 + mass p 0 *
      ((∑ b, |d.zeeman 0 b|) + 2 * variation v t) := by
  apply (kinetic_bound_at_endpoint p hv hB hc hs ht).trans
  have hn : 0 ≤ mass p 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [mul_le_mul_of_nonneg_left (field_bound hv hB ht) hn]

/-- Sublinear cumulative magnetic variation implies zero net kinetic heating at all real
times, even if both dipolar polarizations are present and changing. -/
lemma zero_heating_of_sublinear_variation (p : Trajectory d) {v : ℝ → DipolarTensor.Cartesian}
    (hv : Continuous v) (hB : ∀ s b, HasDerivAt (fun z => d.zeeman z b) (v s b) s)
    (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    (hslow : Tendsto (fun t : ℝ => variation v t / t) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => (kinetic (p.u t) - kinetic (p.u 0)) / t) atTop (𝓝 0) := by
  let A := energy p 0 + mass p 0 * (∑ b, |d.zeeman 0 b|)
  have hA : Tendsto (fun t : ℝ => A / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hu := hA.add (hslow.const_mul (2 * mass p 0))
  have hK : Tendsto (fun t : ℝ => kinetic (p.u t) / t) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (by simpa using hu)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) ht.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right ht]
      dsimp [A]
      linarith [kinetic_bound p hv hB hc hs ht.le]
  simpa only [sub_div, sub_zero] using hK.sub
    (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun t : ℝ => kinetic (p.u 0) / t) atTop (𝓝 0))

/-- A drive that becomes arbitrarily slow also has zero net heating. Its total
variation may be infinite and the direction of the field need not converge. -/
lemma zero_heating_of_speed_tendsto_zero (p : Trajectory d) {v : ℝ → DipolarTensor.Cartesian}
    (hv : Continuous v) (hB : ∀ s b, HasDerivAt (fun z => d.zeeman z b) (v s b) s)
    (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    (hslow : Tendsto (fun t => ∑ b, |v t b|) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => (kinetic (p.u t) - kinetic (p.u 0)) / t) atTop (𝓝 0) := by
  apply zero_heating_of_sublinear_variation p hv hB hc hs
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hslow.eventually_lt_const (half_pos hε))
  let b := max 0 a
  have hb : 0 ≤ b := le_max_left _ _
  have hcont : Continuous (fun s => ∑ j, |v s j|) :=
    continuous_finsetSum _ fun j _ => ((continuous_apply j).comp hv).abs
  have hz : Tendsto (fun t : ℝ => variation v b / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop b, eventually_gt_atTop (0 : ℝ),
    hz.eventually_lt_const (half_pos hε)] with t ht ht' he
  have htail := intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable b t)
    (intervalIntegrable_const (μ := volume)) (fun s hs => (ha s ((le_max_right _ _).trans hs.1)).le)
  rw [intervalIntegral.integral_const, smul_eq_mul] at htail
  have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 b) (hcont.intervalIntegrable b t)
  change variation v b + _ = variation v t at hsum
  have hn : 0 ≤ variation v t :=
    intervalIntegral.integral_nonneg ht'.le fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hn ht'.le), div_lt_iff₀ ht']
  rw [div_lt_iff₀ ht'] at he
  linarith [mul_nonneg hb (half_pos hε).le]

/-- A static field, of any strength or orientation, has zero asymptotic kinetic heating. -/
lemma zero_heating_static (p : Trajectory d) (hB : ∀ t, d.zeeman t = d.zeeman 0)
    (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole)) :
    Tendsto (fun t : ℝ => (kinetic (p.u t) - kinetic (p.u 0)) / t) atTop (𝓝 0) := by
  refine zero_heating_of_sublinear_variation p (v := fun _ => 0) continuous_const ?_ hc hs ?_
  · intro s b
    simpa only [hB, Pi.zero_apply] using hasDerivAt_const s (d.zeeman 0 b)
  · simp [variation]

/-- The velocity of a differentiable periodic magnetic field has the same period. -/
lemma periodic_field_derivative {v : ℝ → DipolarTensor.Cartesian}
    (hB : ∀ s b, HasDerivAt (fun z => d.zeeman z b) (v s b) s)
    {P : ℝ} (hper : Function.Periodic d.zeeman P) :
    Function.Periodic v P := by
  intro t
  funext b
  have h := (hB (t + P) b).comp t ((hasDerivAt_id t).add_const P)
  have e : (fun s => d.zeeman (s + P) b) = fun s => d.zeeman s b :=
    funext fun s => congrFun (hper s) b
  have ht : HasDerivAt (fun s => d.zeeman s b) (v (t + P) b) t := by
    simpa only [Function.comp_def, id_eq, one_mul, mul_one, e] using h
  exact ht.unique (hB t b)

private lemma periodic_speed {v : ℝ → DipolarTensor.Cartesian}
    (hB : ∀ s b, HasDerivAt (fun z => d.zeeman z b) (v s b) s)
    {P : ℝ} (hper : Function.Periodic d.zeeman P) :
    Function.Periodic (fun s => ∑ b, |v s b|) P :=
  fun t => by simp only [periodic_field_derivative hB hper t]

/-- In a periodic drive the available work grows by at most the mass times the componentwise
magnetic variation per cycle. The condensate itself need not recur. -/
lemma periodic_kinetic_bound (p : Trajectory d) {v : ℝ → DipolarTensor.Cartesian}
    (hv : Continuous v) (hB : ∀ s b, HasDerivAt (fun z => d.zeeman z b) (v s b) s)
    {P : ℝ} (hP : 0 < P) (hper : Function.Periodic d.zeeman P)
    (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole)) (n : ℕ) :
    kinetic (p.u (n * P)) ≤ energy p 0 + mass p 0 *
      ((∑ b, |d.zeeman 0 b|) + n * variation v P) := by
  have hp := periodic_speed hB hper
  have hcont : Continuous (fun s => ∑ b, |v s b|) :=
    continuous_finsetSum _ fun b _ => ((continuous_apply b).comp hv).abs
  have hi : variation v (n * P) = n * variation v P := by
    simpa [variation, zsmul_eq_mul] using
      hp.intervalIntegral_add_zsmul_eq (n : ℤ) 0 (fun x y => hcont.intervalIntegrable x y)
  have hz : d.zeeman (n * P) = d.zeeman 0 := by simpa [nsmul_eq_mul] using (hper.nsmul n) 0
  simpa only [hi, hz] using kinetic_bound_at_endpoint p hv hB hc hs
    (show (0 : ℝ) ≤ n * P by positivity)

/-- Continuous-time ceiling on positive net heating in a periodic drive. The allowance
above mass times variation per period becomes arbitrarily small at every sufficiently
late time, including observations between complete cycles. -/
lemma periodic_heating_ceiling (p : Trajectory d) {v : ℝ → DipolarTensor.Cartesian}
    (hv : Continuous v) (hB : ∀ s b, HasDerivAt (fun z => d.zeeman z b) (v s b) s)
    {P : ℝ} (hP : 0 < P) (hper : Function.Periodic d.zeeman P)
    (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t : ℝ in atTop,
      (kinetic (p.u t) - kinetic (p.u 0)) / t ≤ mass p 0 * variation v P / P + ε := by
  have hcont : Continuous (fun s => ∑ b, |v s b|) :=
    continuous_finsetSum _ fun b _ => ((continuous_apply b).comp hv).abs
  let B t := ∑ b, |d.zeeman t b|
  have hBp : Function.Periodic B P := fun t => by simp only [B, hper t]
  have hBc : Continuous B := continuous_finsetSum _ fun b =>
    fun _ => (continuous_iff_continuousAt.mpr fun t => (hB t b).continuousAt).abs
  obtain ⟨M, hM⟩ := (hBp.isBounded_of_continuous hP.ne' hBc).bddAbove
  let C := sSup (variation v '' Set.Icc 0 P)
  have hV : 0 ≤ variation v P :=
    intervalIntegral.integral_nonneg hP.le fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hvar t : variation v t ≤ C + t / P * variation v P := by
    have he := (periodic_speed hB hper).integral_le_sSup_add_zsmul_of_pos
      (hcont.intervalIntegrable 0 P) hP t
    change variation v t ≤ C + ⌊t / P⌋ • variation v P at he
    rw [zsmul_eq_mul] at he
    exact he.trans (by gcongr; exact Int.floor_le _)
  let A := energy p 0 + mass p 0 * (M+C) - kinetic (p.u 0)
  have hz : Tendsto (fun t : ℝ => A / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ), hz.eventually_lt_const hε] with t ht he
  have hb := kinetic_bound_at_endpoint p hv hB hc hs ht.le
  have hbf : B t ≤ M := hM (Set.mem_range_self t)
  have hm : 0 ≤ mass p 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := mul_le_mul_of_nonneg_left (add_le_add hbf (hvar t)) hm
  rw [div_lt_iff₀ ht] at he
  rw [div_le_iff₀ ht]
  dsimp [A] at he
  dsimp [B] at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [hb, he, h]

/-- Fourier representation of the residual interaction paired with an independent test profile. -/
lemma residual_pair_integral (c : ℝ) (s v : Spin → 𝓢(Wave, ℂ)) :
    (∑ b, inner ℝ ((v b).toLp 2 volume) (residual c (fun j => (s j).toLp 2 volume) b)) =
      ∫ k, ∑ b, inner ℝ (𝓕 (v b) k) (mode c k (fun j => 𝓕 (s j) k) b) := by
  rw [show (∑ b, _) = pairing (fun j => (v j).toLp 2 volume)
    (residual c (fun j => (s j).toLp 2 volume)) by rfl, pairing_hat]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (residual_hat c (fun j => (s j).toLp 2 volume)),
    ae_all_iff.mpr (fun j => (𝓕 (v j)).coeFn_toLp 2 volume),
    ae_all_iff.mpr (fun j => (𝓕 (s j)).coeFn_toLp 2 volume)] with k h hv hs
  simp only [h, SchwartzMap.toLp_fourier_eq, hv, hs]

/-- Fourier representation of the residual interaction energy for an arbitrary spin density. -/
lemma residual_integral (c : ℝ) (s : Spin → 𝓢(Wave, ℂ)) :
    (∑ b, inner ℝ ((s b).toLp 2 volume) (residual c (fun j => (s j).toLp 2 volume) b)) =
      ∫ k, ∑ b, inner ℝ (𝓕 (s b) k) (mode c k (fun j => 𝓕 (s j) k) b) :=
  residual_pair_integral c s s

end ColdAtoms.DipolarMixedHeating
