/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarHarmonicLens
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarRotatingGP

/-!
# Averaging in an anisotropic harmonic trap

Three oscillator clocks deform both the kinetic phase and the full dipolar multiplier.

## i. Overview

Each principal axis has its own positive frequency. In the lens chart a laboratory
momentum has components `k j / cos (ν j * t)`. The transfer symbol must be evaluated at
this deformed vector at every time. The determinant of the dilation multiplies the cubic
interaction. The initial Fourier spinor ranges over all three-component integrable amplitudes.

## ii. Key results

- `solution_unique` and `anisotropic_limit` give unique local evolution and its secular limit.
- `wave_duhamel` and `wave_vertex` identify the harmonic propagation and laboratory interaction.
- `spatial_limit` is uniform in time and over every position and spin component.

## iii. Table of contents

- A. Direction-dependent harmonic propagator
- B. Deformed dipolar interaction
- C. High-frequency limit

## iv. References

- R. Carles, P. A. Markowich and C. Sparber, *On the Gross–Pitaevskii equation for trapped
  dipolar quantum gases*. https://arxiv.org/abs/0805.0716
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarAnisotropicLens

open DipolarEuclidean DipolarFastRotation DipolarRotatingGP DipolarHarmonicLens
open Set Metric Filter MeasureTheory
open scoped Topology NNReal FourierTransform

/-- Positive principal-axis frequencies in units with mass and Planck constant one. -/
abbrev Axes := Fin 3 → ℝ

/-! ## A. Direction-dependent harmonic propagator -/

/-- Inverse dilation on momenta and on positions. -/
def stretch (ν : Axes) (t : ℝ) (k : Wave) : Wave :=
  WithLp.toLp 2 (fun j => (width (ν j) t)⁻¹ * k j)

lemma stretch_continuous (ν : Axes) :
    Continuous (fun p : ℝ × Wave => stretch ν p.1 p.2) := by
  apply (PiLp.continuous_toLp _ _).comp
  exact continuous_pi fun j => (((width_continuous (ν j)).comp continuous_fst).inv₀
    (fun p => (width_pos _ p.1).ne')).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp continuous_snd)

private lemma stretch_ne (ν : Axes) (t : ℝ) {k : Wave} (hk : k ≠ 0) : stretch ν t k ≠ 0 := by
  intro h
  apply hk
  ext j
  have he := congrArg (fun y : Wave => y j) h
  change (width (ν j) t)⁻¹ * k j = 0 at he
  exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero (width_pos ..).ne')

/-- Multiplier of the joint dispersive step in the harmonic lens chart. The sign
parameter chooses forward or inverse propagation. -/
def phaseSymbol (ν : Axes) (s t : ℝ) : Symbol where
  toFun k := Complex.exp (((s * κ * ∑ j, clock (ν j) t * k j ^ 2 : ℝ) : ℂ) * Complex.I)
  measurable := by fun_prop
  bound := 1
  norm_le _ := (Complex.norm_exp_ofReal_mul_I _).le

/-- Application of the harmonic lens dispersion to all three spin amplitudes. -/
def disperse (ν : Axes) (s t : ℝ) (a : State) : State :=
  fun i => mulSymbol (phaseSymbol ν s t) (a i)

private lemma phase_isometry (ν : Axes) (s t : ℝ) : Isometry (disperse ν s t) := by
  have iso (v w : Amplitude) : dist (mulSymbol (phaseSymbol ν s t) v)
      (mulSymbol (phaseSymbol ν s t) w) = dist v w := by
    rw [dist_eq_norm, ← mulSymbol_sub, dist_eq_norm, mulSymbol, L1.norm_of_fun_eq_integral_norm,
      L1.norm_eq_integral_norm]
    simp only [norm_mul, phaseSymbol, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hi (v w : Amplitude) : nndist (mulSymbol (phaseSymbol ν s t) v)
      (mulSymbol (phaseSymbol ν s t) w) = nndist v w := NNReal.eq (iso v w)
  exact Isometry.of_dist_eq fun a b => by simp only [dist_pi_def, disperse, hi]

private lemma disperse_zero (ν : Axes) (s t : ℝ) : disperse ν s t 0 = 0 := by
  funext i
  change mulSymbol _ 0 = 0
  simpa using norm_mulSymbol_le (phaseSymbol ν s t) 0

private lemma clock_cont {ν : ℝ} (hν : 0 < ν) : Continuous (clock ν) :=
  (Real.continuous_sin.comp (continuous_const.mul continuous_id)).div
    (continuous_const.mul (width_continuous ν)) (fun t => mul_ne_zero hν.ne' (width_pos _ t).ne')

private lemma along {E : Type*} [NormedAddCommGroup E] (G : ℝ → E → E)
    (hc : ∀ x, Continuous (fun t => G t x))
    (hL : ∀ A : ℝ≥0, ∃ K : ℝ≥0, ∀ t, LipschitzOnWith K (G t) (closedBall 0 A))
    {w : ℝ → E} (hw : Continuous w) : Continuous (fun s => G s (w s)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let A := ‖w t‖₊ + 1
  obtain ⟨K, hK⟩ := hL A
  have ht : w t ∈ ball (0 : E) A := by simp [A]
  have hmem := hw.continuousAt (isOpen_ball.mem_nhds ht)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h₁ : Tendsto (fun s => (K : ℝ) * dist (w s) (w t)) (𝓝 t) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (K : ℝ))).mul
      (tendsto_iff_dist_tendsto_zero.mp (hw.tendsto t))
  have h₂ := tendsto_iff_dist_tendsto_zero.mp ((hc (w t)).tendsto t)
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (by simpa using h₁.add h₂)
  filter_upwards [hmem] with s hs
  exact (dist_triangle _ (G s (w t)) _).trans (add_le_add_left
    ((hK s).dist_le_mul _ (ball_subset_closedBall hs) _ (ball_subset_closedBall ht)) _)

private lemma disperse_along {ν : Axes} (hν : ∀ j, 0 < ν j) (s : ℝ) {w : ℝ → State}
    (hw : Continuous w) : Continuous (fun t => disperse ν s t (w t)) := by
  apply along _ _ (fun _ => ⟨1, fun t => (phase_isometry ν s t).lipschitzWith.lipschitzOnWith⟩) hw
  intro a
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro t
  exact tendsto_mulSymbol (C := 1) (fun _ => le_rfl) (fun k => by
    have hh : Continuous fun r => (phaseSymbol ν s r).toFun k := by
      have hclock (j) := clock_cont (hν j)
      change Continuous (fun r => Complex.exp
        (((s * κ * ∑ j, clock (ν j) r * k j ^ 2 : ℝ) : ℂ) * Complex.I))
      fun_prop
    exact hh.tendsto t) (a i)

/-- Product of the three one-dimensional wave amplitude Jacobians. -/
def prefactor (ν : Axes) (t : ℝ) : ℝ := ∏ j, Real.sqrt ((width (ν j) t)⁻¹)

/-- Quadratic action of the anisotropic Fourier kernel in angular wave vector coordinates. -/
def action3 (ν : Axes) (t : ℝ) (p x : Fin 3 → ℝ) : ℝ :=
  ∑ j, (chirp (ν j) t * x j ^ 2 + (width (ν j) t)⁻¹ * p j * x j -
    clock (ν j) t * p j ^ 2 / 2)

/-- Harmonic propagation of one plane wave of arbitrary angular wave vector. -/
def kernel (ν : Axes) (t : ℝ) (p x : Fin 3 → ℝ) : ℂ :=
  prefactor ν t * Complex.exp (Complex.I * (action3 ν t p x : ℝ))

private lemma prefactor_deriv {ν : Axes} {t : ℝ} (hν : ∀ j, 0 < ν j)
    (ht : ∀ j, 1 / 2 < Real.cos (ν j * t)) :
    HasDerivAt (prefactor ν) (-(∑ j, chirp (ν j) t) * prefactor ν t) t := by
  have hs (j : Fin 3) : HasDerivAt (fun s => Real.sqrt ((width (ν j) s)⁻¹))
      (-chirp (ν j) t * Real.sqrt ((width (ν j) t)⁻¹)) t := by
    have hn := (width_pos (ν j) t).ne'
    have hp := Real.sqrt_pos.mpr (inv_pos.mpr (width_pos (ν j) t))
    have hr := Real.sq_sqrt (inv_nonneg.mpr (width_pos (ν j) t).le)
    apply (((chart_rates (hν j) (ht j)).1).sqrt (inv_ne_zero hn)).congr_deriv
    simp only [inv_eq_one_div] at hp hr ⊢
    field_simp [hn, hp.ne'] at hr ⊢
    linear_combination chirp (ν j) t * hr
  change HasDerivAt (fun s => ∏ j, Real.sqrt ((width (ν j) s)⁻¹)) _ t
  simp only [prefactor, Fin.prod_univ_three, Fin.sum_univ_three]
  apply (((hs 0).mul (hs 1)).mul (hs 2)).congr_deriv
  simp only [Pi.mul_apply]; ring

private lemma partial_second (ν : Axes) (t : ℝ) (p x : Fin 3 → ℝ) (j : Spin) :
    deriv (deriv (fun r : ℝ => kernel ν t p (x + r • Pi.single j 1))) 0 =
      kernel ν t p x * (2 * Complex.I * chirp (ν j) t -
        ((2 * chirp (ν j) t * x j + (width (ν j) t)⁻¹ * p j : ℝ) : ℂ) ^ 2) := by
  let l := 2 * chirp (ν j) t * x j + (width (ν j) t)⁻¹ * p j
  have he (s : ℝ) : action3 ν t p (x + s • Pi.single j 1) =
      action3 ν t p x + l * s + chirp (ν j) t * s ^ 2 := by
    fin_cases j <;> simp [action3, l, Fin.sum_univ_three, Pi.single_apply] <;> ring
  simp only [kernel, he, deriv_const_mul_field']
  rw [phase_second]; ring

/-- The anisotropic propagation kernel solves the Schrödinger equation with the sum of
the three quadratic traps. The Fourier inversion character gives its initial value. -/
lemma kernel_evolution {ν : Axes} {t : ℝ} (hν : ∀ j, 0 < ν j)
    (ht : ∀ j, 1 / 2 < Real.cos (ν j * t)) (p x : Fin 3 → ℝ) :
    kernel ν 0 p x = Complex.exp (Complex.I * ((∑ j, p j * x j : ℝ) : ℂ)) ∧
    HasDerivAt (fun s => kernel ν s p x) (-Complex.I *
      (-(∑ j : Spin, deriv (deriv (fun r : ℝ => kernel ν t p (x + r • Pi.single j 1))) 0) / 2 +
        ((∑ j, (ν j * x j) ^ 2) / 2 : ℝ) * kernel ν t p x)) t := by
  refine ⟨by norm_num [kernel, prefactor, action3, width, clock, chirp], ?_⟩
  have h (j : Spin) := chart_rates (hν j) (ht j)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (((h j).2.1.mul_const (x j ^ 2)).add (((h j).1.mul_const (p j)).mul_const (x j))).sub
      (((h j).2.2.mul_const (p j ^ 2)).div_const 2)
  change HasDerivAt (fun s => action3 ν s p x) _ t at hs
  apply ((prefactor_deriv hν ht).ofReal_comp.mul (phase_deriv hs)).congr_deriv
  simp only [partial_second]
  simp only [kernel, Fin.sum_univ_three]
  push_cast
  ring_nf
  simp [Complex.I_sq]; ring

/-! ## B. Deformed dipolar interaction -/

/-- Pull the transfer wave vector back by the inverse transpose of the coordinate dilation. -/
def deformed (ν : Axes) (t : ℝ) (m : Coupling) : Coupling := fun i q =>
  { toFun := fun k => (m i q).toFun (stretch ν t k)
    measurable := (m i q).measurable.comp ((stretch_continuous ν).comp
      (continuous_const.prodMk continuous_id)).measurable
    bound := (m i q).bound
    norm_le := fun k => (m i q).norm_le (stretch ν t k) }

private lemma dipole_time (ν : Axes) (a b : Spin) (k : Wave) :
    Continuous (fun t => dipoleEntry a b (stretch ν t k)) := by
  by_cases h : k = 0
  · subst k
    have he (t) : stretch ν t 0 = 0 := by ext; simp [stretch]
    simp [he, dipoleEntry, continuous_const]
  · have hc := (stretch_continuous ν).comp (continuous_id.prodMk (continuous_const (y := k)))
    simp only [dipoleEntry, ite_eq_right (stretch_ne ν _ h)]
    have hn (t) : ‖stretch ν t k‖ ≠ 0 := norm_ne_zero_iff.mpr (stretch_ne ν t h)
    have hcoord (j : Spin) : Continuous (fun t => stretch ν t k j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp hc
    fun_prop (disch := first | exact hn _ | exact hcoord _ | exact hc.norm)

private lemma channel_time (ν : Axes) (g₀ g₁ c : ℝ) (l : Channel) (i : Spin) (q : Inputs)
    (k : Wave) : Continuous (fun t => ((channels g₀ g₁ c l) i q).toFun (stretch ν t k)) := by
  rcases l with _ | ⟨⟨b, h⟩, a, j⟩
  · simp [channels, spinOneCoupling, physicalSymbol, continuous_const]
  · exact (Complex.continuous_ofReal.comp (dipole_time ν _ _ k)).mul continuous_const

private lemma cubic_along (ν : Axes) (g₀ g₁ c : ℝ) (l : Channel)
    {w : ℝ → State} (hw : Continuous w) :
    Continuous (fun t => interaction (deformed ν t (channels g₀ g₁ c l)) (w t) (w t) (w t)) := by
  let m := channels g₀ g₁ c l
  apply along (fun t a => interaction (deformed ν t m) a a a) _
    (fun A => ⟨3 * bound m * A ^ 2, fun t => interaction_lipschitz (deformed ν t m) A⟩) hw
  intro a
  apply continuous_iff_continuousAt.mpr
  intro t
  exact tendsto_interaction_symbol (m := fun s => deformed ν s m) (m₀ := deformed ν t m)
    (B := bound m) (fun _ => le_rfl)
    (fun i q k => (channel_time ν g₀ g₁ c l i q k).tendsto t) a

/-! ## C. High-frequency limit -/

/-- Volume Jacobian of the physical-to-lens coordinate change. -/
def jacobian (ν : Axes) (t : ℝ) : ℝ := ∏ j, (width (ν j) t)⁻¹

private lemma jac_bound (ν : Axes) (t : ℝ) : |jacobian ν t| ≤ 8 := by
  have hi (j) : |(width (ν j) t)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr (width_pos ..)), inv_le_iff_one_le_mul₀ (width_pos ..)]
    linarith [show (1 / 2 : ℝ) ≤ width (ν j) t from le_max_left ..]
  simp only [jacobian, Fin.prod_univ_three, abs_mul]
  calc
    _ ≤ (2 * 2 : ℝ) * 2 := mul_le_mul (mul_le_mul (hi 0) (hi 1) (abs_nonneg _) (by norm_num))
      (hi 2) (abs_nonneg _) (by norm_num)
    _ = _ := by norm_num

private lemma jac_cont (ν : Axes) : Continuous (jacobian ν) :=
  continuous_finsetProd _ fun j _ => (width_continuous (ν j)).inv₀ (fun _ => (width_pos ..).ne')

/-- Full cubic, including anisotropic transfer momenta and both dispersive steps. -/
def vertex (ν : Axes) (m : Coupling) (t : ℝ) (a : State) : State :=
  let u := disperse ν (-1) t a
  jacobian ν t • disperse ν 1 t (interaction (deformed ν t m) u u u)

/-- Duhamel equation on the chart for general spinors and all three interactions. -/
def IsSolution (ν : Axes) (g₀ g₁ c : ℝ) (o : Option ℝ) (a : State) (T : ℝ) (u : ℝ → State) :=
  ContinuousOn u (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, u t = a + ∫ s in 0..t,
    ∑ j : Channel, weight o (frequency j) s • vertex ν (channels g₀ g₁ c j) s (u s)

private lemma norm_disperse (ν : Axes) (s t : ℝ) (x : State) : ‖disperse ν s t x‖ = ‖x‖ := by
  simpa [disperse_zero] using (phase_isometry ν s t).dist_eq x 0

private lemma vertex_lip (ν : Axes) (m : Coupling) (t : ℝ) (A : ℝ≥0) :
    LipschitzOnWith (3 * (8 * bound m) * A ^ 2) (vertex ν m t) (closedBall 0 A) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  have hmem (z : State) (hz : z ∈ closedBall (0 : State) A) :
      disperse ν (-1) t z ∈ closedBall (0 : State) A := by
    simpa only [mem_closedBall_zero_iff, norm_disperse] using hz
  simp only [vertex]
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm,
    (phase_isometry ν 1 t).dist_eq]
  have hh := (interaction_lipschitz (deformed ν t m) A).dist_le_mul _ (hmem _ hx) _ (hmem _ hy)
  rw [(phase_isometry ν (-1) t).dist_eq] at hh
  apply (mul_le_mul (jac_bound ..) hh dist_nonneg (by norm_num)).trans_eq
  change (8 : ℝ) * ((3 * bound m * A ^ 2 : ℝ≥0) * dist x y) =
    (3 * (8 * bound m) * A ^ 2 : ℝ≥0) * dist x y
  push_cast; ring

private lemma vertex_bound (ν : Axes) (m : Coupling) (t : ℝ) (A : ℝ≥0) (x : State)
    (hx : x ∈ closedBall (0 : State) A) : ‖vertex ν m t x‖ ≤ (8 * bound m) * (A : ℝ) ^ 3 := by
  rw [vertex, norm_smul, Real.norm_eq_abs, norm_disperse]
  apply (mul_le_mul (jac_bound ν t) (norm_interaction _ _ _ _) (norm_nonneg _) (by norm_num)).trans
  simp only [norm_disperse]
  change 8 * (bound m * ‖x‖ * ‖x‖ * ‖x‖) ≤ _
  have h := mem_closedBall_zero_iff.mp hx
  grw [h, h, h]
  ring_nf
  rfl

/-- Continuous mild solutions agree throughout their common forward interval. -/
lemma solution_unique {ν : Axes} (hν : ∀ j, 0 < ν j) {g₀ g₁ c T : ℝ} {o : Option ℝ}
    {a : State} {u v : ℝ → State} (hu : IsSolution ν g₀ g₁ c o a T u)
    (hv : IsSolution ν g₀ g₁ c o a T v) (hT : 0 ≤ T) : EqOn u v (Icc 0 T) := by
  let m := channels g₀ g₁ c
  let F (t : ℝ) (x : State) := ∑ j, weight o (frequency j) t • vertex ν (m j) t x
  have extend (w : ℝ → State) (hw : IsSolution ν g₀ g₁ c o a T w) :
      ∃ W : ℝ → State, W 0 = a ∧ Continuous W ∧ EqOn w W (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, HasDerivAt W (F t (W t)) t := by
    let V := IccExtend hT ((Icc 0 T).domRestrict w)
    have hc : Continuous V := continuous_IccExtend_iff.mpr
      (continuousOn_iff_continuous_domRestrict.mp hw.1)
    have he (s) (hs : s ∈ Icc 0 T) : V s = w s := IccExtend_of_mem _ _ hs
    have hF : Continuous (fun t => F t (V t)) := continuous_finsetSum _ fun j _ =>
      (weight_continuous _ _).smul ((jac_cont ν).smul
        (disperse_along hν 1 (cubic_along ν _ _ _ j (disperse_along hν (-1) hc))))
    let W := fun t => a + ∫ s in 0..t, F s (V s)
    have hd (t) : HasDerivAt W (F t (V t)) t := (intervalIntegral.integral_hasDerivAt_right
      (hF.intervalIntegrable 0 t) (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt).const_add a
    have hw' : EqOn w W (Icc 0 T) := by
      intro t ht
      rw [hw.2 t ht]
      apply congrArg (a + ·)
      exact intervalIntegral.integral_congr fun s hs =>
        congrArg (F s) (he s (uIcc_subset_Icc ⟨le_rfl, hT⟩ ht hs)).symm
    exact ⟨W, by simp [W], continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt),
      hw', fun t ht => (hd t).congr_deriv (congrArg (F t) ((he t ht).trans (hw' ht)))⟩
  obtain ⟨U, hU, cU, eU, dU⟩ := extend u hu
  obtain ⟨V, hV, cV, eV, dV⟩ := extend v hv
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) cU.continuousOn
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) cV.continuousOn
  let A := (max M N).toNNReal
  have hA : max M N ≤ (A : ℝ) := Real.le_coe_toNNReal _
  let K := ∑ j, 3 * (8 * bound (m j)) * A ^ 2
  have hL (t) : LipschitzOnWith K (F t) (closedBall (0 : State) A) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    simp only [F, dist_eq_norm, ← Finset.sum_sub_distrib] at ⊢
    rw [← dist_eq_norm x y]
    simp only [K, NNReal.coe_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← smul_sub, norm_smul, ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg (weight_norm_le ..)).trans
      ((vertex_lip ν (m j) t A).dist_le_mul x hx y hy)
  apply eU.trans (EqOn.trans ?_ eV.symm)
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => closedBall (0 : State) A)
    (fun t _ => hL t) cU.continuousOn
    (fun t ht => (dU t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => mem_closedBall_zero_iff.mpr ((hM t (Ico_subset_Icc_self ht)).trans
      ((le_max_left ..).trans hA))) cV.continuousOn
    (fun t ht => (dV t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => mem_closedBall_zero_iff.mpr ((hN t (Ico_subset_Icc_self ht)).trans
      ((le_max_right ..).trans hA))) (hU.trans hV.symm)

/-- Positive existence interval independent of the driving frequency, with convergence
of the full spinor in the anisotropic harmonic chart to its charge-zero evolution. -/
lemma anisotropic_limit (ν : Axes) (hν : ∀ j, 0 < ν j) (g₀ g₁ c : ℝ) (a : State) :
    ∃ T > 0, (∀ t ∈ Icc 0 T, ∀ j, 1 / 2 < Real.cos (ν j * t)) ∧ ∃ u : Option ℝ → ℝ → State,
      (∀ o, IsSolution ν g₀ g₁ c o a T (u o)) ∧
      TendstoUniformlyOn (fun ω => u (some ω)) (u none) atTop (Icc 0 T) := by
  let m := channels g₀ g₁ c
  obtain ⟨S, hS, u, hu, hav⟩ := cubic_paths (fun j => vertex ν (m j)) frequency
    (fun j => 8 * bound (m j)) a (fun j w hw => (jac_cont ν).smul
      (disperse_along hν 1 (cubic_along ν _ _ _ j (disperse_along hν (-1) hw))))
    (fun j t A => vertex_lip ν (m j) t A) (fun j t A x hx => vertex_bound ν (m j) t A x hx)
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, (1 / 2 : ℝ) < Real.cos (ν j * t) := by
    apply eventually_all.mpr
    intro j
    exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt
      (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < Real.cos (ν j * 0)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp he
  let T := min S (r / 2)
  have hsub : Icc 0 T ⊆ Icc 0 S := Icc_subset_Icc_right (min_le_left ..)
  refine ⟨T, lt_min hS (by positivity), fun t ht => hball ?_, u, fun o =>
    ⟨(hu o).1.continuousOn, fun t ht => (hu o).2 t (hsub ht)⟩, hav.mono hsub⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  linarith [ht.2.trans (min_le_right S (r / 2))]

/-- Reconstruct the laboratory position dependence in the rotating spin frame. -/
def wave (ν : Axes) (t : ℝ) (a : State) (i : Spin) (x : Wave) : ℂ :=
  prefactor ν t * Complex.exp (Complex.I * ((∑ j, chirp (ν j) t * x j ^ 2 : ℝ) : ℂ)) *
    spatialSpinor (disperse ν (-1) t a) i (stretch ν t x)

/-- Reconstruction is exactly the superposition of the physical harmonic Schrödinger
kernels. The Fourier profile may occupy the entire continuum of momenta. -/
lemma wave_integral (ν : Axes) (t : ℝ) (a : State) (i : Spin) (x : Wave) :
    wave ν t a i x =
      ∫ k : Wave, kernel ν t (fun j => 2 * Real.pi * k j) x * a i k := by
  rw [wave, spatialSpinor_apply, Real.fourierInv_eq', ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [coe_mulSymbol (phaseSymbol ν (-1) t) (a i)] with k hk
  change (prefactor ν t : ℂ) * Complex.exp _ * (_ • mulSymbol (phaseSymbol ν (-1) t) (a i) k) = _
  rw [hk, smul_eq_mul, kernel]
  simp only [phaseSymbol]
  have hh : inner ℝ k (stretch ν t x) = ∑ j, (width (ν j) t)⁻¹ * x j * k j := by
    simp [PiLp.inner_apply, RCLike.inner_apply, stretch]
  rw [hh]
  simp only [mul_assoc, ← mul_assoc (Complex.exp _) (Complex.exp _) _, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [action3, Fin.sum_univ_three]
  push_cast
  ring_nf

/-- The transfer density of a general spinor pair in laboratory position coordinates.
The trap chirp cancels between the bra and ket, leaving the dilation Jacobian. -/
lemma wave_density (ν : Axes) (t : ℝ) (a : State) (i j : Spin) (x : Wave) :
    star (wave ν t a i x) * wave ν t a j x =
      (jacobian ν t : ℂ) * 𝓕⁻ (convolve (reflect (disperse ν (-1) t a i))
        (disperse ν (-1) t a j) : Wave → ℂ) (stretch ν t x) := by
  rw [inverse_convolve, inverse_reflect]
  let θ := ∑ j, chirp (ν j) t * x j ^ 2
  let z := Complex.exp (Complex.I * (θ : ℂ))
  have hz : ‖z‖ = 1 := by
    change ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hp : prefactor ν t ^ 2 = jacobian ν t := by
    simp only [prefactor, jacobian, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => Real.sq_sqrt (inv_nonneg.mpr (width_pos ..).le)
  have he : star z * z = 1 := by simp [Complex.conj_mul', hz]
  let v (l : Spin) := 𝓕⁻ (disperse ν (-1) t a l : Wave → ℂ) (stretch ν t x)
  simp only [wave, spatialSpinor_apply]
  change star ((prefactor ν t : ℂ) * z * v i) * ((prefactor ν t : ℂ) * z * v j) =
    (jacobian ν t : ℂ) * (star (v i) * v j)
  rw [← hp, Complex.ofReal_pow, star_mul', star_mul',
    show star (prefactor ν t : ℂ) = (prefactor ν t : ℂ) from Complex.conj_ofReal _]
  linear_combination (prefactor ν t : ℂ) ^ 2 * star (v i) * v j * he

/-- Physical mean field produced by a pair density, evaluated with a laboratory Fourier
multiplier. The momentum in the multiplier and in the plane wave is the same. -/
def meanField (ν : Axes) (t : ℝ) (m : Symbol) (ρ : Amplitude) (x : Wave) : ℂ :=
  (jacobian ν t : ℂ) * ∫ k : Wave,
    Complex.exp (((2 * Real.pi * inner ℝ (stretch ν t k) x : ℝ) : ℂ) * Complex.I) *
      (m.toFun (stretch ν t k) * ρ k)

private lemma meanField_eq (ν : Axes) (t : ℝ) (m : Coupling) (i : Spin) (q : Inputs)
    (ρ : Amplitude) (x : Wave) :
    meanField ν t (m i q) ρ x = (jacobian ν t : ℂ) *
      𝓕⁻ (mulSymbol (deformed ν t m i q) ρ : Wave → ℂ) (stretch ν t x) := by
  rw [meanField, Real.fourierInv_eq']
  congr 1
  apply integral_congr_ae
  filter_upwards [coe_mulSymbol (deformed ν t m i q) ρ] with k hk
  have e : inner ℝ (stretch ν t k) x = inner ℝ k (stretch ν t x) := by
    simp [stretch, PiLp.inner_apply, RCLike.inner_apply, mul_assoc, mul_left_comm]
  rw [e, hk]; rfl

private lemma disperse_cancel (ν : Axes) (t : ℝ) (a : State) :
    disperse ν (-1) t (disperse ν 1 t a) = a := by
  funext i
  apply Lp.ext
  filter_upwards [coe_mulSymbol (phaseSymbol ν (-1) t) (disperse ν 1 t a i),
    coe_mulSymbol (phaseSymbol ν 1 t) (a i)] with k ho hi
  change mulSymbol _ (disperse ν 1 t a i) k = a i k
  rw [ho]; change _ * mulSymbol _ (a i) k = a i k
  rw [hi, ← mul_assoc]
  simp [phaseSymbol, ← Complex.exp_add]

private lemma spatial_interaction (m : Coupling) (u : State) (i : Spin) (x : Wave) :
    spatialSpinor (interaction m u u u) i x = -Complex.I * ∑ q : Inputs,
      𝓕⁻ (mulSymbol (m i q) (convolve (reflect (u q.1)) (u q.2.1)) : Wave → ℂ) x *
        spatialSpinor u q.2.2 x := by
  let E := (BoundedContinuousFunction.evalCLM ℂ x).comp (Real.Lp.fourierTransformInvCLM Wave ℂ)
  have hE (a : Amplitude) : E a = 𝓕⁻ (a : Wave → ℂ) x := by simp [E]
  change E ((-Complex.I) • ∑ q : Inputs, DipolarEuclidean.vertex (m i q) _ _ _) = _
  rw [map_smul, map_sum, smul_eq_mul]
  simp only [hE, DipolarEuclidean.vertex, inverse_convolve, spatialSpinor_apply]

/-- At the source time each propagated cubic vertex is exactly the laboratory
mean field of the pair density multiplying the third reconstructed spin component. -/
lemma wave_vertex (ν : Axes) (t : ℝ) (a : State) (m : Coupling) (i : Spin) (x : Wave) :
    let u := disperse ν (-1) t a
    wave ν t (vertex ν m t a) i x = -Complex.I * ∑ q : Inputs,
      meanField ν t (m i q) (convolve (reflect (u q.1)) (u q.2.1)) x * wave ν t a q.2.2 x := by
  dsimp only
  let u := disperse ν (-1) t a
  let f := interaction (deformed ν t m) u u u
  have he : disperse ν (-1) t (vertex ν m t a) = jacobian ν t • f := by
    change disperse ν (-1) t (jacobian ν t • disperse ν 1 t f) = _
    rw [← disperse_cancel ν t f]
    conv_lhs => rw [disperse_cancel]
    funext j
    exact mulSymbol_smul _ _ _
  have hJ : spatialSpinor (jacobian ν t • f) = jacobian ν t • spatialSpinor f :=
    (spatialSpinor.restrictScalars ℝ).map_smul _ _
  simp only [wave, he, hJ, Pi.smul_apply, smul_apply, f, spatial_interaction, meanField_eq,
    Finset.mul_sum, Complex.real_smul]
  apply Finset.sum_congr rfl
  intro q _
  ring

private def propagateAt (ν : Axes) (t : ℝ) (i : Spin) (x : Wave) : State →L[ℝ] ℂ :=
  let D := ({ toFun := disperse ν (-1) t
              map_add' := fun a b => funext fun j => mulSymbol_add _ (a j) (b j)
              map_smul' := fun c a => funext fun j => mulSymbol_smul _ c (a j) } :
    State →ₗ[ℝ] State).mkContinuous 1 (fun a => by simp [norm_disperse])
  let E := ((BoundedContinuousFunction.evalCLM ℂ (stretch ν t x)).comp
    ((ContinuousLinearMap.proj i).comp spatialSpinor)).restrictScalars ℝ
  ((prefactor ν t : ℂ) * Complex.exp (Complex.I *
    ((∑ j, chirp (ν j) t * x j ^ 2 : ℝ) : ℂ))) • E.comp D

/-- The nonlinear solution reconstructed in laboratory position is the free harmonic
wave plus the retarded cubic source propagated by the harmonic kernel. -/
lemma wave_duhamel {ν : Axes} (hν : ∀ j, 0 < ν j) {g₀ g₁ c T : ℝ} {o : Option ℝ}
    {a : State} {u : ℝ → State} (hu : IsSolution ν g₀ g₁ c o a T u) {t : ℝ} (ht : t ∈ Icc 0 T)
    (i : Spin) (x : Wave) :
    wave ν t (u t) i x = wave ν t a i x + ∫ s in 0..t, ∫ k : Wave,
      kernel ν t (fun j => 2 * Real.pi * k j) x *
        (∑ j : Channel, weight o (frequency j) s • vertex ν (channels g₀ g₁ c j) s (u s)) i k := by
  let F (s : ℝ) (v : State) := ∑ j, weight o (frequency j) s • vertex ν (channels g₀ g₁ c j) s v
  let P := propagateAt ν t i x
  have hE (a : State) : P a = wave ν t a i x := rfl
  have hT := ht.1.trans ht.2
  let V := IccExtend hT ((Icc 0 T).domRestrict u)
  have hc : Continuous V := continuous_IccExtend_iff.mpr
    (continuousOn_iff_continuous_domRestrict.mp hu.1)
  have hF : Continuous (fun s => F s (V s)) := continuous_finsetSum _ fun j _ =>
    (weight_continuous _ _).smul ((jac_cont ν).smul
      (disperse_along hν 1 (cubic_along ν _ _ _ j (disperse_along hν (-1) hc))))
  have hi : IntervalIntegrable (fun s => F s (u s)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    apply hF.continuousOn.congr
    intro s hs
    have hv : V s = u s := IccExtend_of_mem hT ((Icc 0 T).domRestrict u)
      (uIcc_subset_Icc ⟨le_rfl, hT⟩ ht hs)
    exact congrArg (F s) hv.symm
  rw [← hE, hu.2 t ht, P.map_add]
  change P a + P (∫ s in 0..t, F s (u s)) = _
  rw [← P.intervalIntegral_comp_comm hi, hE]
  exact congrArg (_ + ·) (intervalIntegral.integral_congr fun s _ =>
    (hE _).trans (wave_integral ν t _ i x))

/-- Convergence of the reconstructed spinors uniformly over all positions, all components
and the common time interval. -/
lemma spatial_limit (ν : Axes) (hν : ∀ j, 0 < ν j) (g₀ g₁ c : ℝ) (a : State) :
    ∃ T > 0, (∀ t ∈ Icc 0 T, ∀ j, 1 / 2 < Real.cos (ν j * t)) ∧ ∃ u : Option ℝ → ℝ → State,
      (∀ o, IsSolution ν g₀ g₁ c o a T (u o)) ∧
      ∀ ε > 0, ∀ᶠ ω : ℝ in atTop, ∀ t ∈ Icc 0 T, ∀ i x,
        dist (wave ν t (u (some ω) t) i x) (wave ν t (u none t) i x) < ε := by
  obtain ⟨T, hT, hchart, u, hu, h⟩ := anisotropic_limit ν hν g₀ g₁ c a
  refine ⟨T, hT, hchart, u, hu, fun ε hε => ?_⟩
  have hc : Continuous (prefactor ν) := continuous_finsetProd _ fun j _ =>
    ((width_continuous (ν j)).inv₀ (fun _ => (width_pos ..).ne')).sqrt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hc.continuousOn
  let C := (|M| + 1) * (‖spatialSpinor‖ + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp h) (ε / C) (by positivity)] with ω hω
  intro t ht i x
  let v := disperse ν (-1) t (u (some ω) t)
  let w := disperse ν (-1) t (u none t)
  have he : dist v w < ε / C := by
    rw [(phase_isometry ν (-1) t).dist_eq, dist_comm]; exact hω t ht
  have hh : ‖prefactor ν t‖ ≤ |M| + 1 := (hM t ht).trans (by linarith [le_abs_self M])
  have hx (y : Wave) : dist (spatialSpinor v i y) (spatialSpinor w i y) ≤
      ‖spatialSpinor‖ * dist v w :=
    ((BoundedContinuousFunction.dist_coe_le_dist ..).trans (dist_le_pi_dist _ _ i)).trans
      (spatialSpinor.lipschitzWith.dist_le_mul v w)
  rw [dist_eq_norm, wave, wave, ← mul_sub, norm_mul, norm_mul, Complex.norm_real,
    show ‖Complex.exp (Complex.I * ((∑ j, chirp (ν j) t * x j ^ 2 : ℝ) : ℂ))‖ = 1 by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _, mul_one, ← dist_eq_norm]
  calc
    _ ≤ (|M| + 1) * (‖spatialSpinor‖ * dist v w) :=
      mul_le_mul hh (hx _) dist_nonneg (by positivity)
    _ ≤ C * dist v w := by dsimp [C]; nlinarith [mul_nonneg (abs_nonneg M) (dist_nonneg (x := v)
      (y := w)), dist_nonneg (x := v) (y := w)]
    _ < ε := (lt_div_iff₀' hC).mp he

end ColdAtoms.DipolarAnisotropicLens
