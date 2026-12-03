/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.GrossPitaevskiiMoment
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# The virial identity and Glassey's blow-up theorem for the Gross–Pitaevskii equation

The regularized second moment of a solution of the Gross–Pitaevskii equation with a contact
interaction satisfies an exact virial identity, and with an attractive interaction in dimension
`d ≥ 2` every solution of negative energy with finite second moment blows up in finite time.

## i. Overview

Fix a unit vector `e` and `0 < ε ≤ 1`, and put `h = ε e`. The difference quotient
`Q(t) = ‖û(· + h) - û‖² / ε²` is a regularization of `4π² ∫ (e·x)² |u|²`. Along a solution
`û(t) = F(t) / w` of the Fourier-side equation `∂ₜ û = -i (4π²|ξ|² û + g k ⋆ û)`:

1. `Q' = P`, the regularized momentum `P = 2ε⁻² ⟪Δ_h û, -i a û(· + h)⟫` with
   `a(ξ) = 4π²(|ξ + h|² - |ξ|²) = 4π² ε (2 e·ξ + ε)`. The mean-field term drops out
   (`ColdAtoms.GrossPitaevskiiMoment`).
2. `P' = 32π⁴ ⟪(2 e·ξ + ε) û, (2 e·ξ + ε) û(· + h)⟫ + 8π² g ⟪k(· - h), k⟫`, where `k` is the
   Fourier transform of `|u|²`. The kinetic part comes from `a(ξ)² = (D(ξ + h) - D(ξ)) a(ξ)`. The
   mean-field part comes from `a(ζ) - a(ζ - η) = 8π² η·h` and the symmetry `k(-η) = conj k(η)`.
3. For a contact interaction with `g ≤ 0`, Cauchy–Schwarz bounds `P'` by
   `128π⁴ ‖(e·ξ) û‖² + 8π² g ‖k‖²` plus errors of order `ε` and `‖k(· - h) - k‖`.
4. Summing over the coordinate directions gives `32π² E + 8π² (d - 2) g ‖k‖²`, which is at most
   `32π² E` for `g ≤ 0` and `d ≥ 2`. On a compact time interval the translations of `k`
   converge uniformly, so the errors can be made small by choosing `ε`.
5. The mean value theorem applied to `ΣQ(s) + (T - s) ΣP(s) - A (Ts - s²/2)` gives
   `ΣQ(T) ≤ ΣQ(0) + T ΣP(0) + A T² / 2` with `A` close to `32π² E`. If `E < 0`, the nonnegative
   quantity `ΣQ` would become negative at large times, so the solution cannot be global
   (Glassey).

## ii. Key results

- `ColdAtoms.GrossPitaevskiiVirial.tendsto_shift` : translation is strongly continuous on `L²`.
- `ColdAtoms.GrossPitaevskiiVirial.momentumDeriv_flow` : the kinetic part of the virial identity.
- `ColdAtoms.GrossPitaevskiiVirial.momentumDeriv_nonlinearity` : the mean-field part of the
  virial identity for a contact interaction.
- `ColdAtoms.GrossPitaevskiiVirial.sum_momentumDeriv_le` : the virial inequality for the
  regularized momenta.
- `ColdAtoms.GrossPitaevskiiVirial.sum_quotient_le` : the regularized virial inequality along a
  solution.
- `ColdAtoms.GrossPitaevskiiVirial.not_global_of_energy_neg` : Glassey's blow-up theorem.

## iii. Table of contents

- A. Continuity of translations
- B. The regularized momentum
- C. The kinetic part
- D. The mean-field part
  - D.1. Weighted bounds
  - D.2. The two mean-field integrands
  - D.3. The reflection and the mean-field identity
  - D.4. The mean-field part for a contact interaction
- E. Bounds on the derivative of the momentum
  - E.1. Bounds in one direction
  - E.2. Summing over the coordinate directions
- F. The regularized virial inequality
  - F.1. Uniform continuity of translations on compact sets
  - F.2. The virial inequality along a solution
- G. Glassey's blow-up theorem

## iv. References

* R. T. Glassey, *On the blowing up of solutions to the Cauchy problem for nonlinear Schrödinger
  equations*, J. Math. Phys. 18 (1977), 1794–1797.
* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes 10 (2003),
  Section 6.5.
-/

@[expose] public noncomputable section

namespace ColdAtoms.GrossPitaevskiiVirial

open MeasureTheory Set Filter Topology Sobolev GrossPitaevskiiSobolev GrossPitaevskiiEnergy
  GrossPitaevskiiMoment
open scoped NNReal ENNReal

variable {d : ℕ}

/-! ## A. Continuity of translations -/

private lemma norm_sub_toLp_le {f : Profile d} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemLp g 2 volume) {δ : ℝ} (hδ : 0 ≤ δ) (hfg : eLpNorm (⇑f - g) 2 volume ≤
      ENNReal.ofReal δ) : ‖f - hg.toLp g‖ ≤ δ := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal hδ ((le_of_eq (eLpNorm_congr_ae ?_)).trans hfg)
  filter_upwards [Lp.coeFn_sub f (hg.toLp g), hg.coeFn_toLp] with ξ h₁ h₂
  rw [h₁, Pi.sub_apply, h₂, Pi.sub_apply]

private lemma norm_shift_sub_le {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : MemLp g 2 volume)
    (hgc : HasCompactSupport g) (hgcont : Continuous g) {h : EuclideanSpace ℝ (Fin d)}
    (hh : ‖h‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) (hgδ : ∀ ξ, ‖g (ξ + h) - g ξ‖ ≤ δ) :
    ‖shift h (hg.toLp g) - hg.toLp g‖ ≤
      Real.sqrt (volume (Metric.cthickening 1 (tsupport g))).toReal * δ := by
  set K := Metric.cthickening 1 (tsupport g)
  have hK : volume K < ⊤ := hgc.cthickening.measure_lt_top
  set Δ := fun ξ => g (ξ + h) - g ξ
  have hΔm : AEStronglyMeasurable Δ volume :=
    ((hgcont.comp (continuous_id.add continuous_const)).sub hgcont).aestronglyMeasurable
  have hsupp : Function.support Δ ⊆ K := by
    intro ξ hξ
    by_cases h0 : g ξ = 0
    · have h1 : g (ξ + h) ≠ 0 := by
        intro h1
        exact hξ (by simp [Δ, h1, h0])
      refine Metric.mem_cthickening_of_dist_le ξ (ξ + h) 1 _ (subset_tsupport g h1) ?_
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
      exact hh
    · exact Metric.self_subset_cthickening _ (subset_tsupport g h0)
  have hae : ⇑(shift h (hg.toLp g) - hg.toLp g) =ᵐ[volume] Δ := by
    filter_upwards [Lp.coeFn_sub (shift h (hg.toLp g)) (hg.toLp g),
      shift_apply_ae h (hg.toLp g), hg.coeFn_toLp,
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hg.coeFn_toLp]
      with ξ h₁ h₂ h₃ h₄
    beta_reduce at h₄
    rw [h₁, Pi.sub_apply, h₂, h₃, h₄]
  rw [Lp.norm_def, eLpNorm_congr_ae hae, ← eLpNorm_restrict_eq_of_support_subset hΔm hsupp]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((eLpNorm_le_of_ae_bound hΔm.restrict (ae_of_all _ hgδ)).trans (le_of_eq ?_))
  rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal hK.ne, ENNReal.toReal_ofNat,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num), ← ENNReal.ofReal_mul
    (by positivity), Real.sqrt_eq_rpow, one_div, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]

/-- **Translation is strongly continuous on `L²`.** -/
lemma tendsto_shift (f : Profile d) : Tendsto (fun h => shift h f) (𝓝 0) (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨g, hgc, hfg, hgcont, hgm⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.2 hε3).ne'
  set G := hgm.toLp g
  set V := Real.sqrt (volume (Metric.cthickening 1 (tsupport g))).toReal
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hδ : 0 < ε / 3 / (V + 1) := by positivity
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuous_iff.1
    (hgc.uniformContinuous_of_continuous hgcont) _ hδ
  have hfG : ‖f - G‖ ≤ ε / 3 := norm_sub_toLp_le hgm hε3.le hfg
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) (lt_min hη one_pos)]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hgδ : ∀ ξ, ‖g (ξ + h) - g ξ‖ ≤ ε / 3 / (V + 1) := fun ξ => by
    rw [← dist_eq_norm]
    refine (hu ?_).le
    rw [dist_eq_norm, add_sub_cancel_left]
    exact hh.trans_le (min_le_left _ _)
  have hmid := norm_shift_sub_le hgm hgc hgcont (hh.le.trans (min_le_right _ _)) hδ.le hgδ
  have hVδ : V * (ε / 3 / (V + 1)) < ε / 3 := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hsplit : shift h f - f = shift h (f - G) + (shift h G - G) + (G - f) := by
    rw [map_sub]
    abel
  rw [dist_eq_norm, hsplit]
  calc ‖shift h (f - G) + (shift h G - G) + (G - f)‖
      ≤ ‖shift h (f - G)‖ + ‖shift h G - G‖ + ‖G - f‖ := norm_add₃_le
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [(shift h).norm_map, norm_sub_rev G]
        linarith
    _ = ε := by ring

/-! ## B. The regularized momentum -/

variable {τ : EnergyIndex d} {σ : Index d}
  (m : HartreeWellPosedness.BoundedKernel (EuclideanSpace ℝ (Fin d)))

lemma unweight_embed (gap : τ.s + 2 ≤ σ.s) (F : Profile d) :
    fourier τ.toIndex (embed gap F) = fourier σ F := by
  refine Lp.ext ?_
  filter_upwards [unweight_apply_ae τ.toIndex (embed gap F), unweight_apply_ae σ F,
    amplitude_embed_ae gap F] with ξ h₁ h₂ h₃
  change (unweight τ.toIndex (embed gap F)) ξ = (unweight σ F) ξ
  rw [h₁, h₂, smul_eq_mul, smul_eq_mul]
  exact h₃

/-- The commutator of the dispersion with the translation in terms of the Fourier transform:
`C_h G (ξ) = -i a(ξ) û(ξ + h)`. -/
lemma commutator_apply_ae' (hσ : 1 ≤ σ.s) {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1)
    (F : Profile d) : ⇑(commutator hσ hh F) =ᵐ[volume] fun ξ =>
      -Complex.I * ((dispersion (ξ + h) - dispersion ξ : ℝ) : ℂ) * (fourier σ F) (ξ + h) := by
  filter_upwards [commutator_apply_ae hσ hh F,
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae (unweight_apply_ae σ F)]
    with ξ h₁ h₂
  beta_reduce at h₂
  change _ = _ * (unweight σ F) (ξ + h)
  rw [h₁, h₂, commutatorWeight, smul_eq_mul, smul_eq_mul]
  ring

lemma commutator_embed (gap : τ.s + 2 ≤ σ.s) {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1)
    (F : Profile d) :
    commutator (σ := τ.toIndex) τ.one_le hh (embed gap F) =
      commutator (σ := σ) (by linarith [τ.one_le]) hh F := by
  refine Lp.ext ?_
  filter_upwards [commutator_apply_ae' (σ := τ.toIndex) τ.one_le hh (embed gap F),
    commutator_apply_ae' (σ := σ) (by linarith [τ.one_le]) hh F] with ξ h₁ h₂
  rw [h₁, h₂, unweight_embed]

/-- The regularized momentum `P_h(G) = 2 ‖h‖⁻² ⟪Δ_h û, C_h G⟫` on `Hᵗ` profiles. -/
def momentum (τ : EnergyIndex d) {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1)
    (G : Profile d) : ℝ :=
  2 * (‖h‖ ^ 2)⁻¹ *
    inner ℝ (diff h (fourier τ.toIndex G)) (commutator (σ := τ.toIndex) τ.one_le hh G)

/-- The derivative of the regularized momentum. -/
def momentumDeriv (τ : EnergyIndex d) {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1)
    (G : Profile d) : Profile d →L[ℝ] ℝ :=
  (2 * (‖h‖ ^ 2)⁻¹) • (fderivInnerCLM ℝ (diff h (fourier τ.toIndex G),
    commutator (σ := τ.toIndex) τ.one_le hh G)).comp
      ((diff h ∘L fourier τ.toIndex).prod (commutator (σ := τ.toIndex) τ.one_le hh))

lemma hasFDerivAt_momentum (τ : EnergyIndex d) {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1)
    (G : Profile d) : HasFDerivAt (momentum τ hh) (momentumDeriv τ hh G) G :=
  ((diff h ∘L fourier τ.toIndex).hasFDerivAt.inner ℝ
    (commutator (σ := τ.toIndex) τ.one_le hh).hasFDerivAt).const_mul _

lemma momentumDeriv_apply (τ : EnergyIndex d) {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1)
    (G z : Profile d) : momentumDeriv τ hh G z = 2 * (‖h‖ ^ 2)⁻¹ *
      (inner ℝ (diff h (fourier τ.toIndex z)) (commutator (σ := τ.toIndex) τ.one_le hh G) +
        inner ℝ (diff h (fourier τ.toIndex G)) (commutator (σ := τ.toIndex) τ.one_le hh z)) := by
  simp only [momentumDeriv, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
    Pi.smul_apply, Function.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    smul_eq_mul]
  exact congrArg (2 * (‖h‖ ^ 2)⁻¹ * ·) (add_comm _ _)

/-- **The time derivative of the difference quotient is the regularized momentum.** -/
lemma hasDerivAt_quotient (gap : τ.s + 2 ≤ σ.s) (hm : ∀ η, m.toFun (-η) = m.toFun η)
    {F₀ : Profile d} {T : ℝ} {F : ℝ → Profile d} (hF : (equation σ m).IsMildOn F₀ (Icc 0 T) F)
    {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1) {r : ℝ} (hr : r ∈ Ioo 0 T) :
    HasDerivAt (fun s => quotient h (fourier σ (F s))) (momentum τ hh (embed gap (F r))) r := by
  have hσ : 2 ≤ σ.s := by linarith [τ.one_le]
  have hd := (hasFDerivAt_quotient h _).comp_hasDerivAt r
    (hF.hasDerivAt_map (fourier σ) (rate hσ) (hasDerivAt_fourier_free m hσ) hr)
  refine hd.congr_deriv ?_
  rw [quotientDeriv_apply, map_add, inner_add_right]
  change 2 * (‖h‖ ^ 2)⁻¹ * (_ + inner ℝ (diff h (fourier σ (F r)))
    (diff h (fourier σ (nonlinearity σ m (F r))))) = _
  rw [inner_diff_nonlinearity m hm, add_zero, inner_diff_rate_eq hσ hh, momentum,
    unweight_embed, commutator_embed]

/-- The time derivative of the regularized momentum along a solution. -/
lemma hasDerivAt_momentum_comp (gap : τ.s + 2 ≤ σ.s) {F₀ : Profile d} {T : ℝ}
    {F : ℝ → Profile d} (hF : (equation σ m).IsMildOn F₀ (Icc 0 T) F)
    {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1) {r : ℝ} (hr : r ∈ Ioo 0 T) :
    HasDerivAt (fun s => momentum τ hh (embed gap (F s)))
      (momentumDeriv τ hh (embed gap (F r))
        (flow gap (F r) + embed gap ((equation σ m).nonlinearity (F r)))) r :=
  (hasFDerivAt_momentum τ hh _).comp_hasDerivAt r
    (hF.hasDerivAt_map (embed gap) (flow gap) (hasDerivAt_embed_free m gap) hr)

/-! ## C. The kinetic part -/

private lemma integrable_re_conj_mul (A B : Profile d) :
    Integrable (fun ξ => ((starRingEnd ℂ) (A ξ) * B ξ).re) volume :=
  (L2.integrable_inner (𝕜 := ℂ) A B).re.congr (ae_of_all _ fun ξ => by
    simp
    ring)

lemma fourier_flow_ae (gap : τ.s + 2 ≤ σ.s) (F : Profile d) :
    ⇑(fourier τ.toIndex (flow gap F)) =ᵐ[volume]
      fun ξ => -Complex.I * (dispersion ξ : ℂ) * (fourier σ F) ξ := by
  filter_upwards [unweight_apply_ae τ.toIndex (flow gap F),
    L2.scalarMultiplier_apply_ae (memLp_flowRatio gap) F, unweight_apply_ae σ F] with ξ h₁ h₂ h₃
  have hτ : (weight τ.s ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (weight_pos τ.s ξ).ne'
  change (unweight τ.toIndex (flow gap F)) ξ = _ * (unweight σ F) ξ
  rw [h₁, h₃]
  change _ • (L2.scalarMultiplier (memLp_flowRatio gap) F) ξ = _
  rw [h₂, ratio, smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.ofReal_div]
  field_simp

lemma norm_coordinateWeight_le (τ : EnergyIndex d) {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1)
    (ξ : EuclideanSpace ℝ (Fin d)) : ‖((inner ℝ ξ e / weight τ.s ξ : ℝ) : ℂ)‖ ≤ 1 := by
  have hw := weight_pos τ.s ξ
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hw, div_le_one hw]
  calc |inner ℝ ξ e| ≤ ‖ξ‖ * ‖e‖ := abs_real_inner_le_norm ξ e
    _ ≤ weight τ.s ξ := by
      rw [he, mul_one]
      exact (le_add_of_nonneg_left zero_le_one).trans
        (Real.self_le_rpow_of_one_le (by linarith [norm_nonneg ξ]) τ.one_le)

lemma memLp_coordinateWeight (τ : EnergyIndex d) {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) :
    MemLp (fun ξ => ((inner ℝ ξ e / weight τ.s ξ : ℝ) : ℂ)) ⊤ volume :=
  memLp_top_of_bound (Complex.measurable_ofReal.comp
    ((continuous_id.inner continuous_const).measurable.div
      (measurable_weight τ.s))).aestronglyMeasurable 1
    (ae_of_all _ (norm_coordinateWeight_le τ he))

/-- The coordinate `e·ξ` times the Fourier transform. -/
def coordinate (τ : EnergyIndex d) (e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) :
    Profile d →L[ℝ] Profile d :=
  (L2.scalarMultiplier (memLp_coordinateWeight τ he)).restrictScalars ℝ

lemma coordinate_apply_ae (e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) (G : Profile d) :
    ⇑(coordinate τ e he G) =ᵐ[volume]
      fun ξ => (inner ℝ ξ e : ℂ) * (fourier τ.toIndex G) ξ := by
  filter_upwards [L2.scalarMultiplier_apply_ae _ G, unweight_apply_ae τ.toIndex G] with ξ h₁ h₂
  change (L2.scalarMultiplier _ G) ξ = _ * (unweight τ.toIndex G) ξ
  rw [h₁, h₂, smul_eq_mul, smul_eq_mul, Complex.ofReal_div]
  ring

private lemma dispersion_add_sub (e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) (ε : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    dispersion (ξ + ε • e) - dispersion ξ = 4 * Real.pi ^ 2 * ε * (2 * inner ℝ ξ e + ε) := by
  unfold dispersion
  rw [norm_add_sq_real, inner_smul_right, norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs]
  ring

private lemma kinetic_integrand (D₀ D₁ x ε : ℝ) (hε : ε ≠ 0) (y₀ y₁ : ℂ)
    (ha : D₁ - D₀ = 4 * Real.pi ^ 2 * ε * (2 * x + ε)) :
    2 * (ε ^ 2)⁻¹ * (((starRingEnd ℂ) (-Complex.I * D₁ * y₁ - -Complex.I * D₀ * y₀) *
        (-Complex.I * ((D₁ - D₀ : ℝ) : ℂ) * y₁)).re +
      ((starRingEnd ℂ) (y₁ - y₀) *
        (-Complex.I * ((D₁ - D₀ : ℝ) : ℂ) * (-Complex.I * D₁ * y₁))).re) =
      32 * Real.pi ^ 4 * ((starRingEnd ℂ) (2 * ((x : ℂ) * y₀) + ε * y₀) *
        (2 * (((x + ε : ℝ) : ℂ) * y₁) - ε * y₁)).re := by
  have hL : (starRingEnd ℂ) (-Complex.I * D₁ * y₁ - -Complex.I * D₀ * y₀) *
        (-Complex.I * ((D₁ - D₀ : ℝ) : ℂ) * y₁) + (starRingEnd ℂ) (y₁ - y₀) *
        (-Complex.I * ((D₁ - D₀ : ℝ) : ℂ) * (-Complex.I * D₁ * y₁)) =
      (((D₁ - D₀) ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) y₀ * y₁) := by
    simp only [map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hR : (starRingEnd ℂ) (2 * ((x : ℂ) * y₀) + ε * y₀) * (2 * (((x + ε : ℝ) : ℂ) * y₁) -
      ε * y₁) = (((2 * x + ε) ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) y₀ * y₁) := by
    simp only [map_add, map_mul, Complex.conj_ofReal, map_ofNat]
    push_cast
    ring
  rw [← Complex.add_re, hL, hR, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ha]
  field_simp
  ring

set_option maxHeartbeats 400000 in
/-- The kinetic part of the virial identity, for any `h` equal to `ε e`. -/
lemma momentumDeriv_flow_aux (gap : τ.s + 2 ≤ σ.s) {e : EuclideanSpace ℝ (Fin d)}
    (he : ‖e‖ = 1) {ε : ℝ} (hε : 0 < ε) {h : EuclideanSpace ℝ (Fin d)} (hhe : h = ε • e)
    (hh : ‖h‖ ≤ 1) (F : Profile d) :
    momentumDeriv τ hh (embed gap F) (flow gap F) = 32 * Real.pi ^ 4 *
      inner ℝ ((2 : ℝ) • coordinate τ e he (embed gap F) + ε • fourier τ.toIndex (embed gap F))
        (shift h ((2 : ℝ) • coordinate τ e he (embed gap F)) -
          ε • shift h (fourier τ.toIndex (embed gap F))) := by
  have hnh : ‖h‖ = ε := by rw [hhe, norm_smul, he, mul_one, Real.norm_of_nonneg hε.le]
  rw [momentumDeriv_apply, hnh, inner_eq_integral, inner_eq_integral, inner_eq_integral,
    ← integral_add (integrable_re_conj_mul _ _) (integrable_re_conj_mul _ _),
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  simp only [diff_apply]
  have hU := fourier_flow_ae gap F
  have hCU := commutator_apply_ae' τ.one_le hh (flow gap F)
  have hy : fourier τ.toIndex (embed gap F) = fourier σ F := unweight_embed gap F
  have hX := coordinate_apply_ae (τ := τ) e he (embed gap F)
  have hCG := commutator_apply_ae' (σ := τ.toIndex) τ.one_le hh (embed gap F)
  generalize commutator (σ := τ.toIndex) τ.one_le hh (flow gap F) = CU at hCU ⊢
  generalize commutator (σ := τ.toIndex) τ.one_le hh (embed gap F) = CG at hCG ⊢
  generalize fourier τ.toIndex (flow gap F) = U at hU hCU ⊢
  generalize coordinate τ e he (embed gap F) = X at hX ⊢
  generalize fourier τ.toIndex (embed gap F) = y at hy hX hCG ⊢
  rw [← hy] at hU
  have hmp := (measurePreserving_add_right volume h).quasiMeasurePreserving
  filter_upwards [Lp.coeFn_sub (shift h U) U, shift_apply_ae h U, hU, hmp.ae hU, hCG, hCU,
    Lp.coeFn_sub (shift h y) y, shift_apply_ae h y, Lp.coeFn_add ((2 : ℝ) • X) (ε • y),
    Lp.coeFn_smul (2 : ℝ) X, Lp.coeFn_smul ε y, hX,
    Lp.coeFn_sub (shift h ((2 : ℝ) • X)) (ε • shift h y), shift_apply_ae h ((2 : ℝ) • X),
    hmp.ae (Lp.coeFn_smul (2 : ℝ) X), hmp.ae hX, Lp.coeFn_smul ε (shift h y)]
    with ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇
  beta_reduce at h₄ h₁₅ h₁₆
  have hxe : inner ℝ (ξ + h) e = inner ℝ ξ e + ε := by
    simp [hhe, inner_add_left, inner_smul_left, he]
  simp only [h₁, h₇, h₅, h₆, Pi.sub_apply, h₂, h₈, h₃, h₄, h₉, h₁₃, Pi.add_apply, h₁₀, h₁₁,
    h₁₄, h₁₇, Pi.smul_apply, h₁₂, h₁₅, h₁₆, hxe, Complex.real_smul, Complex.ofReal_ofNat]
  have ha := dispersion_add_sub e he ε ξ
  rw [← hhe] at ha
  exact kinetic_integrand _ _ _ _ hε.ne' _ _ ha

/-- **The kinetic part of the virial identity.** For `h = ε e`, the free flow changes the
regularized momentum by `32π⁴ ⟪(2 e·ξ + ε) û, (2 e·ξ + ε) û(· + h)⟫`. -/
lemma momentumDeriv_flow (gap : τ.s + 2 ≤ σ.s) {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1)
    {ε : ℝ} (hε : 0 < ε) (hh : ‖ε • e‖ ≤ 1) (F : Profile d) :
    momentumDeriv τ hh (embed gap F) (flow gap F) = 32 * Real.pi ^ 4 *
      inner ℝ ((2 : ℝ) • coordinate τ e he (embed gap F) + ε • fourier τ.toIndex (embed gap F))
        (shift (ε • e) ((2 : ℝ) • coordinate τ e he (embed gap F)) -
          ε • shift (ε • e) (fourier τ.toIndex (embed gap F))) :=
  momentumDeriv_flow_aux gap he hε rfl hh F

/-! ## D. The mean-field part -/

/-! ### D.1. Weighted bounds -/

/-- The index `σ - 1`, whose amplitudes carry one more power of `1 + |ξ|`. -/
def lower (gap : τ.s + 2 ≤ σ.s) : Index d :=
  ⟨σ.s - 1, by linarith [τ.one_le], by linarith [τ.half_dim_lt]⟩

lemma modulus_lower (gap : τ.s + 2 ≤ σ.s) (F : Profile d) (ξ : EuclideanSpace ℝ (Fin d)) :
    modulus (lower gap) F ξ = ENNReal.ofReal (1 + ‖ξ‖) * ‖amplitude σ F ξ‖ₑ := by
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ := by positivity
  change _ = _ * modulus σ F ξ
  rw [modulus_eq, modulus_eq, ← mul_assoc, ← ENNReal.ofReal_mul hpos.le]
  congr 2
  change (weight (σ.s - 1) ξ)⁻¹ = (1 + ‖ξ‖) * (weight σ.s ξ)⁻¹
  rw [weight, weight, Real.rpow_sub_one hpos.ne', inv_div, div_eq_mul_inv]

lemma enorm_amplitude_le_lower (gap : τ.s + 2 ≤ σ.s) (F : Profile d)
    (ξ : EuclideanSpace ℝ (Fin d)) : ‖amplitude σ F ξ‖ₑ ≤ modulus (lower gap) F ξ := by
  rw [modulus_lower]
  refine le_mul_of_one_le_left zero_le ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith [norm_nonneg ξ])

lemma enorm_densityAmplitude_le_lower (gap : τ.s + 2 ≤ σ.s) (F : Profile d)
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖densityAmplitude σ F η‖ₑ ≤ autocorrelation (lower gap) F η :=
  (enorm_densityAmplitude_le σ F η).trans (lintegral_mono fun ζ =>
    mul_le_mul' (enorm_amplitude_le_lower gap F ζ) (enorm_amplitude_le_lower gap F (ζ - η)))

private lemma enorm_kernel_le (η : EuclideanSpace ℝ (Fin d)) :
    ‖(m.toFun η : ℂ)‖ₑ ≤ (m.bound : ℝ≥0∞) := by
  rw [← ofReal_norm, Complex.norm_real, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using m.abs_le η)

private lemma enorm_conj (z : ℂ) : ‖(starRingEnd ℂ) z‖ₑ = ‖z‖ₑ := by
  rw [← ofReal_norm, Complex.norm_conj, ofReal_norm]

private lemma enorm_ofReal_mul_le {r C t : ℝ} (hC : 0 ≤ C) (hr : |r| ≤ C * t) (z : ℂ) :
    ‖(r : ℂ)‖ₑ * ‖z‖ₑ ≤ ENNReal.ofReal C * (ENNReal.ofReal t * ‖z‖ₑ) := by
  rw [← mul_assoc, ← ENNReal.ofReal_mul hC, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
  gcongr

private lemma abs_dispersion_sub_le_shift {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    |dispersion (ξ + h) - dispersion ξ| ≤ 4 * (2 * Real.pi) ^ 2 * (1 + ‖ξ + h‖) := by
  refine (abs_dispersion_sub_le_one_add hh ξ).trans ?_
  have : 2 * (2 * Real.pi) ^ 2 * ‖h‖ ≤ 4 * (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_pos]
  exact mul_le_mul_of_nonneg_right this (by positivity)

private lemma abs_dispersion_sub_le_base {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    |dispersion (ξ + h) - dispersion ξ| ≤ 4 * (2 * Real.pi) ^ 2 * (1 + ‖ξ‖) := by
  refine (abs_dispersion_sub_le_one_add hh ξ).trans ?_
  have h₁ : ‖ξ + h‖ ≤ ‖ξ‖ + 1 := (norm_add_le ξ h).trans (by linarith)
  have h₂ : 0 ≤ ‖h‖ := norm_nonneg h
  have h₃ : 0 ≤ ‖ξ‖ := norm_nonneg ξ
  have hπ : 0 < (2 * Real.pi) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hh hπ.le, mul_nonneg hπ.le h₂,
    mul_nonneg (mul_nonneg hπ.le h₂) h₃]

private lemma stronglyMeasurable_dispersionSub (h : EuclideanSpace ℝ (Fin d)) :
    StronglyMeasurable fun ξ : EuclideanSpace ℝ (Fin d) =>
      ((dispersion (ξ + h) - dispersion ξ : ℝ) : ℂ) :=
  (Complex.measurable_ofReal.comp ((measurable_dispersion.comp (measurable_add_const h)).sub
    measurable_dispersion)).stronglyMeasurable

/-! ### D.2. The two mean-field integrands -/

/-- The integrand `a(ξ) m(η) k(η) conj f(ξ) f(ξ + h - η)` of the first mean-field term, with
`a(ξ) = 4π²|ξ + h|² - 4π²|ξ|²`. -/
def forwardIntegrand (σ : Index d) (F : Profile d) (h : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((dispersion (z.1 + h) - dispersion z.1 : ℝ) : ℂ) * ((m.toFun z.2 * densityAmplitude σ F z.2) *
    ((starRingEnd ℂ) (amplitude σ F z.1) * amplitude σ F (z.1 + h - z.2)))

/-- The integrand `a(ξ) conj (m(η) k(η) f(ξ - η)) f(ξ + h)` of the second mean-field term. -/
def backwardIntegrand (σ : Index d) (F : Profile d) (h : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((dispersion (z.1 + h) - dispersion z.1 : ℝ) : ℂ) *
    ((starRingEnd ℂ) ((m.toFun z.2 * densityAmplitude σ F z.2) * amplitude σ F (z.1 - z.2)) *
      amplitude σ F (z.1 + h))

lemma integrable_forwardIntegrand (gap : τ.s + 2 ≤ σ.s) {h : EuclideanSpace ℝ (Fin d)}
    (hh : ‖h‖ ≤ 1) (F : Profile d) :
    Integrable (forwardIntegrand m σ F h) (volume.prod volume) := by
  have hf := stronglyMeasurable_amplitude σ F
  have hk := stronglyMeasurable_densityAmplitude σ F
  have hm : StronglyMeasurable fun η : EuclideanSpace ℝ (Fin d) => (m.toFun η : ℂ) :=
    (Complex.measurable_ofReal.comp m.measurable).stronglyMeasurable
  refine ⟨(((stronglyMeasurable_dispersionSub h).comp_measurable measurable_fst).mul
    (((hm.comp_measurable measurable_snd).mul (hk.comp_measurable measurable_snd)).mul
      ((Complex.continuous_conj.comp_stronglyMeasurable (hf.comp_measurable measurable_fst)).mul
        (hf.comp_measurable ((measurable_fst.add_const h).sub
          measurable_snd))))).aestronglyMeasurable, ?_⟩
  have hbound : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖forwardIntegrand m σ F h z‖ₑ ≤ ENNReal.ofReal (4 * (2 * Real.pi) ^ 2) * m.bound *
        (modulus (lower gap) F z.1 * autocorrelation (lower gap) F z.2 *
          modulus (lower gap) F (z.1 + h - z.2)) := fun z => by
    have ha := enorm_ofReal_mul_le (by positivity) (abs_dispersion_sub_le_base hh z.1)
      (amplitude σ F z.1)
    rw [← modulus_lower gap] at ha
    rw [forwardIntegrand, eNorm_mul, eNorm_mul, eNorm_mul, eNorm_mul, enorm_conj]
    calc _ = ‖((dispersion (z.1 + h) - dispersion z.1 : ℝ) : ℂ)‖ₑ * ‖amplitude σ F z.1‖ₑ *
          ‖(m.toFun z.2 : ℂ)‖ₑ * ‖densityAmplitude σ F z.2‖ₑ *
            ‖amplitude σ F (z.1 + h - z.2)‖ₑ := by ring
      _ ≤ ENNReal.ofReal (4 * (2 * Real.pi) ^ 2) * modulus (lower gap) F z.1 * m.bound *
          autocorrelation (lower gap) F z.2 * modulus (lower gap) F (z.1 + h - z.2) := by
        gcongr
        · exact enorm_kernel_le m z.2
        · exact enorm_densityAmplitude_le_lower gap F z.2
        · exact enorm_amplitude_le_lower gap F _
      _ = _ := by ring
  refine (lintegral_mono hbound).trans_lt ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top) ?_
  have hM := measurable_modulus (lower gap) F
  have hκ := measurable_autocorrelation (lower gap) F
  have hT := (measurePreserving_add_right volume h).prod
    (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ (Fin d))))
  have key := lintegral_shiftPairing_lt_top (lower gap) F (-h)
  rw [← hT.lintegral_comp (f := fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
    modulus (lower gap) F (z.1 + -h) * autocorrelation (lower gap) F z.2 *
      modulus (lower gap) F (z.1 - z.2)) (((hM.comp (measurable_fst.add_const (-h))).mul
    (hκ.comp measurable_snd)).mul (hM.comp measurable_sub))] at key
  refine lt_of_eq_of_lt (lintegral_congr fun z => ?_) key
  simp only [Prod.map_fst, Prod.map_snd, id_eq, add_neg_cancel_right]

lemma integrable_backwardIntegrand (gap : τ.s + 2 ≤ σ.s) {h : EuclideanSpace ℝ (Fin d)}
    (hh : ‖h‖ ≤ 1) (F : Profile d) :
    Integrable (backwardIntegrand m σ F h) (volume.prod volume) := by
  have hf := stronglyMeasurable_amplitude σ F
  have hk := stronglyMeasurable_densityAmplitude σ F
  have hm : StronglyMeasurable fun η : EuclideanSpace ℝ (Fin d) => (m.toFun η : ℂ) :=
    (Complex.measurable_ofReal.comp m.measurable).stronglyMeasurable
  refine ⟨(((stronglyMeasurable_dispersionSub h).comp_measurable measurable_fst).mul
    ((Complex.continuous_conj.comp_stronglyMeasurable
      (((hm.comp_measurable measurable_snd).mul (hk.comp_measurable measurable_snd)).mul
        (hf.comp_measurable measurable_sub))).mul
      (hf.comp_measurable (measurable_fst.add_const h)))).aestronglyMeasurable, ?_⟩
  have hbound : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖backwardIntegrand m σ F h z‖ₑ ≤ ENNReal.ofReal (4 * (2 * Real.pi) ^ 2) * m.bound *
        (modulus (lower gap) F (z.1 + h) * autocorrelation (lower gap) F z.2 *
          modulus (lower gap) F (z.1 - z.2)) := fun z => by
    have ha := enorm_ofReal_mul_le (by positivity) (abs_dispersion_sub_le_shift hh z.1)
      (amplitude σ F (z.1 + h))
    rw [← modulus_lower gap] at ha
    rw [backwardIntegrand, eNorm_mul, eNorm_mul, enorm_conj, eNorm_mul, eNorm_mul]
    calc _ = ‖((dispersion (z.1 + h) - dispersion z.1 : ℝ) : ℂ)‖ₑ *
          ‖amplitude σ F (z.1 + h)‖ₑ * ‖(m.toFun z.2 : ℂ)‖ₑ * ‖densityAmplitude σ F z.2‖ₑ *
            ‖amplitude σ F (z.1 - z.2)‖ₑ := by ring
      _ ≤ ENNReal.ofReal (4 * (2 * Real.pi) ^ 2) * modulus (lower gap) F (z.1 + h) * m.bound *
          autocorrelation (lower gap) F z.2 * modulus (lower gap) F (z.1 - z.2) := by
        gcongr
        · exact enorm_kernel_le m z.2
        · exact enorm_densityAmplitude_le_lower gap F z.2
        · exact enorm_amplitude_le_lower gap F _
      _ = _ := by ring
  refine (lintegral_mono hbound).trans_lt ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
    (lintegral_shiftPairing_lt_top (lower gap) F h)

/-! ### D.3. The reflection and the mean-field identity -/

/-- The reflection `(ξ, η) ↦ (ξ - η, -η)` of `ℝᵈ × ℝᵈ`, an involution. -/
def reflection : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ᵐ
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) where
  toFun z := (z.1 - z.2, -z.2)
  invFun z := (z.1 - z.2, -z.2)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd.neg
  measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd.neg

lemma measurePreserving_reflection :
    MeasurePreserving (reflection (d := d)) (volume.prod volume) (volume.prod volume) :=
  ((MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)).comp
    (measurePreserving_sub_prod volume volume)

private lemma dispersion_sub_sub (h ξ η : EuclideanSpace ℝ (Fin d)) :
    dispersion (ξ + h) - dispersion ξ - (dispersion (ξ - η + h) - dispersion (ξ - η)) =
      2 * (2 * Real.pi) ^ 2 * inner ℝ η h := by
  simp only [dispersion, norm_add_sq_real, inner_sub_left]
  ring

lemma backwardIntegrand_reflection (hm : ∀ η, m.toFun (-η) = m.toFun η) (F : Profile d)
    (h : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    backwardIntegrand m σ F h (reflection z) =
      ((dispersion (z.1 - z.2 + h) - dispersion (z.1 - z.2) : ℝ) : ℂ) *
        ((m.toFun z.2 * densityAmplitude σ F z.2) *
          ((starRingEnd ℂ) (amplitude σ F z.1) * amplitude σ F (z.1 + h - z.2))) := by
  change backwardIntegrand m σ F h (z.1 - z.2, -z.2) = _
  simp only [backwardIntegrand, hm, densityAmplitude_neg, map_mul, Complex.conj_ofReal,
    Complex.conj_conj, sub_neg_eq_add, sub_add_cancel]
  rw [sub_add_eq_add_sub z.1 z.2 h]
  ring

/-- The integrand `8π² (η·h) m(η) k(η) conj f(ξ) f(ξ + h - η)` of the mean-field part. -/
def virialIntegrand (σ : Index d) (F : Profile d) (h : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((2 * (2 * Real.pi) ^ 2 * inner ℝ z.2 h : ℝ) : ℂ) *
    ((m.toFun z.2 * densityAmplitude σ F z.2) *
      ((starRingEnd ℂ) (amplitude σ F z.1) * amplitude σ F (z.1 + h - z.2)))

lemma forward_sub_backward (hm : ∀ η, m.toFun (-η) = m.toFun η) (F : Profile d)
    (h : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    forwardIntegrand m σ F h z - backwardIntegrand m σ F h (reflection z) =
      virialIntegrand m σ F h z := by
  rw [backwardIntegrand_reflection m hm, forwardIntegrand, virialIntegrand, ← sub_mul,
    ← Complex.ofReal_sub, dispersion_sub_sub]

private lemma integrable_backward_reflection (gap : τ.s + 2 ≤ σ.s)
    {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1) (F : Profile d) :
    Integrable (fun z => backwardIntegrand m σ F h (reflection z)) (volume.prod volume) :=
  (measurePreserving_reflection.integrable_comp_emb reflection.measurableEmbedding).2
    (integrable_backwardIntegrand m gap hh F)

lemma integrable_virialIntegrand (gap : τ.s + 2 ≤ σ.s) (hm : ∀ η, m.toFun (-η) = m.toFun η)
    {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1) (F : Profile d) :
    Integrable (virialIntegrand m σ F h) (volume.prod volume) :=
  ((integrable_forwardIntegrand m gap hh F).sub (integrable_backward_reflection m gap hh F)).congr
    (ae_of_all _ fun z => forward_sub_backward m hm F h z)

private lemma conj_densityAmplitude_sub (F : Profile d) (η h : EuclideanSpace ℝ (Fin d)) :
    (starRingEnd ℂ) (densityAmplitude σ F (η - h)) =
      ∫ ξ, (starRingEnd ℂ) (amplitude σ F ξ) * amplitude σ F (ξ + h - η) := by
  rw [densityAmplitude, ← integral_conj]
  congr 1
  funext ξ
  rw [map_mul, Complex.conj_conj, sub_sub_eq_add_sub]

lemma integral_virialIntegrand_right (F : Profile d) (h η : EuclideanSpace ℝ (Fin d)) :
    ∫ ξ, virialIntegrand m σ F h (ξ, η) = ((2 * (2 * Real.pi) ^ 2 * inner ℝ η h : ℝ) : ℂ) *
      ((m.toFun η * densityAmplitude σ F η) * (starRingEnd ℂ) (densityAmplitude σ F (η - h))) := by
  simp only [virialIntegrand]
  rw [integral_const_mul, integral_const_mul, conj_densityAmplitude_sub]

/-- **The mean-field identity.** Symmetrizing the two mean-field terms with the reflection turns
the dispersion difference `a(ξ) - a(ξ - η)` into `8π² η·h`. -/
lemma integral_meanField_eq (gap : τ.s + 2 ≤ σ.s) (hm : ∀ η, m.toFun (-η) = m.toFun η)
    {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1) (F : Profile d) :
    ∫ ξ, ((((dispersion (ξ + h) - dispersion ξ : ℝ) : ℂ) *
        ((starRingEnd ℂ) (amplitude σ F ξ) * meanField m σ F (ξ + h))).re -
      (((dispersion (ξ + h) - dispersion ξ : ℝ) : ℂ) *
        ((starRingEnd ℂ) (meanField m σ F ξ) * amplitude σ F (ξ + h))).re) =
      (∫ z, virialIntegrand m σ F h z ∂(volume.prod volume)).re := by
  have hΦ := integrable_forwardIntegrand m gap hh F
  have hΨ := integrable_backwardIntegrand m gap hh F
  have hA : ∀ ξ, ((dispersion (ξ + h) - dispersion ξ : ℝ) : ℂ) *
      ((starRingEnd ℂ) (amplitude σ F ξ) * meanField m σ F (ξ + h)) =
        ∫ η, forwardIntegrand m σ F h (ξ, η) := fun ξ => by
    simp only [forwardIntegrand, meanField]
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1
    funext η
    ring
  have hB : ∀ ξ, ((dispersion (ξ + h) - dispersion ξ : ℝ) : ℂ) *
      ((starRingEnd ℂ) (meanField m σ F ξ) * amplitude σ F (ξ + h)) =
        ∫ η, backwardIntegrand m σ F h (ξ, η) := fun ξ => by
    simp only [backwardIntegrand, meanField]
    rw [← integral_conj, ← integral_mul_const, ← integral_const_mul]
  have hre : ∀ {G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ},
      Integrable G (volume.prod volume) →
        ∫ ξ, (∫ η, G (ξ, η)).re = (∫ z, G z ∂(volume.prod volume)).re := fun hG => by
    rw [integral_prod _ hG]
    exact integral_re hG.integral_prod_left
  have hΦ' : Integrable (fun ξ => (∫ η, forwardIntegrand m σ F h (ξ, η)).re) volume :=
    hΦ.integral_prod_left.re
  have hΨ' : Integrable (fun ξ => (∫ η, backwardIntegrand m σ F h (ξ, η)).re) volume :=
    hΨ.integral_prod_left.re
  simp only [hA, hB]
  rw [integral_sub hΦ' hΨ', hre hΦ, hre hΨ,
    ← Complex.sub_re, ← measurePreserving_reflection.integral_comp' (backwardIntegrand m σ F h),
    ← integral_sub hΦ (integrable_backward_reflection m gap hh F)]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun z => forward_sub_backward m hm F h z)

/-! ### D.4. The mean-field part for a contact interaction -/

lemma fourier_ae (σ : Index d) (F : Profile d) : ⇑(fourier σ F) =ᵐ[volume] amplitude σ F := by
  filter_upwards [unweight_apply_ae σ F] with ξ h
  exact h

private lemma meanField_integrand (a : ℝ) (f₀ f₁ W₀ W₁ : ℂ) :
    ((starRingEnd ℂ) (-Complex.I * W₁ - -Complex.I * W₀) * (-Complex.I * (a : ℂ) * f₁)).re +
      ((starRingEnd ℂ) (f₁ - f₀) * (-Complex.I * (a : ℂ) * (-Complex.I * W₁))).re =
    ((a : ℂ) * ((starRingEnd ℂ) f₀ * W₁)).re - ((a : ℂ) * ((starRingEnd ℂ) W₀ * f₁)).re := by
  simp only [map_sub, map_mul, map_neg, Complex.conj_I, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The mean-field part of the derivative of the regularized momentum, as an integral of the
amplitude against the mean field. -/
lemma momentumDeriv_nonlinearity_eq (gap : τ.s + 2 ≤ σ.s) {h : EuclideanSpace ℝ (Fin d)}
    (hh : ‖h‖ ≤ 1) (F : Profile d) :
    momentumDeriv τ hh (embed gap F) (embed gap (nonlinearity σ m F)) = 2 * (‖h‖ ^ 2)⁻¹ *
      ∫ ξ, ((((dispersion (ξ + h) - dispersion ξ : ℝ) : ℂ) *
          ((starRingEnd ℂ) (amplitude σ F ξ) * meanField m σ F (ξ + h))).re -
        (((dispersion (ξ + h) - dispersion ξ : ℝ) : ℂ) *
          ((starRingEnd ℂ) (meanField m σ F ξ) * amplitude σ F (ξ + h))).re) := by
  have hσ1 : 1 ≤ σ.s := by linarith [τ.one_le]
  rw [momentumDeriv_apply, unweight_embed, unweight_embed, commutator_embed, commutator_embed,
    inner_eq_integral, inner_eq_integral,
    ← integral_add (integrable_re_conj_mul _ _) (integrable_re_conj_mul _ _)]
  congr 1
  refine integral_congr_ae ?_
  simp only [diff_apply]
  have hf := fourier_ae σ F
  have hN : ⇑(fourier σ (nonlinearity σ m F)) =ᵐ[volume]
      fun ξ => -Complex.I * meanField m σ F ξ := unweight_nonlinearity_ae σ m F
  have hCF := commutator_apply_ae' hσ1 hh F
  have hCN := commutator_apply_ae' hσ1 hh (nonlinearity σ m F)
  generalize commutator hσ1 hh F = CF at hCF ⊢
  generalize commutator hσ1 hh (nonlinearity σ m F) = CN at hCN ⊢
  generalize fourier σ (nonlinearity σ m F) = Nf at hN hCN ⊢
  generalize fourier σ F = y at hf hCF ⊢
  have hmp := (measurePreserving_add_right volume h).quasiMeasurePreserving
  filter_upwards [Lp.coeFn_sub (shift h Nf) Nf, shift_apply_ae h Nf, hN, hmp.ae hN, hCF, hCN,
    Lp.coeFn_sub (shift h y) y, shift_apply_ae h y, hf, hmp.ae hf]
    with ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  beta_reduce at h₄ h₁₀
  simp only [h₁, h₇, Pi.sub_apply, h₂, h₈, h₃, h₄, h₅, h₆, h₉, h₁₀]
  exact meanField_integrand _ _ _ _ _

/-- **Symmetrization.** If `Q(h - η) = Q(η)`, then `∫ (η·h) Q = ½ |h|² ∫ Q`. -/
private lemma integral_inner_mul_symm {h : EuclideanSpace ℝ (Fin d)}
    {Q : EuclideanSpace ℝ (Fin d) → ℂ} (hQ : ∀ η, Q (h - η) = Q η) (hQi : Integrable Q)
    {c : ℝ} (hi : Integrable fun η => ((c * inner ℝ η h : ℝ) : ℂ) * Q η) :
    ∫ η, ((c * inner ℝ η h : ℝ) : ℂ) * Q η = ((c * ‖h‖ ^ 2 / 2 : ℝ) : ℂ) * ∫ η, Q η := by
  have h₁ := integral_sub_left_eq_self (fun η => ((c * inner ℝ η h : ℝ) : ℂ) * Q η)
    (μ := volume) h
  simp only [hQ, inner_sub_left, real_inner_self_eq_norm_sq] at h₁
  have h₂ : ∫ η, ((c * (‖h‖ ^ 2 - inner ℝ η h) : ℝ) : ℂ) * Q η =
      ((c * ‖h‖ ^ 2 : ℝ) : ℂ) * (∫ η, Q η) - ∫ η, ((c * inner ℝ η h : ℝ) : ℂ) * Q η := by
    rw [← integral_const_mul, ← integral_sub (hQi.const_mul _) hi]
    congr 1
    funext η
    push_cast
    ring
  rw [h₂] at h₁
  push_cast at h₁ ⊢
  linear_combination -h₁ / 2

/-- **The mean-field part of the virial identity.** For a contact interaction `m ≡ g`, the mean
field changes the regularized momentum by `8π² g ⟪k(· - h), k⟫`. -/
lemma momentumDeriv_nonlinearity (gap : τ.s + 2 ≤ σ.s) {g : ℝ} (hg : ∀ η, m.toFun η = g)
    {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1) (hh0 : h ≠ 0) (F : Profile d) :
    momentumDeriv τ hh (embed gap F) (embed gap (nonlinearity σ m F)) =
      2 * (2 * Real.pi) ^ 2 * g * inner ℝ (shift (-h) (densityMap τ (embed gap F)))
        (densityMap τ (embed gap F)) := by
  have hm : ∀ η, m.toFun (-η) = m.toFun η := fun η => by rw [hg, hg]
  have hK := densityMap_embed_ae gap F
  generalize densityMap τ (embed gap F) = K at hK ⊢
  have hmp := (measurePreserving_add_right volume (-h)).quasiMeasurePreserving
  have hQ : ∀ η, (g : ℂ) * densityAmplitude σ F (h - η) *
      (starRingEnd ℂ) (densityAmplitude σ F (h - η - h)) =
        (g : ℂ) * densityAmplitude σ F η * (starRingEnd ℂ) (densityAmplitude σ F (η - h)) :=
    fun η => by
      rw [show h - η - h = -η by abel, show h - η = -(η - h) by abel, densityAmplitude_neg,
        densityAmplitude_neg, Complex.conj_conj]
      ring
  have hQK : ∀ᵐ η ∂volume, (g : ℂ) * densityAmplitude σ F η *
      (starRingEnd ℂ) (densityAmplitude σ F (η - h)) =
        (g : ℂ) * ((starRingEnd ℂ) ((shift (-h) K) η) * K η) := by
    filter_upwards [shift_apply_ae (-h) K, hK, hmp.ae hK] with η h₁ h₂ h₃
    beta_reduce at h₃
    rw [h₁, h₂, h₃, ← sub_eq_add_neg]
    ring
  have hQi : Integrable (fun η => (g : ℂ) * densityAmplitude σ F η *
      (starRingEnd ℂ) (densityAmplitude σ F (η - h))) volume :=
    ((L2.integrable_inner (𝕜 := ℂ) (shift (-h) K) K).const_mul (g : ℂ)).congr
      (hQK.mono fun η hη => by beta_reduce; rw [hη, RCLike.inner_apply'])
  have hi := (integrable_virialIntegrand m gap hm hh F).integral_prod_right
  simp only [integral_virialIntegrand_right, hg] at hi
  have key := integral_inner_mul_symm (Q := fun η => (g : ℂ) * densityAmplitude σ F η *
      (starRingEnd ℂ) (densityAmplitude σ F (η - h))) hQ hQi hi
  beta_reduce at key
  have hre : (∫ η, (g : ℂ) * densityAmplitude σ F η *
      (starRingEnd ℂ) (densityAmplitude σ F (η - h))).re = g * inner ℝ (shift (-h) K) K := by
    have h₁ := integral_re hQi
    simp only [RCLike.re_to_complex] at h₁
    rw [inner_eq_integral, ← integral_const_mul, ← h₁]
    refine integral_congr_ae (hQK.mono fun η hη => ?_)
    beta_reduce
    rw [hη, Complex.re_ofReal_mul]
  rw [momentumDeriv_nonlinearity_eq m gap hh F, integral_meanField_eq m gap hm hh F,
    integral_prod_symm _ (integrable_virialIntegrand m gap hm hh F)]
  simp only [integral_virialIntegrand_right, hg]
  rw [key, Complex.re_ofReal_mul, hre]
  have hn : ‖h‖ ≠ 0 := norm_ne_zero_iff.2 hh0
  field_simp

/-! ## E. Bounds on the derivative of the momentum -/

/-! ### E.1. Bounds in one direction -/

lemma norm_coordinate_le {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) (G : Profile d) :
    ‖coordinate τ e he G‖ ≤ ‖G‖ := by
  have := HartreeWellPosedness.norm_scalarMultiplier_le (memLp_coordinateWeight τ he)
    (norm_coordinateWeight_le τ he) G
  rw [one_mul] at this
  exact this

lemma norm_fourier_le (σ : Index d) (G : Profile d) : ‖fourier σ G‖ ≤ ‖G‖ := by
  have := HartreeWellPosedness.norm_scalarMultiplier_le (memLp_inv_weight σ) (M := 1)
    (fun ξ => by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (weight_pos σ.s ξ).le]
      exact inv_le_one_of_one_le₀ (one_le_weight σ.nonneg ξ)) G
  rw [one_mul] at this
  exact this

/-- **The virial bound in one direction.** The kinetic part is bounded by Cauchy–Schwarz and
the mean-field part by `‖k‖² - ‖k‖ ‖k(· - h) - k‖` for an attractive contact interaction. -/
lemma momentumDeriv_le (gap : τ.s + 2 ≤ σ.s) {g : ℝ} (hg : ∀ η, m.toFun η = g) (hg0 : g ≤ 0)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) {ε : ℝ} (hε : 0 < ε) (hh : ‖ε • e‖ ≤ 1)
    (F : Profile d) :
    momentumDeriv τ hh (embed gap F) (flow gap F + embed gap ((equation σ m).nonlinearity F)) ≤
      32 * Real.pi ^ 4 * (2 * ‖coordinate τ e he (embed gap F)‖ +
        ε * ‖fourier τ.toIndex (embed gap F)‖) ^ 2 +
      2 * (2 * Real.pi) ^ 2 * g * ‖densityMap τ (embed gap F)‖ ^ 2 +
      2 * (2 * Real.pi) ^ 2 * (-g) * ‖densityMap τ (embed gap F)‖ *
        ‖shift (-(ε • e)) (densityMap τ (embed gap F)) - densityMap τ (embed gap F)‖ := by
  have hne : ε • e ≠ 0 := smul_ne_zero hε.ne' (by rintro rfl; simp at he)
  rw [map_add, momentumDeriv_flow gap he hε hh,
    show (equation σ m).nonlinearity F = nonlinearity σ m F from rfl,
    momentumDeriv_nonlinearity m gap hg hh hne]
  generalize coordinate τ e he (embed gap F) = X
  generalize fourier τ.toIndex (embed gap F) = y
  generalize densityMap τ (embed gap F) = K
  have hkin : inner ℝ ((2 : ℝ) • X + ε • y) (shift (ε • e) ((2 : ℝ) • X) - ε • shift (ε • e) y) ≤
      (2 * ‖X‖ + ε * ‖y‖) ^ 2 := by
    rw [← map_smul, ← map_sub]
    refine (real_inner_le_norm _ _).trans ?_
    rw [(shift _).norm_map, sq]
    have h₂ : ‖(2 : ℝ)‖ = 2 := Real.norm_of_nonneg (by norm_num)
    have h₁ : ‖(2 : ℝ) • X + ε • y‖ ≤ 2 * ‖X‖ + ε * ‖y‖ := (norm_add_le _ _).trans
      (by rw [norm_smul, norm_smul, h₂, Real.norm_of_nonneg hε.le])
    have h₃ : ‖(2 : ℝ) • X - ε • y‖ ≤ 2 * ‖X‖ + ε * ‖y‖ := (norm_sub_le _ _).trans
      (by rw [norm_smul, norm_smul, h₂, Real.norm_of_nonneg hε.le])
    exact mul_le_mul h₁ h₃ (norm_nonneg _) (by positivity)
  have hmf : g * inner ℝ (shift (-(ε • e)) K) K ≤
      g * ‖K‖ ^ 2 + (-g) * ‖K‖ * ‖shift (-(ε • e)) K - K‖ := by
    have hsplit : inner ℝ (shift (-(ε • e)) K) K =
        ‖K‖ ^ 2 + inner ℝ (shift (-(ε • e)) K - K) K := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
      ring
    have hcs : -inner ℝ (shift (-(ε • e)) K - K) K ≤ ‖shift (-(ε • e)) K - K‖ * ‖K‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    rw [hsplit]
    nlinarith
  have hπ4 : (0 : ℝ) ≤ 32 * Real.pi ^ 4 := by positivity
  have hπ2 : (0 : ℝ) ≤ 2 * (2 * Real.pi) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hkin hπ4, mul_le_mul_of_nonneg_left hmf hπ2]

/-- The per-direction bound with the error terms made explicit. -/
lemma momentumDeriv_le_of_bound (gap : τ.s + 2 ≤ σ.s) {g : ℝ} (hg : ∀ η, m.toFun η = g)
    (hg0 : g ≤ 0) {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hh : ‖ε • e‖ ≤ 1) (F : Profile d) {R η : ℝ}
    (hR : ‖embed gap F‖ ≤ R) (hRK : ‖densityMap τ (embed gap F)‖ ≤ R)
    (hη : ‖shift (-(ε • e)) (densityMap τ (embed gap F)) - densityMap τ (embed gap F)‖ ≤ η) :
    momentumDeriv τ hh (embed gap F) (flow gap F + embed gap ((equation σ m).nonlinearity F)) ≤
      128 * Real.pi ^ 4 * ‖coordinate τ e he (embed gap F)‖ ^ 2 +
        8 * Real.pi ^ 2 * g * ‖densityMap τ (embed gap F)‖ ^ 2 +
        (160 * Real.pi ^ 4 * R ^ 2 * ε + 8 * Real.pi ^ 2 * (-g) * R * η) := by
  refine (momentumDeriv_le m gap hg hg0 he hε hh F).trans ?_
  have ha := (norm_coordinate_le he (embed gap F) (τ := τ)).trans hR
  have hb := (norm_fourier_le τ.toIndex (embed gap F)).trans hR
  have ha0 := norm_nonneg (coordinate τ e he (embed gap F))
  have hb0 := norm_nonneg (fourier τ.toIndex (embed gap F))
  have hk0 := norm_nonneg (densityMap τ (embed gap F))
  have hs0 := norm_nonneg
    (shift (-(ε • e)) (densityMap τ (embed gap F)) - densityMap τ (embed gap F))
  generalize ‖coordinate τ e he (embed gap F)‖ = a at ha ha0 ⊢
  generalize ‖fourier τ.toIndex (embed gap F)‖ = b at hb hb0 ⊢
  generalize ‖densityMap τ (embed gap F)‖ = k at hRK hk0 ⊢
  generalize ‖shift (-(ε • e)) (densityMap τ (embed gap F)) - densityMap τ (embed gap F)‖ = r
    at hη hs0 ⊢
  have hR0 : 0 ≤ R := hb0.trans hb
  have hg' : 0 ≤ -g := neg_nonneg.2 hg0
  have hab : a * b ≤ R ^ 2 := by nlinarith [mul_le_mul ha hb hb0 hR0]
  have hbb : b ^ 2 ≤ R ^ 2 := by nlinarith [mul_le_mul hb hb hb0 hR0]
  have hεε : ε ^ 2 ≤ ε := by nlinarith
  have h₁ : (2 * a + ε * b) ^ 2 ≤ 4 * a ^ 2 + 5 * R ^ 2 * ε := by
    nlinarith [mul_le_mul_of_nonneg_left hab (by positivity : (0 : ℝ) ≤ 4 * ε),
      mul_le_mul hεε hbb (sq_nonneg b) hε.le]
  have h₂ : -g * k * r ≤ -g * R * η :=
    mul_le_mul (mul_le_mul_of_nonneg_left hRK hg') hη hs0 (mul_nonneg hg' hR0)
  have hπ4 : (0 : ℝ) ≤ 32 * Real.pi ^ 4 := by positivity
  have hπ2 : (0 : ℝ) ≤ 8 * Real.pi ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h₁ hπ4, mul_le_mul_of_nonneg_left h₂ hπ2]

/-! ### E.2. Summing over the coordinate directions -/

lemma norm_basis (i : Fin d) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simp [EuclideanSpace.single, PiLp.norm_single]

lemma norm_smul_basis_le {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (i : Fin d) :
    ‖ε • EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by
  rw [norm_smul, norm_basis, mul_one, Real.norm_of_nonneg hε]
  exact hε1

private lemma re_conj_ofReal_mul (r : ℝ) (y : ℂ) :
    ((starRingEnd ℂ) ((r : ℂ) * y) * ((r : ℂ) * y)).re = r ^ 2 * ((starRingEnd ℂ) y * y).re := by
  rw [show (starRingEnd ℂ) ((r : ℂ) * y) * ((r : ℂ) * y) =
      ((r ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) y * y) by
    rw [map_mul, Complex.conj_ofReal]; push_cast; ring, Complex.re_ofReal_mul]

/-- The kinetic energy is the sum of the squared coordinate multipliers. -/
lemma sum_norm_coordinate_sq (G : Profile d) :
    (2 * Real.pi) ^ 2 * ∑ i, ‖coordinate τ (EuclideanSpace.single i 1) (norm_basis i) G‖ ^ 2 =
      inner ℝ G (kinetic τ G) := by
  rw [inner_kinetic_eq]
  simp_rw [← real_inner_self_eq_norm_sq, inner_eq_integral]
  rw [← integral_finsetSum _ (fun i _ => integrable_re_conj_mul _ _), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [fourier_ae τ.toIndex G, ae_all_iff.2 fun i =>
    coordinate_apply_ae (τ := τ) (EuclideanSpace.single i 1) (norm_basis i) G] with ξ h₁ h₂
  simp only [h₂, ← h₁, EuclideanSpace.inner_single_right, one_mul, conj_trivial,
    re_conj_ofReal_mul]
  rw [show (starRingEnd ℂ) (fourier τ.toIndex G ξ) * (dispersion ξ : ℂ) *
      fourier τ.toIndex G ξ = (dispersion ξ : ℂ) *
        ((starRingEnd ℂ) (fourier τ.toIndex G ξ) * fourier τ.toIndex G ξ) by ring,
    Complex.re_ofReal_mul, ← Finset.sum_mul, dispersion, EuclideanSpace.real_norm_sq_eq]
  ring

lemma inner_interaction_contact {g : ℝ} (hg : ∀ η, m.toFun η = g) (K : Profile d) :
    inner ℝ K (interaction m K) = g * ‖K‖ ^ 2 := by
  rw [inner_interaction_eq, ← real_inner_self_eq_norm_sq, inner_eq_integral,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  beta_reduce
  rw [hg, show (starRingEnd ℂ) (K η) * (g : ℂ) * K η = (g : ℂ) * ((starRingEnd ℂ) (K η) * K η)
    by ring, Complex.re_ofReal_mul]

/-- **The virial inequality for the regularized momenta.** Summed over the coordinate
directions, the time derivative of the regularized momenta is at most `32π² E` plus errors
that vanish with the regularization. -/
lemma sum_momentumDeriv_le (hd : 2 ≤ d) (gap : τ.s + 2 ≤ σ.s) {g : ℝ}
    (hg : ∀ η, m.toFun η = g) (hg0 : g ≤ 0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (F : Profile d)
    {R η : ℝ} (hR : ‖embed gap F‖ ≤ R) (hRK : ‖densityMap τ (embed gap F)‖ ≤ R)
    (hη : ∀ i : Fin d, ‖shift (-(ε • EuclideanSpace.single i (1 : ℝ)))
      (densityMap τ (embed gap F)) - densityMap τ (embed gap F)‖ ≤ η) :
    ∑ i : Fin d, momentumDeriv τ (norm_smul_basis_le hε.le hε1 i) (embed gap F)
        (flow gap F + embed gap ((equation σ m).nonlinearity F)) ≤
      32 * Real.pi ^ 2 * energy τ m (embed gap F) +
        d * (160 * Real.pi ^ 4 * R ^ 2 * ε + 8 * Real.pi ^ 2 * (-g) * R * η) := by
  refine (Finset.sum_le_sum fun i _ => momentumDeriv_le_of_bound m gap hg hg0 (norm_basis i) hε
    hε1 (norm_smul_basis_le hε.le hε1 i) F hR hRK (hη i)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, energy,
    inner_interaction_contact m hg, ← sum_norm_coordinate_sq]
  have hd' : (0 : ℝ) ≤ d - 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hgk : g * ‖densityMap τ (embed gap F)‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hg0 (sq_nonneg _)
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hd' hgk]

/-! ## F. The regularized virial inequality -/

/-! ### F.1. Uniform continuity of translations on compact sets -/

/-- Translations converge to the identity uniformly on a compact set of profiles. -/
lemma exists_uniform_shift {S : Set (Profile d)} (hS : IsCompact S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > 0, ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < ρ → ∀ f ∈ S, ‖shift (-h) f - f‖ < δ := by
  have hev : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin d)), ∀ f ∈ S, ‖shift (-h) f - f‖ < δ := by
    refine hS.eventually_forall_of_forall_eventually fun f₀ _ => ?_
    have h₁ : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin d)), ‖shift (-h) f₀ - f₀‖ < δ / 2 := by
      have := tendsto_iff_norm_sub_tendsto_zero.1
        ((tendsto_shift f₀).comp (continuous_neg.tendsto' (0 : EuclideanSpace ℝ (Fin d)) 0
          neg_zero))
      exact this.eventually (gt_mem_nhds (half_pos hδ))
    have h₂ : ∀ᶠ f in 𝓝 f₀, ‖f - f₀‖ < δ / 4 := by
      filter_upwards [Metric.ball_mem_nhds f₀ (by positivity : (0 : ℝ) < δ / 4)] with f hf
      rwa [Metric.mem_ball, dist_eq_norm] at hf
    filter_upwards [h₁.prodMk_nhds h₂] with ⟨h, f⟩ ⟨hh, hf⟩
    have hsplit : shift (-h) f - f = (shift (-h) f₀ - f₀) + (shift (-h) (f - f₀) - (f - f₀)) := by
      rw [map_sub]
      abel
    have hn : ‖shift (-h) (f - f₀) - (f - f₀)‖ ≤ ‖f - f₀‖ + ‖f - f₀‖ :=
      (norm_sub_le _ _).trans (by rw [(shift _).norm_map])
    rw [hsplit]
    linarith [norm_add_le (shift (-h) f₀ - f₀) (shift (-h) (f - f₀) - (f - f₀))]
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨ρ, hρ, fun h hh => hball (by rwa [dist_zero_right])⟩

/-! ### F.2. The virial inequality along a solution -/

lemma quotient_nonneg (h : EuclideanSpace ℝ (Fin d)) (f : Profile d) : 0 ≤ quotient h f := by
  rw [quotient_eq]
  positivity

lemma continuous_momentum (τ : EnergyIndex d) {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1) :
    Continuous (momentum τ hh) :=
  continuous_iff_continuousAt.2 fun G => (hasFDerivAt_momentum τ hh G).continuousAt

lemma continuous_densityMap (τ : EnergyIndex d) : Continuous (densityMap τ) :=
  continuous_iff_continuousAt.2 fun G => (hasFDerivAt_densityMap τ G).continuousAt

/-- The regularized momentum is bounded by the difference quotient and the norm. -/
lemma abs_momentum_le {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1) (hh0 : h ≠ 0)
    (G : Profile d) :
    |momentum τ hh G| ≤ 2 * (2 * Real.pi) ^ 2 * (quotient h (fourier τ.toIndex G) + ‖G‖ ^ 2) := by
  have hn : 0 < ‖h‖ := norm_pos_iff.2 hh0
  have hx0 := norm_nonneg (diff h (fourier τ.toIndex G))
  have hy0 := norm_nonneg G
  have h₃ : |inner ℝ (diff h (fourier τ.toIndex G)) (commutator (σ := τ.toIndex) τ.one_le hh G)| ≤
      ‖diff h (fourier τ.toIndex G)‖ * (2 * (2 * Real.pi) ^ 2 * ‖h‖ * ‖G‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_commutator_le (σ := τ.toIndex) τ.one_le hh G) hx0)
  rw [momentum, abs_mul, abs_of_pos (by positivity), quotient_eq, ← diff_apply]
  generalize |inner ℝ (diff h (fourier τ.toIndex G)) (commutator (σ := τ.toIndex) τ.one_le hh G)|
    = I at h₃ ⊢
  generalize ‖diff h (fourier τ.toIndex G)‖ = x at h₃ hx0 ⊢
  generalize ‖G‖ = y at h₃ hy0 ⊢
  obtain ⟨u, hu0, rfl⟩ : ∃ u, 0 ≤ u ∧ x = u * ‖h‖ :=
    ⟨x / ‖h‖, div_nonneg hx0 hn.le, by field_simp⟩
  have h₄ : (‖h‖ ^ 2)⁻¹ * (u * ‖h‖) ^ 2 = u ^ 2 := by field_simp
  have h₅ : 2 * (‖h‖ ^ 2)⁻¹ * I ≤ 2 * (2 * Real.pi) ^ 2 * (2 * u * y) :=
    calc 2 * (‖h‖ ^ 2)⁻¹ * I ≤ 2 * (‖h‖ ^ 2)⁻¹ * (u * ‖h‖ * (2 * (2 * Real.pi) ^ 2 * ‖h‖ * y)) := by
          gcongr
      _ = 2 * (2 * Real.pi) ^ 2 * (2 * u * y) := by field_simp
  rw [h₄]
  have hπ : (0 : ℝ) ≤ 2 * (2 * Real.pi) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (two_mul_le_add_sq u y) hπ]

/-- **The regularized virial inequality.** Along a solution on `[0, T]`, the sum of the
difference quotients in the coordinate directions grows at most like
`Q(0) + T P(0) + (32π² E + error) T² / 2`. -/
lemma sum_quotient_le (hd : 2 ≤ d) (gap : τ.s + 2 ≤ σ.s) {g : ℝ} (hg : ∀ η, m.toFun η = g)
    (hg0 : g ≤ 0) {F₀ : Profile d} {T : ℝ} (hT : 0 < T) {F : ℝ → Profile d}
    (hF : (equation σ m).IsMildOn F₀ (Icc 0 T) F) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {R η : ℝ}
    (hR : ∀ s ∈ Icc 0 T, ‖embed gap (F s)‖ ≤ R)
    (hRK : ∀ s ∈ Icc 0 T, ‖densityMap τ (embed gap (F s))‖ ≤ R)
    (hη : ∀ s ∈ Icc 0 T, ∀ i : Fin d, ‖shift (-(ε • EuclideanSpace.single i (1 : ℝ)))
      (densityMap τ (embed gap (F s))) - densityMap τ (embed gap (F s))‖ ≤ η) :
    ∑ i : Fin d, quotient (ε • EuclideanSpace.single i (1 : ℝ)) (fourier σ (F T)) ≤
      ∑ i : Fin d, quotient (ε • EuclideanSpace.single i (1 : ℝ)) (fourier σ (F 0)) +
      T * ∑ i : Fin d, momentum τ (norm_smul_basis_le hε.le hε1 i) (embed gap (F 0)) +
      (32 * Real.pi ^ 2 * energy τ m (embed gap F₀) +
        d * (160 * Real.pi ^ 4 * R ^ 2 * ε + 8 * Real.pi ^ 2 * (-g) * R * η)) * T ^ 2 / 2 := by
  have hm : ∀ η, m.toFun (-η) = m.toFun η := fun η => by rw [hg, hg]
  set A := 32 * Real.pi ^ 2 * energy τ m (embed gap F₀) +
    d * (160 * Real.pi ^ 4 * R ^ 2 * ε + 8 * Real.pi ^ 2 * (-g) * R * η)
  let Q : ℝ → ℝ := fun s =>
    ∑ i : Fin d, quotient (ε • EuclideanSpace.single i (1 : ℝ)) (fourier σ (F s))
  let P : ℝ → ℝ := fun s =>
    ∑ i : Fin d, momentum τ (norm_smul_basis_le hε.le hε1 i) (embed gap (F s))
  let P' : ℝ → ℝ := fun s => ∑ i : Fin d, momentumDeriv τ (norm_smul_basis_le hε.le hε1 i)
    (embed gap (F s)) (flow gap (F s) + embed gap ((equation σ m).nonlinearity (F s)))
  let ψ : ℝ → ℝ := fun s => Q s + (T - s) * P s - A * (T * s - s ^ 2 / 2)
  have hcont : ContinuousOn ψ (Icc 0 T) := by
    have hQ : ContinuousOn Q (Icc 0 T) := continuousOn_finsetSum _ fun i _ =>
      (continuous_quotient _).comp_continuousOn ((fourier σ).continuous.comp_continuousOn hF.1)
    have hP : ContinuousOn P (Icc 0 T) := continuousOn_finsetSum _ fun i _ =>
      (continuous_momentum τ _).comp_continuousOn ((embed gap).continuous.comp_continuousOn hF.1)
    exact (hQ.add ((continuousOn_const.sub continuousOn_id).mul hP)).sub
      (continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).sub
        ((continuousOn_id.pow 2).div_const 2)))
  have hderiv : ∀ r ∈ Ioo 0 T, HasDerivAt ψ ((T - r) * (P' r - A)) r := by
    intro r hr
    have hQ : HasDerivAt Q (P r) r :=
      HasDerivAt.fun_sum fun i _ => hasDerivAt_quotient m gap hm hF _ hr
    have hP : HasDerivAt P (P' r) r :=
      HasDerivAt.fun_sum fun i _ => hasDerivAt_momentum_comp m gap hF _ hr
    have := (hQ.add (((hasDerivAt_id r).const_sub T).mul hP)).sub
      ((((hasDerivAt_id r).const_mul T).sub ((hasDerivAt_pow 2 r).div_const 2)).const_mul A)
    refine this.congr_deriv ?_
    simp only [id]
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ _ hT hcont hderiv
  have hcI : c ∈ Icc 0 T := Ioo_subset_Icc_self hc
  have hPc : P' c ≤ A := by
    have := sum_momentumDeriv_le m hd gap hg hg0 hε hε1 (F c) (hR c hcI) (hRK c hcI) (hη c hcI)
    rwa [energy_eq m hm gap hF hcI] at this
  have hneg : (ψ T - ψ 0) / (T - 0) ≤ 0 := by
    rw [← hslope]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hc.2]) (by linarith)
  rw [div_le_iff₀ (by linarith), zero_mul] at hneg
  simp only [ψ] at hneg
  linarith

/-! ## G. Glassey's blow-up theorem -/

/-- **Glassey's blow-up theorem.** For an attractive contact interaction `g ≤ 0` in dimension
`d ≥ 2`, a solution of the Gross–Pitaevskii equation with finite second moment and negative
energy is not global: there is no mild solution on `[0, ∞)`. -/
theorem not_global_of_energy_neg (hd : 2 ≤ d) (gap : τ.s + 2 ≤ σ.s) {g : ℝ}
    (hg : ∀ η, m.toFun η = g) (hg0 : g ≤ 0) {F₀ : Profile d} {M : ℝ}
    (hM : ∀ h : EuclideanSpace ℝ (Fin d), h ≠ 0 → ‖h‖ ≤ 1 → quotient h (fourier σ F₀) ≤ M)
    (hE : energy τ m (embed gap F₀) < 0) :
    ¬ ∃ F : ℝ → Profile d, (equation σ m).IsMildOn F₀ (Ici 0) F := by
  rintro ⟨F, hF⟩
  have hF0 : F 0 = F₀ := by simpa [(equation σ m).free_zero] using hF.2 0 (le_refl 0)
  set E₀ := energy τ m (embed gap F₀)
  set a : ℝ := d * M
  set b : ℝ := d * (2 * (2 * Real.pi) ^ 2 * (M + ‖embed gap F₀‖ ^ 2))
  set c : ℝ := -(8 * Real.pi ^ 2 * E₀)
  have hc : 0 < c := by
    have : 0 < Real.pi ^ 2 := by positivity
    nlinarith
  set t : ℝ := (|a| + |b| + 1) / c + 1
  have ht1 : 1 ≤ t := by
    have : 0 ≤ (|a| + |b| + 1) / c := by positivity
    linarith
  have ht : 0 < t := by linarith
  have hct : c * t = |a| + |b| + 1 + c := by
    simp only [t]
    field_simp
  have hFt : (equation σ m).IsMildOn F₀ (Icc 0 t) F :=
    ⟨hF.1.mono Icc_subset_Ici_self, fun s hs => hF.2 s hs.1⟩
  have hcontG : ContinuousOn (fun s => embed gap (F s)) (Icc 0 t) :=
    (embed gap).continuous.comp_continuousOn hFt.1
  have hcontK : ContinuousOn (fun s => densityMap τ (embed gap (F s))) (Icc 0 t) :=
    (continuous_densityMap τ).comp_continuousOn hcontG
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontG
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontK
  set R := max (max R₁ R₂) 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hR : ∀ s ∈ Icc 0 t, ‖embed gap (F s)‖ ≤ R := fun s hs =>
    (hR₁ s hs).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hRK : ∀ s ∈ Icc 0 t, ‖densityMap τ (embed gap (F s))‖ ≤ R := fun s hs =>
    (hR₂ s hs).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hg' : 0 ≤ -g := by linarith
  set B₁ : ℝ := d * (8 * Real.pi ^ 2 * (-g) * R)
  set B₂ : ℝ := d * (160 * Real.pi ^ 4 * R ^ 2)
  have hB₁ : 0 ≤ B₁ :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (by positivity) hg') hR0)
  have hB₂ : 0 ≤ B₂ := by positivity
  set η : ℝ := c / (B₁ + 1)
  have hη0 : 0 < η := div_pos hc (by linarith)
  have hB₁η : B₁ * η ≤ c := by
    simp only [η]
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨ρ, hρ, hshift⟩ := exists_uniform_shift (isCompact_Icc.image_of_continuousOn hcontK) hη0
  set ε : ℝ := min (ρ / 2) (min 1 (c / (B₂ + 1)))
  have hε : 0 < ε := lt_min (half_pos hρ) (lt_min one_pos (div_pos hc (by linarith)))
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hερ : ε < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hB₂ε : B₂ * ε ≤ c := by
    have : ε ≤ c / (B₂ + 1) := (min_le_right _ _).trans (min_le_right _ _)
    calc B₂ * ε ≤ B₂ * (c / (B₂ + 1)) := mul_le_mul_of_nonneg_left this hB₂
      _ ≤ c := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith
  have hne : ∀ i : Fin d, ε • EuclideanSpace.single i (1 : ℝ) ≠ 0 := fun i h0 => by
    have := norm_smul_basis_le hε.le hε1 i
    rw [norm_smul, norm_basis, mul_one, Real.norm_of_nonneg hε.le] at this
    have h₁ : ‖ε • EuclideanSpace.single i (1 : ℝ)‖ = ε := by
      rw [norm_smul, norm_basis, mul_one, Real.norm_of_nonneg hε.le]
    rw [h0, norm_zero] at h₁
    linarith
  have hη : ∀ s ∈ Icc 0 t, ∀ i : Fin d, ‖shift (-(ε • EuclideanSpace.single i (1 : ℝ)))
      (densityMap τ (embed gap (F s))) - densityMap τ (embed gap (F s))‖ ≤ η := fun s hs i =>
    (hshift _ (by rw [norm_smul, norm_basis, mul_one, Real.norm_of_nonneg hε.le]; exact hερ) _
      (mem_image_of_mem _ hs)).le
  have hmain := sum_quotient_le m hd gap hg hg0 ht hFt hε hε1 hR hRK hη
  rw [hF0] at hmain
  have hQt : 0 ≤ ∑ i : Fin d, quotient (ε • EuclideanSpace.single i (1 : ℝ)) (fourier σ (F t)) :=
    Finset.sum_nonneg fun i _ => quotient_nonneg _ _
  have hQ0 : ∑ i : Fin d, quotient (ε • EuclideanSpace.single i (1 : ℝ)) (fourier σ F₀) ≤ a := by
    calc _ ≤ ∑ _i : Fin d, M :=
          Finset.sum_le_sum fun i _ => hM _ (hne i) (norm_smul_basis_le hε.le hε1 i)
      _ = a := by simp [a]
  have hP0 : ∑ i : Fin d, momentum τ (norm_smul_basis_le hε.le hε1 i) (embed gap F₀) ≤ b := by
    calc _ ≤ ∑ _i : Fin d, 2 * (2 * Real.pi) ^ 2 * (M + ‖embed gap F₀‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => (le_abs_self _).trans ((abs_momentum_le _ (hne i) _).trans
            (by
              rw [unweight_embed]
              gcongr
              exact hM _ (hne i) (norm_smul_basis_le hε.le hε1 i)))
      _ = b := by simp [b]
  have hA : 32 * Real.pi ^ 2 * E₀ +
      d * (160 * Real.pi ^ 4 * R ^ 2 * ε + 8 * Real.pi ^ 2 * (-g) * R * η) ≤ -(2 * c) := by
    have : d * (160 * Real.pi ^ 4 * R ^ 2 * ε + 8 * Real.pi ^ 2 * (-g) * R * η) =
        B₂ * ε + B₁ * η := by simp only [B₁, B₂]; ring
    rw [this]
    simp only [c] at hB₁η hB₂ε ⊢
    linarith
  have hlast := mul_le_mul_of_nonneg_right hA (sq_nonneg t)
  have hab : a + t * b < c * t ^ 2 := by
    have h₁ : |a| ≤ |a| * t := le_mul_of_one_le_right (abs_nonneg a) ht1
    have h₂ : c * t ^ 2 = (|a| + |b| + 1 + c) * t := by rw [← hct]; ring
    nlinarith [le_abs_self a, le_abs_self b, abs_nonneg b]
  nlinarith

end ColdAtoms.GrossPitaevskiiVirial
