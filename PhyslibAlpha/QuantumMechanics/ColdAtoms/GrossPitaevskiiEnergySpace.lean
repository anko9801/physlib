/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.GrossPitaevskiiGlobal
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# The Gross–Pitaevskii equation in the energy space on the line

On the line, the Gross–Pitaevskii equation with an even, nonnegative Fourier multiplier `m` is
globally well-posed in the energy space `H¹`, and its solutions conserve mass and energy.

## i. Overview

The energy `E(u) = ‖∇u‖² + ½ ∫ (V * |u|²) |u|²` is differentiable on `H¹`, but an `H¹` solution
is not differentiable in time with values in `H¹`, so the Hamiltonian identity cannot be applied
to it directly. The standard way around this is approximation by smooth solutions:

1. Multiplying a profile by the ratio of Sobolev weights embeds `Hˢ` into `Hᵗ`. The embedding
   intertwines the free flows and the nonlinearities, so it carries `Hˢ` mild solutions to `Hᵗ`
   mild solutions.
2. Its range is dense, because continuous functions with compact support are dense in `L²`.
3. Approximate the `H¹` initial value by `H³` values. Their solutions are global and conserve the
   energy. By mass and energy they are uniformly bounded in `H¹`, so the Lipschitz dependence on
   the initial value makes them converge to the `H¹` solution. The energy is continuous, so the
   `H¹` solution conserves the energy too.
4. The bound `‖u‖₁² ≤ 2 M + E / (2π²)` passes to all of `H¹` by density. With the conservation
   laws it is an a priori bound, so every `H¹` solution is global.

The contact interaction `g δ` with `g ≥ 0` is the defocusing cubic equation `i ∂ₜ u = -Δu +
g |u|² u`. A quasi one-dimensional dipolar interaction with a nonnegative Fourier transform is
covered as well.

## ii. Key results

- `ColdAtoms.GrossPitaevskiiEnergySpace.embed_nonlinearity` : the embedding intertwines the
  nonlinearities.
- `ColdAtoms.GrossPitaevskiiEnergySpace.denseRange_embed` : the embedding has dense range.
- `ColdAtoms.GrossPitaevskiiEnergySpace.norm_sq_le` : the `H¹` norm is bounded by mass and
  kinetic energy.
- `ColdAtoms.GrossPitaevskiiEnergySpace.energy_eq_of_isMildOn` : `H¹` solutions conserve the
  energy.
- `ColdAtoms.GrossPitaevskiiEnergySpace.exists_unique_global` : global well-posedness in `H¹`
  with conservation of mass and energy.

## iii. Table of contents

- A. Intertwining
- B. Density of smooth profiles
- C. Coercivity on the energy space
- D. Conservation of energy
- E. Global well-posedness

## iv. References

* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes 10 (2003),
  Theorem 3.3.9 and Corollary 6.1.2.
* J. Ginibre and G. Velo, *On a class of nonlinear Schrödinger equations. I. The Cauchy problem,
  general case*, J. Funct. Anal. 32 (1979), 1–32.
-/

@[expose] public noncomputable section

namespace ColdAtoms.GrossPitaevskiiEnergySpace

open MeasureTheory Set Filter Topology Sobolev GrossPitaevskiiSobolev GrossPitaevskiiEnergy
open scoped NNReal ENNReal

variable {d : ℕ} {τ : EnergyIndex d} {σ : Index d}
  (m : HartreeWellPosedness.BoundedKernel (EuclideanSpace ℝ (Fin d)))

/-! ## A. Intertwining -/

lemma continuous_weight (s : ℝ) : Continuous (weight (d := d) s) := by
  unfold weight
  exact (continuous_const.add continuous_norm).rpow_const fun ξ =>
    Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖).ne'

lemma unweight_injective (σ : Index d) : Function.Injective (unweight σ) := by
  intro A B h
  refine Lp.ext ?_
  filter_upwards [unweight_apply_ae σ A, unweight_apply_ae σ B] with ξ hA hB
  have hw : ((weight σ.s ξ : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (weight_pos σ.s ξ).ne')
  have h' : (unweight σ A) ξ = (unweight σ B) ξ := by rw [h]
  rw [hA, hB, smul_eq_mul, smul_eq_mul] at h'
  exact mul_left_cancel₀ hw h'

lemma unweight_embed (gap : τ.s + 2 ≤ σ.s) (F : Profile d) :
    unweight τ.toIndex (embed gap F) = unweight σ F := by
  refine Lp.ext ?_
  filter_upwards [unweight_apply_ae τ.toIndex (embed gap F), unweight_apply_ae σ F,
    amplitude_embed_ae gap F] with ξ h₁ h₂ h₃
  rw [h₁, h₂, smul_eq_mul, smul_eq_mul]
  exact h₃

lemma mass_embed (gap : τ.s + 2 ≤ σ.s) (F : Profile d) :
    mass τ.toIndex (embed gap F) = mass σ F := by
  rw [mass, mass, unweight_embed]

lemma embed_free (gap : τ.s + 2 ≤ σ.s) (t : ℝ) (F : Profile d) :
    embed gap ((equation σ m).free t F) = (equation τ.toIndex m).free t (embed gap F) := by
  change L2.scalarMultiplier (memLp_ratio gap) (L2.phaseMul volume measurable_dispersion t F) =
    L2.phaseMul volume measurable_dispersion t (L2.scalarMultiplier (memLp_ratio gap) F)
  refine Lp.ext ?_
  filter_upwards [L2.scalarMultiplier_apply_ae (memLp_ratio gap)
      (L2.phaseMul volume measurable_dispersion t F),
    L2.phaseMul_apply_ae measurable_dispersion t F,
    L2.phaseMul_apply_ae measurable_dispersion t (L2.scalarMultiplier (memLp_ratio gap) F),
    L2.scalarMultiplier_apply_ae (memLp_ratio gap) F] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, smul_comm]

/-- **The embedding intertwines the nonlinearities.** Both sides have the same Fourier
transform `-i ((m k) ⋆ û)`. -/
lemma embed_nonlinearity (gap : τ.s + 2 ≤ σ.s) (F : Profile d) :
    embed gap ((equation σ m).nonlinearity F) =
      (equation τ.toIndex m).nonlinearity (embed gap F) := by
  refine unweight_injective τ.toIndex ?_
  rw [unweight_embed]
  change unweight σ (nonlinearity σ m F) =
    unweight τ.toIndex (nonlinearity τ.toIndex m (embed gap F))
  have hk : densityAmplitude τ.toIndex (embed gap F) = densityAmplitude σ F := by
    funext η
    refine integral_congr_ae ?_
    filter_upwards [amplitude_embed_ae gap F,
      (measurePreserving_sub_right volume η).quasiMeasurePreserving.ae
        (amplitude_embed_ae gap F)] with ζ h₁ h₂
    rw [h₁, h₂]
  refine Lp.ext ?_
  filter_upwards [unweight_nonlinearity_ae σ m F,
    unweight_nonlinearity_ae τ.toIndex m (embed gap F)] with ξ h₁ h₂
  rw [h₁, h₂, hk]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(Measure.measurePreserving_sub_left volume ξ).quasiMeasurePreserving.ae
    (amplitude_embed_ae gap F)] with η h
  rw [h]

/-- The embedding carries `Hˢ` mild solutions to `Hᵗ` mild solutions. -/
lemma isMildOn_embed (gap : τ.s + 2 ≤ σ.s) {F₀ : Profile d} {S : Set ℝ}
    (hS : ∀ t ∈ S, uIcc 0 t ⊆ S) {F : ℝ → Profile d}
    (hF : (equation σ m).IsMildOn F₀ S F) :
    (equation τ.toIndex m).IsMildOn (embed gap F₀) S (fun t => embed gap (F t)) :=
  hF.map (embed gap) (embed_free m gap) (embed_nonlinearity m gap) hS

/-! ## B. Density of smooth profiles -/

/-- **Smooth profiles are dense.** Every `Hᵗ` profile is a limit of embedded `Hˢ` profiles. -/
lemma denseRange_embed (gap : τ.s + 2 ≤ σ.s) : DenseRange (embed gap) := by
  intro G
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨g, hgc, hgG, hg, -⟩ := (Lp.memLp G).exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  set c : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ => ((weight σ.s ξ / weight τ.s ξ : ℝ) : ℂ)
  have hc : Continuous c := Complex.continuous_ofReal.comp
    ((continuous_weight σ.s).div (continuous_weight τ.s) fun ξ => (weight_pos τ.s ξ).ne')
  have hh : MemLp (c * g) 2 volume :=
    (hc.mul hg).memLp_of_hasCompactSupport hgc.mul_left
  refine ⟨embed gap (hh.toLp _), ⟨_, rfl⟩, ?_⟩
  have h₁ : ⇑(embed gap (hh.toLp _)) =ᵐ[volume] fun ξ => ratio τ σ ξ • (hh.toLp _) ξ :=
    L2.scalarMultiplier_apply_ae (memLp_ratio gap) _
  have hae : ⇑G - ⇑(embed gap (hh.toLp _)) =ᵐ[volume] ⇑G - g := by
    filter_upwards [h₁, hh.coeFn_toLp] with ξ h₁ h₂
    rw [Pi.sub_apply, Pi.sub_apply, h₁, h₂, ratio, smul_eq_mul, Pi.mul_apply, ← mul_assoc]
    congr 2
    have hτ := (weight_pos τ.s ξ).ne'
    have hσ := (weight_pos σ.s ξ).ne'
    rw [← Complex.ofReal_mul, div_mul_div_comm, mul_comm (weight τ.s ξ),
      div_self (mul_ne_zero hσ hτ), Complex.ofReal_one, one_mul]
  rw [Lp.dist_def, eLpNorm_congr_ae hae]
  exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hgG).trans_lt (half_lt_self hε)

/-! ## C. Coercivity on the energy space -/

/-- The Sobolev index two steps above an energy index. -/
def lift (τ : EnergyIndex d) : Index d :=
  ⟨τ.s + 2, by linarith [τ.nonneg], by linarith [τ.half_dim_lt]⟩

lemma continuous_mass (σ : Index d) : Continuous (mass σ) :=
  show Continuous fun F => ‖unweight σ F‖ ^ 2 from (unweight σ).continuous.norm.pow 2

lemma continuous_energy (τ : EnergyIndex d) : Continuous (energy τ m) :=
  continuous_iff_continuousAt.2 fun G => (hasFDerivAt_energy τ m G).continuousAt

/-- **The `H¹` norm is bounded by mass and kinetic energy** on all of `H¹`. -/
lemma norm_sq_le (hτ1 : τ.s = 1) (G : Profile d) :
    ‖G‖ ^ 2 ≤ 2 * mass τ.toIndex G + 1 / (2 * Real.pi ^ 2) * inner ℝ G (kinetic τ G) := by
  have hcl : Continuous fun G : Profile d => inner ℝ G (kinetic τ G) :=
    continuous_id.inner (kinetic τ).continuous
  refine (denseRange_embed (σ := lift τ) le_rfl).induction_on G
    (isClosed_le (continuous_norm.pow 2) ((continuous_const.mul (continuous_mass _)).add
      (continuous_const.mul hcl))) fun F => ?_
  rw [mass_embed (τ := τ) (σ := lift τ) le_rfl F]
  exact GrossPitaevskiiGlobal.norm_embed_sq_le (σ := lift τ) hτ1 le_rfl F

/-! ## D. Conservation of energy -/

/-- **Conservation of energy in `H¹`.** For an even, nonnegative interaction on the line, every
`H¹` mild solution conserves the energy `E = ‖∇u‖² + ½ ∫ (V * |u|²) |u|²`. -/
theorem energy_eq_of_isMildOn (hτ1 : τ.s = 1) (hm : ∀ η, m.toFun (-η) = m.toFun η)
    (hm0 : ∀ η, 0 ≤ m.toFun η) {G₀ : Profile d} {T : ℝ} {G : ℝ → Profile d}
    (hG : (equation τ.toIndex m).IsMildOn G₀ (Icc 0 T) G) {t : ℝ} (ht : t ∈ Icc 0 T) :
    energy τ m (G t) = energy τ m G₀ := by
  have gap : τ.s + 2 ≤ (lift τ).s := le_rfl
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨V, hV, hlim⟩ := mem_closure_iff_seq_limit.1 ((denseRange_embed gap) G₀)
  choose A hA using hV
  have hsol (n : ℕ) := GrossPitaevskiiGlobal.exists_unique_global m hτ1 gap hm hm0 (A n)
  choose F hF _ using hsol
  have hS : ∀ s ∈ Icc (0 : ℝ) T, uIcc 0 s ⊆ Icc 0 T := fun s hs => by
    rw [uIcc_of_le hs.1]
    exact Icc_subset_Icc_right hs.2
  have hFT (n : ℕ) : (equation (lift τ) m).IsMildOn (A n) (Icc 0 T) (F n) :=
    ⟨(hF n).1.mono Icc_subset_Ici_self, fun s hs => (hF n).2 s hs.1⟩
  have hU (n : ℕ) :
      (equation τ.toIndex m).IsMildOn (V n) (Icc 0 T) (fun s => embed gap (F n s)) := by
    rw [← hA n]
    exact isMildOn_embed m gap hS (hFT n)
  set b : Profile d → ℝ :=
    fun H => 2 * mass τ.toIndex H + 1 / (2 * Real.pi ^ 2) * energy τ m H with hb_def
  have hb : Continuous b :=
    (continuous_const.mul (continuous_mass _)).add (continuous_const.mul (continuous_energy m τ))
  have hπ : (0 : ℝ) ≤ 1 / (2 * Real.pi ^ 2) := by positivity
  have hUb (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) : ‖embed gap (F n s)‖ ^ 2 ≤ b (V n) := by
    refine (GrossPitaevskiiGlobal.norm_embed_sq_le hτ1 gap (F n s)).trans ?_
    have hE := GrossPitaevskiiEnergy.energy_eq m hm gap (hFT n) hs
    have hM := mass_eq (lift τ) m (hFT n) hs
    have hK := GrossPitaevskiiGlobal.inner_kinetic_le_energy m hm0 (τ := τ) (embed gap (F n s))
    rw [← hA n, hb_def]
    dsimp only
    rw [mass_embed, ← hM, ← hE]
    have := mul_le_mul_of_nonneg_left hK hπ
    linarith
  have hev : ∀ᶠ n in atTop, b (V n) < b G₀ + 1 :=
    ((hb.tendsto G₀).comp hlim).eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hG.1
  set R : ℝ≥0 := Real.toNNReal (max M (Real.sqrt (b G₀ + 1)))
  have hR : max M (Real.sqrt (b G₀ + 1)) ≤ R := Real.le_coe_toNNReal _
  have hGR : ∀ s ∈ Icc 0 T, ‖G s‖ ≤ R := fun s hs =>
    (hM s hs).trans ((le_max_left _ _).trans hR)
  have hUR : ∀ᶠ n in atTop, ∀ s ∈ Icc 0 T, ‖embed gap (F n s)‖ ≤ R := by
    filter_upwards [hev] with n hn s hs
    have h := Real.abs_le_sqrt ((hUb n s hs).trans hn.le)
    rw [abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans ((le_max_right _ _).trans hR)
  have hconv : Tendsto (fun n => embed gap (F n t)) atTop (𝓝 (G t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    set c := Real.exp (((equation τ.toIndex m).lipschitzBound R : ℝ) * t)
    have h0 : Tendsto (fun n => dist (V n) G₀ * c) atTop (𝓝 0) := by
      have := (tendsto_iff_dist_tendsto_zero.1 hlim).mul_const c
      rwa [zero_mul] at this
    refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_ h0
    filter_upwards [hUR] with n hn
    exact (hU n).dist_le hT hG hn hGR t ht
  have hE (n : ℕ) : energy τ m (embed gap (F n t)) = energy τ m (V n) := by
    rw [← hA n]
    exact GrossPitaevskiiEnergy.energy_eq m hm gap (hFT n) ht
  exact tendsto_nhds_unique (Tendsto.congr hE (((continuous_energy m τ).tendsto _).comp hconv))
    (((continuous_energy m τ).tendsto _).comp hlim)

/-! ## E. Global well-posedness -/

/-- **Global well-posedness in the energy space on the line.** For `t = 1` (so `d ≤ 1`) and an
even, nonnegative interaction multiplier `m`, every `H¹` initial profile has a unique global mild
solution, and the solution conserves the mass and the energy. -/
theorem exists_unique_global (hτ1 : τ.s = 1) (hm : ∀ η, m.toFun (-η) = m.toFun η)
    (hm0 : ∀ η, 0 ≤ m.toFun η) (G₀ : Profile d) :
    ∃ G, (equation τ.toIndex m).IsMildOn G₀ (Ici 0) G ∧
      (∀ G', (equation τ.toIndex m).IsMildOn G₀ (Ici 0) G' → EqOn G G' (Ici 0)) ∧
      ∀ t, 0 ≤ t → mass τ.toIndex (G t) = mass τ.toIndex G₀ ∧
        energy τ m (G t) = energy τ m G₀ := by
  set B := 2 * mass τ.toIndex G₀ + 1 / (2 * Real.pi ^ 2) * energy τ m G₀
  have hπ : (0 : ℝ) ≤ 1 / (2 * Real.pi ^ 2) := by positivity
  have hbound : ∀ T' : ℝ, ∃ R : ℝ≥0, ∀ s ∈ Icc 0 T', ∀ u,
      (equation τ.toIndex m).IsMildOn G₀ (Icc 0 s) u → ‖u s‖ ≤ R := by
    intro T'
    refine ⟨Real.toNNReal (Real.sqrt B), fun s hs u hu => ?_⟩
    have hss : s ∈ Icc 0 s := ⟨hs.1, le_rfl⟩
    have h := norm_sq_le hτ1 (u s)
    have hK := GrossPitaevskiiGlobal.inner_kinetic_le_energy m hm0 (τ := τ) (u s)
    have hM := mass_eq τ.toIndex m hu hss
    have hE := energy_eq_of_isMildOn m hτ1 hm hm0 hu hss
    have h2 : ‖u s‖ ^ 2 ≤ B := by
      rw [hM] at h
      have := mul_le_mul_of_nonneg_left (hK.trans hE.le) hπ
      linarith
    have h3 := Real.abs_le_sqrt h2
    rw [abs_of_nonneg (norm_nonneg _)] at h3
    exact h3.trans (Real.le_coe_toNNReal _)
  obtain ⟨G, hG, huniq⟩ := (equation τ.toIndex m).exists_unique_forward_of_bound_on G₀ hbound
  refine ⟨G, hG, huniq, fun t ht => ?_⟩
  have hGt : (equation τ.toIndex m).IsMildOn G₀ (Icc 0 t) G :=
    ⟨hG.1.mono Icc_subset_Ici_self, fun s hs => hG.2 s hs.1⟩
  exact ⟨mass_eq τ.toIndex m hGt ⟨ht, le_rfl⟩,
    energy_eq_of_isMildOn m hτ1 hm hm0 hGt ⟨ht, le_rfl⟩⟩

end ColdAtoms.GrossPitaevskiiEnergySpace
