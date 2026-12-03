/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.Mathematics.Analysis.C0Semigroup
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Laplace transforms of differential inequalities along semigroup orbits

The operator conditions on a Lindblad generator become the resolvent inequalities of the
minimal-resolvent construction after a Laplace transform along the free evolution.

## i. Overview

A function `f ≥ 0` on `[0, ∞)` whose right derivative satisfies `f' + g ≤ b f` with `g ≥ 0`
obeys, for every `μ > b`,
`∫₀^∞ e^{-μ t} (g t + (μ - b) f t) dt ≤ f 0`,
with equality when `f' + g = b f` and `f` is bounded. The proof shows that
`e^{-μ t} f t + ∫₀ᵗ e^{-μ s} (g s + (μ - b) f s) ds` does not increase.

For the free part of a Lindblad generator, `P t = e^{t G}` is a bounded strongly continuous
semigroup on a real Hilbert space (a complex one viewed as real) and `Lₗ` are operators defined
on the domain of `G`. The dissipativity condition
`2 ⟪u, G u⟫ + ∑ₗ ‖Lₗ u‖² ≤ 0` on the domain of `G` bounds each `Lₗ` by the graph norm, so
`t ↦ Lₗ (P t u)` is continuous, and `d/dt ‖P t u‖² = 2 ⟪P t u, G P t u⟫`. The Laplace transform
gives, for every `u` in the domain,
`μ ∫₀^∞ e^{-μ t} ‖P t u‖² dt + ∑ₗ ∫₀^∞ e^{-μ t} ‖Lₗ P t u‖² dt ≤ ‖u‖²`,
with equality when the dissipativity condition is an equality. For the vector state
`ρ = |u⟩⟨u|` the two integrals are `tr (R⁰ μ ρ)` and `tr (K μ ρ)`, so this is the inequality
`μ tr (R⁰ μ ρ) + tr (K μ ρ) ≤ tr ρ` of `ResolventPerturbation`, and its equality case is
formal conservativity.

The Chebotarev–Fagnola drift condition `𝓛†(C) ≤ b C` reads along an orbit as
`d/dt c(P t u) + ∑ₗ c(Lₗ P t u) ≤ b c(P t u)` for the weight `c v = ‖C^{1/2} v‖²`, and the same
Laplace transform turns it into `∑ₗ c(K μ ρ) + (μ - b) c(R⁰ μ ρ) ≤ c ρ` on vector states
(`laplace_le_of_hasDerivWithinAt`). The jump-rate condition `∑ₗ Lₗ† Lₗ ≤ C` is pointwise and
integrates directly (`laplace_jump_le`).

Identifying `R⁰ μ` and `K μ` on all of trace class with these Laplace transforms, and passing
from vector states to mixed states, needs trace-class valued integrals and is not formalized
here.

## ii. Key results

- `laplace_le_of_hasDerivWithinAt` : the Laplace transform of `f' + g ≤ b f`.
- `laplace_eq_of_hasDerivWithinAt` : the equality case.
- `C0Semigroup.laplace_dissipation` : `μ tr (R⁰ ρ) + tr (K ρ) ≤ tr ρ` on vector states.
- `C0Semigroup.laplace_dissipation_eq` : formal conservativity on vector states.
- `C0Semigroup.laplace_jump_le` : the jump-rate condition in resolvent form.

## iii. Table of contents

- A. Laplace transforms of differential inequalities
- B. Orbits in the domain of the generator
- C. Dissipative jump operators

## iv. References

E. B. Davies, *Quantum dynamical semigroups and the neutron diffusion equation*,
Rep. Math. Phys. 11 (1977) 169–188.

A. M. Chebotarev and F. Fagnola, *Sufficient conditions for conservativity of minimal quantum
dynamical semigroups*, J. Funct. Anal. 153 (1998) 382–404.
-/

public noncomputable section

open Filter Set MeasureTheory
open scoped Topology RealInnerProductSpace

/-! ## A. Laplace transforms of differential inequalities -/

section Scalar

variable {f f' g : ℝ → ℝ} {μ b : ℝ}

/-- The integrand `e^{-μ t} (g t + (μ - b) f t)`. -/
private def integrand (f g : ℝ → ℝ) (μ b t : ℝ) : ℝ := Real.exp (-μ * t) * (g t + (μ - b) * f t)

private lemma continuousOn_integrand (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0)) :
    ContinuousOn (integrand f g μ b) (Ici 0) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
    (hg.add (continuousOn_const.mul hf))

private lemma integrand_nonneg (hμb : b < μ) (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hg0 : ∀ t, 0 ≤ t → 0 ≤ g t) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ integrand f g μ b t :=
  mul_nonneg (Real.exp_pos _).le
    (add_nonneg (hg0 t ht) (mul_nonneg (sub_pos.2 hμb).le (hf0 t ht)))

/-- The Lyapunov functional `e^{-μ T} f T + ∫₀ᵀ e^{-μ t} (g t + (μ - b) f t) dt` has right
derivative `e^{-μ T} (f' T + g T - b f T)`. -/
private lemma hasDerivWithinAt_lyapunov (hf : ContinuousOn f (Ici 0))
    (hf' : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici t) t) (hg : ContinuousOn g (Ici 0))
    {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (fun T => Real.exp (-μ * T) * f T + ∫ t in (0 : ℝ)..T, integrand f g μ b t)
      (Real.exp (-μ * x) * (f' x + g x - b * f x)) (Ici x) x := by
  have hc := continuousOn_integrand (μ := μ) (b := b) hf hg
  have he : HasDerivWithinAt (fun t => Real.exp (-μ * t)) (Real.exp (-μ * x) * -μ) (Ici x) x := by
    simpa using (((hasDerivAt_id x).const_mul (-μ)).exp).hasDerivWithinAt
  have hsub : Ioi x ⊆ Ici 0 := fun t ht => mem_Ici.2 (hx.trans (le_of_lt ht))
  have hI : HasDerivWithinAt (fun T => ∫ t in (0 : ℝ)..T, integrand f g μ b t)
      (integrand f g μ b x) (Ici x) x :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((hc.mono (Icc_subset_Ici_self)).intervalIntegrable_of_Icc hx)
      ((hc.mono hsub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi x)
      ((hc x hx).mono hsub)
  convert (he.mul (hf' x hx)).add hI using 1
  simp only [integrand]
  ring

/-- `e^{-μ T} f T + ∫₀ᵀ e^{-μ t} (g t + (μ - b) f t) dt ≤ f 0`. -/
private lemma lyapunov_le (hf : ContinuousOn f (Ici 0))
    (hf' : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici t) t) (hg : ContinuousOn g (Ici 0))
    (hineq : ∀ t, 0 ≤ t → f' t + g t ≤ b * f t) {T : ℝ} (hT : 0 ≤ T) :
    Real.exp (-μ * T) * f T + ∫ t in (0 : ℝ)..T, integrand f g μ b t ≤ f 0 := by
  have hc := continuousOn_integrand (μ := μ) (b := b) hf hg
  have hcont : ContinuousOn
      (fun T => Real.exp (-μ * T) * f T + ∫ t in (0 : ℝ)..T, integrand f g μ b t) (Icc 0 T) := by
    refine ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hf.mono Icc_subset_Ici_self)).add ?_
    have := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
      ((hc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT) (left_mem_uIcc (a := (0 : ℝ)))
    rwa [uIcc_of_le hT] at this
  have := image_le_of_deriv_right_le_deriv_boundary hcont
    (fun x hx => hasDerivWithinAt_lyapunov hf hf' hg hx.1) (B := fun _ => f 0) (B' := fun _ => 0)
    (by simp) continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _)
    (fun x hx => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (by linarith [hineq x hx.1])) ⟨hT, le_rfl⟩
  simpa using this

private lemma integral_integrand_le (hf : ContinuousOn f (Ici 0))
    (hf' : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici t) t) (hg : ContinuousOn g (Ici 0))
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) (hineq : ∀ t, 0 ≤ t → f' t + g t ≤ b * f t) {T : ℝ}
    (hT : 0 ≤ T) : ∫ t in (0 : ℝ)..T, integrand f g μ b t ≤ f 0 := by
  have := lyapunov_le (μ := μ) hf hf' hg hineq hT
  have := mul_nonneg (Real.exp_pos (-μ * T)).le (hf0 T hT)
  linarith

private lemma integrableOn_integrand (hμb : b < μ) (hf : ContinuousOn f (Ici 0))
    (hf' : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici t) t) (hg : ContinuousOn g (Ici 0))
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) (hg0 : ∀ t, 0 ≤ t → 0 ≤ g t)
    (hineq : ∀ t, 0 ≤ t → f' t + g t ≤ b * f t) :
    IntegrableOn (integrand f g μ b) (Ioi 0) := by
  have hc := continuousOn_integrand (μ := μ) (b := b) hf hg
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (f 0) 0
    (fun T => (hc.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    tendsto_id ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  refine le_of_eq_of_le ?_ (integral_integrand_le (μ := μ) hf hf' hg hf0 hineq hT)
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [id_eq, uIcc_of_le hT] at ht
  exact Real.norm_of_nonneg (integrand_nonneg hμb hf0 hg0 ht.1)

/-- **Laplace transform of a differential inequality.** If `f, g ≥ 0` are continuous on
`[0, ∞)` and the right derivative of `f` satisfies `f' + g ≤ b f`, then for `μ > b` the function
`e^{-μ t} (g t + (μ - b) f t)` is integrable on `(0, ∞)` with integral at most `f 0`. -/
theorem laplace_le_of_hasDerivWithinAt (hμb : b < μ) (hf : ContinuousOn f (Ici 0))
    (hf' : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici t) t) (hg : ContinuousOn g (Ici 0))
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) (hg0 : ∀ t, 0 ≤ t → 0 ≤ g t)
    (hineq : ∀ t, 0 ≤ t → f' t + g t ≤ b * f t) :
    IntegrableOn (fun t => Real.exp (-μ * t) * (g t + (μ - b) * f t)) (Ioi 0) ∧
      ∫ t in Ioi 0, Real.exp (-μ * t) * (g t + (μ - b) * f t) ≤ f 0 := by
  have hint := integrableOn_integrand hμb hf hf' hg hf0 hg0 hineq
  refine ⟨hint, le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id) ?_⟩
  filter_upwards [eventually_ge_atTop 0] with T hT
  exact integral_integrand_le hf hf' hg hf0 hineq hT

/-- The equality case: if `f' + g = b f` and `f` is bounded, the Laplace transform of
`g + (μ - b) f` is exactly `f 0` for `μ > max b 0`. -/
theorem laplace_eq_of_hasDerivWithinAt (hμ0 : 0 < μ) (hμb : b < μ) (hf : ContinuousOn f (Ici 0))
    (hf' : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici t) t) (hg : ContinuousOn g (Ici 0))
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) (hg0 : ∀ t, 0 ≤ t → 0 ≤ g t) {B : ℝ}
    (hB : ∀ t, 0 ≤ t → f t ≤ B) (heq : ∀ t, 0 ≤ t → f' t + g t = b * f t) :
    ∫ t in Ioi 0, Real.exp (-μ * t) * (g t + (μ - b) * f t) = f 0 := by
  have hμ : 0 < μ - b := sub_pos.2 hμb
  have hint := integrableOn_integrand hμb hf hf' hg hf0 hg0 fun t ht => (heq t ht).le
  have hc := continuousOn_integrand (μ := μ) (b := b) hf hg
  -- The Lyapunov functional is constant.
  have hconst (T : ℝ) (hT : 0 ≤ T) :
      Real.exp (-μ * T) * f T + ∫ t in (0 : ℝ)..T, integrand f g μ b t = f 0 := by
    have hcont : ContinuousOn
        (fun T => Real.exp (-μ * T) * f T + ∫ t in (0 : ℝ)..T, integrand f g μ b t)
        (Icc 0 T) := by
      refine ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hf.mono Icc_subset_Ici_self)).add ?_
      have := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
        ((hc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT) (left_mem_uIcc (a := (0 : ℝ)))
      rwa [uIcc_of_le hT] at this
    have := constant_of_has_deriv_right_zero hcont (fun x hx =>
      (hasDerivWithinAt_lyapunov hf hf' hg hx.1).congr_deriv (by
        rw [heq x hx.1, sub_self, mul_zero])) T ⟨hT, le_rfl⟩
    simpa using this
  have hlim : Tendsto (fun T => ∫ t in (0 : ℝ)..T, integrand f g μ b t) atTop (𝓝 (f 0)) := by
    have hexp : Tendsto (fun T => Real.exp (-μ * T) * f T) atTop (𝓝 0) := by
      have h0 : Tendsto (fun T => Real.exp (-μ * T) * B) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
          (by linarith : -μ < 0))).mul_const B
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with T hT
        exact mul_nonneg (Real.exp_pos _).le (hf0 T hT)
      · filter_upwards [eventually_ge_atTop 0] with T hT
        exact mul_le_mul_of_nonneg_left (hB T hT) (Real.exp_pos _).le
    have := (tendsto_const_nhds (x := f 0)).sub hexp
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with T hT
    have := hconst T hT
    linarith
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id) hlim

end Scalar

/-! ## B. Orbits in the domain of the generator -/

namespace C0Semigroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (P : C0Semigroup H)

/-- The orbit `t ↦ P t u` of a vector of the domain, as a path in the domain. It is frozen at
`u` for `t < 0`. -/
def orbit (u : P.domain) (t : ℝ) : P.domain :=
  ⟨P (max t 0) u, P.apply_mem_domain (le_max_right t 0) u⟩

lemma orbit_coe (u : P.domain) {t : ℝ} (ht : 0 ≤ t) : (P.orbit u t : H) = P t u := by
  simp [orbit, max_eq_left ht]

lemma generator_orbit (u : P.domain) {t : ℝ} (ht : 0 ≤ t) :
    P.generator (P.orbit u t) = P t (P.generator u) := by
  have h : P.orbit u t = ⟨P t u, P.apply_mem_domain ht u⟩ := Subtype.ext (P.orbit_coe u ht)
  rw [h]
  exact P.generator_apply_apply ht u

lemma continuousOn_orbit (u : P.domain) : ContinuousOn (fun t => (P.orbit u t : H)) (Ici 0) :=
  (P.continuousOn_apply u).congr fun _ ht => P.orbit_coe u ht

lemma continuousOn_generator_orbit (u : P.domain) :
    ContinuousOn (fun t => P.generator (P.orbit u t)) (Ici 0) :=
  (P.continuousOn_apply _).congr fun _ ht => P.generator_orbit u ht

lemma hasDerivWithinAt_orbit (u : P.domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => (P.orbit u s : H)) (P.generator (P.orbit u t)) (Ici t) t := by
  rw [P.generator_orbit u ht]
  exact (P.hasDerivWithinAt_apply ht u).Ici_of_Ioi.congr_of_mem
    (fun s hs => P.orbit_coe u (ht.trans hs)) (mem_Ici.2 le_rfl)

/-- An operator on the domain bounded by the graph norm, `‖L v‖² ≤ c ‖v‖ ‖G v‖`, is continuous
along every orbit. -/
lemma continuousOn_orbit_of_sq_le (L : P.domain →ₗ[ℝ] H) {c : ℝ}
    (hL : ∀ v : P.domain, ‖L v‖ ^ 2 ≤ c * (‖(v : H)‖ * ‖P.generator v‖)) (u : P.domain) :
    ContinuousOn (fun t => L (P.orbit u t)) (Ici 0) := by
  intro s hs
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 := tendsto_iff_norm_sub_tendsto_zero.1 (P.continuousOn_orbit u s hs)
  have h2 := tendsto_iff_norm_sub_tendsto_zero.1 (P.continuousOn_generator_orbit u s hs)
  have h3 := ((h1.mul h2).const_mul |c|).sqrt
  rw [mul_zero, mul_zero, Real.sqrt_zero] at h3
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h3
  rw [← map_sub]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  calc ‖L (P.orbit u t - P.orbit u s)‖ ^ 2
      ≤ c * (‖((P.orbit u t - P.orbit u s : P.domain) : H)‖ *
          ‖P.generator (P.orbit u t - P.orbit u s)‖) := hL _
    _ ≤ |c| * (‖((P.orbit u t - P.orbit u s : P.domain) : H)‖ *
          ‖P.generator (P.orbit u t - P.orbit u s)‖) :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
    _ = _ := by erw [LinearPMap.map_sub]; rfl

/-! ## C. Dissipative jump operators -/

variable {ι : Type*} [Fintype ι] (L : ι → P.domain →ₗ[ℝ] H)

/-- Dissipativity bounds each jump operator by the graph norm of the generator. -/
lemma sq_le_of_dissipative
    (hdiss : ∀ v : P.domain, 2 * ⟪(v : H), P.generator v⟫ + ∑ l, ‖L l v‖ ^ 2 ≤ 0) (l : ι)
    (v : P.domain) : ‖L l v‖ ^ 2 ≤ 2 * (‖(v : H)‖ * ‖P.generator v‖) := by
  have h1 : ‖L l v‖ ^ 2 ≤ ∑ k, ‖L k v‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => ‖L k v‖ ^ 2) (fun k _ => by positivity) (Finset.mem_univ l)
  have h2 := abs_real_inner_le_norm (v : H) (P.generator v)
  have h3 := neg_abs_le ⟪(v : H), P.generator v⟫
  linarith [hdiss v]

/-- The data of the Laplace-transform lemma for the weight `⟪v, C v⟫` along an orbit. -/
private lemma weight_data
    (hdiss : ∀ v : P.domain, 2 * ⟪(v : H), P.generator v⟫ + ∑ l, ‖L l v‖ ^ 2 ≤ 0)
    (C : H →L[ℝ] H) (u : P.domain) :
    ContinuousOn (fun t => ⟪(P.orbit u t : H), C (P.orbit u t)⟫) (Ici 0) ∧
    (∀ t, 0 ≤ t → HasDerivWithinAt (fun t => ⟪(P.orbit u t : H), C (P.orbit u t)⟫)
      (⟪(P.orbit u t : H), C (P.generator (P.orbit u t))⟫ +
        ⟪P.generator (P.orbit u t), C (P.orbit u t)⟫) (Ici t) t) ∧
    ContinuousOn (fun t => ∑ l, ⟪L l (P.orbit u t), C (L l (P.orbit u t))⟫) (Ici 0) := by
  refine ⟨(P.continuousOn_orbit u).inner (C.continuous.comp_continuousOn (P.continuousOn_orbit u)),
    fun t ht => ?_, continuousOn_finsetSum _ fun l _ => ?_⟩
  · have hx := P.hasDerivWithinAt_orbit u ht
    exact hx.inner ℝ (C.hasFDerivAt.comp_hasDerivWithinAt t hx)
  · have hL := P.continuousOn_orbit_of_sq_le (L l) (P.sq_le_of_dissipative L hdiss l) u
    exact hL.inner (C.continuous.comp_continuousOn hL)

/-- **Drift condition in resolvent form.** Let `P` be the semigroup generated by `G`, the
operators `Lₗ` be dissipative relative to `G`, and `C` be a bounded positive operator with
`G† C + C G + ∑ₗ Lₗ† C Lₗ ≤ b C` in form sense on the domain of `G`. Then along every orbit
`∑ₗ ∫ e^{-μ t} ⟪Lₗ P t u, C Lₗ P t u⟫ + (μ - b) ∫ e^{-μ t} ⟪P t u, C P t u⟫ ≤ ⟪u, C u⟫`
for `μ > b`, the vector-state form of `∑ₗ c(K μ ρ) + (μ - b) c(R⁰ μ ρ) ≤ c ρ`. -/
theorem laplace_drift_le
    (hdiss : ∀ v : P.domain, 2 * ⟪(v : H), P.generator v⟫ + ∑ l, ‖L l v‖ ^ 2 ≤ 0)
    (C : H →L[ℝ] H) (hC : ∀ v, 0 ≤ ⟪v, C v⟫) {b μ : ℝ} (hbμ : b < μ)
    (hdrift : ∀ v : P.domain, ⟪P.generator v, C v⟫ + ⟪(v : H), C (P.generator v)⟫ +
      ∑ l, ⟪L l v, C (L l v)⟫ ≤ b * ⟪(v : H), C v⟫) (u : P.domain) :
    IntegrableOn (fun t => Real.exp (-μ * t) * (∑ l, ⟪L l (P.orbit u t), C (L l (P.orbit u t))⟫ +
      (μ - b) * ⟪(P.orbit u t : H), C (P.orbit u t)⟫)) (Ioi 0) ∧
    ∫ t in Ioi 0, Real.exp (-μ * t) * (∑ l, ⟪L l (P.orbit u t), C (L l (P.orbit u t))⟫ +
      (μ - b) * ⟪(P.orbit u t : H), C (P.orbit u t)⟫) ≤ ⟪(u : H), C u⟫ := by
  obtain ⟨hf, hf', hg⟩ := P.weight_data L hdiss C u
  have := laplace_le_of_hasDerivWithinAt hbμ hf hf' hg (fun t _ => hC _)
    (fun t _ => Finset.sum_nonneg fun l _ => hC _) (fun t _ => by linarith [hdrift (P.orbit u t)])
  simpa [orbit] using this

/-- **Dissipation in resolvent form.** If `2 ⟪v, G v⟫ + ∑ₗ ‖Lₗ v‖² ≤ 0` on the domain of `G`,
then for `μ > 0` and `u` in the domain,
`∫ e^{-μ t} (∑ₗ ‖Lₗ P t u‖² + μ ‖P t u‖²) dt ≤ ‖u‖²`. For `ρ = |u⟩⟨u|` this is
`tr (K μ ρ) + μ tr (R⁰ μ ρ) ≤ tr ρ`. -/
theorem laplace_dissipation
    (hdiss : ∀ v : P.domain, 2 * ⟪(v : H), P.generator v⟫ + ∑ l, ‖L l v‖ ^ 2 ≤ 0) {μ : ℝ}
    (hμ : 0 < μ) (u : P.domain) :
    IntegrableOn (fun t => Real.exp (-μ * t) *
      (∑ l, ‖L l (P.orbit u t)‖ ^ 2 + μ * ‖(P.orbit u t : H)‖ ^ 2)) (Ioi 0) ∧
    ∫ t in Ioi 0, Real.exp (-μ * t) *
      (∑ l, ‖L l (P.orbit u t)‖ ^ 2 + μ * ‖(P.orbit u t : H)‖ ^ 2) ≤ ‖(u : H)‖ ^ 2 := by
  have := P.laplace_drift_le L hdiss (ContinuousLinearMap.id ℝ H)
    (fun v => real_inner_self_nonneg) hμ (fun v => by
      simp only [ContinuousLinearMap.id_apply, real_inner_comm (v : H), zero_mul,
        real_inner_self_eq_norm_sq]
      linarith [hdiss v]) u
  simpa only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, sub_zero] using this

/-- **Formal conservativity in resolvent form.** If `2 ⟪v, G v⟫ + ∑ₗ ‖Lₗ v‖² = 0` on the domain
of `G`, then `∫ e^{-μ t} (∑ₗ ‖Lₗ P t u‖² + μ ‖P t u‖²) dt = ‖u‖²`. -/
theorem laplace_dissipation_eq
    (hcons : ∀ v : P.domain, 2 * ⟪(v : H), P.generator v⟫ + ∑ l, ‖L l v‖ ^ 2 = 0) {μ : ℝ}
    (hμ : 0 < μ) (u : P.domain) :
    ∫ t in Ioi 0, Real.exp (-μ * t) *
      (∑ l, ‖L l (P.orbit u t)‖ ^ 2 + μ * ‖(P.orbit u t : H)‖ ^ 2) = ‖(u : H)‖ ^ 2 := by
  have hdiss := fun v => (hcons v).le
  obtain ⟨hf, hf', hg⟩ := P.weight_data L hdiss (ContinuousLinearMap.id ℝ H) u
  have := laplace_eq_of_hasDerivWithinAt hμ hμ hf hf' hg (fun t _ => real_inner_self_nonneg)
    (fun t _ => Finset.sum_nonneg fun l _ => real_inner_self_nonneg)
    (B := (P.bound * ‖(u : H)‖) ^ 2) (fun t ht => by
      simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, P.orbit_coe u ht]
      exact pow_le_pow_left₀ (norm_nonneg _) (P.norm_apply_le ht u) 2)
    (fun t _ => by
      simp only [ContinuousLinearMap.id_apply, real_inner_comm (P.orbit u t : H), zero_mul,
        real_inner_self_eq_norm_sq]
      linarith [hcons (P.orbit u t)])
  simpa [orbit, real_inner_self_eq_norm_sq] using this

end C0Semigroup
