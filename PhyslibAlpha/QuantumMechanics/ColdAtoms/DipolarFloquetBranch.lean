/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.Mathematics.Modules.FixedLineQuotient
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarBogoliubovGenerator
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Phase and particle-number directions of a relative periodic branch

The slope of the phase per period gives the shear on the tangent to a mass-parametrized branch.

## i. Overview

Work over the reals for the differential and use the complex scalar action for phase rotations.
This allows the response and its complex conjugate to couple. The mass constraint removes
the branch tangent. Dividing out the gauge direction can leave other neutral classes.

## ii. Key results

- `phase_branch_derivative` computes the off-diagonal coefficient directly from a return.
- `IsBranchAt.iterate_tangent` computes the continuum response after any number of periods.
- `IsBranchAt.finrank_symplectic` gives the dimension loss for both values of the slope test.

## iii. Table of contents

- A. The return of a relative periodic branch
- B. Fixing particle number and dividing out phase
- C. Variation of the continuum evolution

## iv. References

None.
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarFloquetBranch

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ## A. The return of a relative periodic branch -/

/-- Rotation by an angle in radians. -/
def phase (s : ℝ) := Complex.exp ((s : ℂ) * Complex.I)

lemma phase_zero : phase 0 = 1 := by simp [phase]

lemma phase_deriv (s : ℝ) : HasDerivAt phase (phase s * Complex.I) s := by
  simpa [phase] using! (Complex.ofReal_hasDerivAt.mul_const Complex.I).cexp

private lemma relative_deriv {u : ℝ → E} {θ : ℝ → ℝ} {n c : ℝ} {w : E}
    (hu : HasDerivAt u w n) (hθ : HasDerivAt θ c n) :
    HasDerivAt (fun m => phase (θ m - θ n) • u m) (w + c • (Complex.I • u n)) n := by
  have hp := (phase_deriv (θ n - θ n)).scomp n (hθ.sub_const (θ n))
  rw [← Complex.coe_smul c, smul_smul]
  simpa [phase_zero, Complex.real_smul, Pi.smul_def, Function.comp_def] using! hp.smul hu

/-- Differentiate the return along the relative-periodic branch. The reference phase has
been removed. This does not assume a linearized equation for the mass derivative. -/
lemma phase_branch_derivative {u : ℝ → E} {θ : ℝ → ℝ} {n c : ℝ} {w : E}
    {F : E → E} {M : E →L[ℝ] E} (hF : HasFDerivAt F M (u n)) (hu : HasDerivAt u w n)
    (hθ : HasDerivAt θ c n)
    (hret : (fun m => F (u m)) =ᶠ[𝓝 n] fun m => phase (θ m - θ n) • u m) :
    M w = w + c • (Complex.I • u n) := by
  exact ((hF.comp_hasDerivAt n hu).congr_of_eventuallyEq hret.symm).unique (relative_deriv hu hθ)

/-- Gauge equivariance at the branch point gives the genuine neutral direction. -/
lemma phase_fixed {u : E} {F : E → E} {M : E →L[ℝ] E} (hF : HasFDerivAt F M u)
    (hg : (fun s => F (phase s • u)) =ᶠ[𝓝 0] fun s => phase s • u) :
    M (Complex.I • u) = Complex.I • u := by
  have hd : HasDerivAt (fun s => phase s • u) (Complex.I • u) 0 := by
    simpa [phase_zero] using (phase_deriv 0).smul_const u
  have hf : HasFDerivAt F M (phase 0 • u) := by simpa [phase_zero] using hF
  exact ((hf.comp_hasDerivAt 0 hd).congr_of_eventuallyEq hg.symm).unique hd

/-- Dividing by the number of periods gives a vector limit, including its direction.
In particular a nonzero slope on a nonzero background produces linear growth in norm. -/
lemma iterate_branch_scaled (M : E →ₗ[ℝ] E) {g w : E} {c : ℝ}
    (hg : M g = g) (hw : M w = w + c • g) :
    Tendsto (fun k : ℕ => (k : ℝ)⁻¹ • (M ^ k) w) atTop (𝓝 (c • g)) := by
  have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).smul_const w
  have hl : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ • w + c • g) atTop (𝓝 (c • g)) := by
    simpa using h.add_const (c • g)
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [LinearMap.FixedLine.iterate_of_shear M hg hw, smul_add, smul_smul, ← mul_assoc,
    inv_mul_cancel₀ hk', one_mul]

/-! ## B. Fixing particle number and dividing out phase -/

/-- The physical particle number in a finite family of complex Hilbert spaces. -/
def particleNumber {ι H : Type*} [Fintype ι] [Norm H] (u : ι → H) : ℝ := ∑ i, ‖u i‖ ^ 2

/-- Real Hilbert structure used for differentiating the complex norm. -/
local instance realInner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- The real particle-number differential. -/
def massSlope {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : ι → H) : (ι → H) →L[ℝ] ℝ :=
  ∑ i, 2 • (innerSL ℝ (u i)).comp (ContinuousLinearMap.proj i)

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma particleNumber_hasFDerivAt (u : ι → H) : HasFDerivAt particleNumber (massSlope u) u := by
  apply HasFDerivAt.fun_sum
  intro i _
  exact (ContinuousLinearMap.proj i : (ι → H) →L[ℝ] H).hasFDerivAt.norm_sq

lemma massSlope_branch {u : ℝ → ι → H} {w : ι → H} {n : ℝ} (hu : HasDerivAt u w n)
    (hn : (fun m => particleNumber (u m)) =ᶠ[𝓝 n] id) :
    massSlope (u n) w = 1 :=
  (((particleNumber_hasFDerivAt _).comp_hasDerivAt n hu).congr_of_eventuallyEq hn.symm).unique
    (hasDerivAt_id n)

lemma massSlope_phase (u : ι → H) : massSlope u (Complex.I • u) = 0 := by
  simp only [massSlope, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply]
  apply Finset.sum_eq_zero
  intro i _
  change 2 • inner ℝ (u i) (Complex.I • u i) = 0
  rw [show inner ℝ (u i) (Complex.I • u i) = 0 from real_inner_I_smul_self ℂ (u i), smul_zero]

/-- The canonical real symplectic pairing, normalized consistently with particle number. -/
def symplecticPair (u : ι → H) := massSlope (Complex.I • u)

/-- The canonical pairing as a continuous bilinear form. -/
def symplecticForm : (ι → H) →L[ℝ] (ι → H) →L[ℝ] ℝ :=
  ∑ i : ι, 2 • (innerSL ℝ).bilinearComp
    (Complex.I • (ContinuousLinearMap.proj i : (ι → H) →L[ℝ] H)) (ContinuousLinearMap.proj i)

lemma symplecticForm_apply (u v : ι → H) :
    symplecticForm (ι := ι) (H := H) u v = symplecticPair u v := by
  simp [symplecticForm, symplecticPair, massSlope, ContinuousLinearMap.bilinearComp_apply]

lemma symplecticPair_phase_left (u v : ι → H) :
    symplecticPair (Complex.I • u) v = -massSlope u v := by
  simp [symplecticPair, smul_smul, massSlope, Finset.sum_neg_distrib]

lemma symplecticPair_phase_right (u v : ι → H) :
    symplecticPair v (Complex.I • u) = massSlope u v := by
  simp only [symplecticPair, massSlope, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  change inner ℝ (Complex.I • v i) (Complex.I • u i) = inner ℝ (u i) (v i)
  rw [← real_inner_comm (u i) (v i)]
  change (inner ℂ (Complex.I • v i) (Complex.I • u i)).re = (inner ℂ (v i) (u i)).re
  simp [inner_smul_left, inner_smul_right]

/-- A symplectic return fixing the infinitesimal phase preserves the mass differential. -/
lemma massSlope_of_symplectic {M : (ι → H) →ₗ[ℝ] (ι → H)} {u : ι → H}
    (hω : ∀ x y, symplecticPair (M x) (M y) = symplecticPair x y)
    (hg : M (Complex.I • u) = Complex.I • u) (v : ι → H) : massSlope u (M v) = massSlope u v := by
  have he := hω (Complex.I • u) v
  simpa [hg, symplecticPair_phase_left] using he

/-- In a symplectic return a fixed transverse tangent excludes any generalized
eigenvector mapping to the gauge vector, even before imposing the mass constraint. -/
lemma phase_notMem_range_of_fixed {M : (ι → H) →ₗ[ℝ] (ι → H)} {u w : ι → H}
    (hω : ∀ x y, symplecticPair (M x) (M y) = symplecticPair x y)
    (hw : M w = w) (h₁ : massSlope u w = 1) :
    Complex.I • u ∉ LinearMap.range (M - LinearMap.id) := by
  rintro ⟨v, hv⟩
  have he := hω w v
  rw [hw] at he
  change M v - v = Complex.I • u at hv
  have hz := congrArg (symplecticPair w) hv
  rw [map_sub, he, sub_self, symplecticPair_phase_right, h₁] at hz
  exact zero_ne_one hz

/-- A locally mass-conserving differentiable map fixing the base state preserves the full
mass differential there, hence also its kernel. -/
lemma massSlope_return {F : (ι → H) → ι → H} {M : (ι → H) →L[ℝ] (ι → H)} {u : ι → H}
    (hF : HasFDerivAt F M u) (hu : F u = u)
    (hm : (fun x => particleNumber (F x)) =ᶠ[𝓝 u] particleNumber) :
    (massSlope u).comp M = massSlope u := by
  have h := (particleNumber_hasFDerivAt (F u)).comp u hF
  rw [hu] at h
  exact (h.congr_of_eventuallyEq hm.symm).unique (particleNumber_hasFDerivAt u)

/-! ## C. Variation of the continuum evolution -/

open DipolarBogoliubovGenerator DipolarFloquetResolvent DipolarEuclidean MeasureTheory

/-- Parameter derivative of a family in the interaction picture. -/
def parameterTangent {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Y : ℝ × ℝ → V) (n t : ℝ) := fderiv ℝ Y (n, t) (1, 0)

private lemma parameter_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Y : ℝ × ℝ → V} {n t : ℝ} (hY : DifferentiableAt ℝ Y (n, t)) :
    HasDerivAt (fun r => Y (r, t)) (parameterTangent Y n t) n :=
  hY.hasFDerivAt.comp_hasDerivAt n ((hasDerivAt_id n).prodMk (hasDerivAt_const n t))

/-- On a twice differentiable family, differentiating its time equation in the
parameter gives the time derivative of its parameter tangent. -/
lemma parameterTangent_hasDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Y : ℝ × ℝ → V} {n t : ℝ} {z : V} (hY : ContDiffAt ℝ 2 Y (n, t))
    (hz : HasDerivAt (fun r => fderiv ℝ Y (r, t) (0, 1)) z n) :
    HasDerivAt (parameterTangent Y n) z t := by
  have hf : DifferentiableAt ℝ (fderiv ℝ Y) (n, t) :=
    (hY.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let H := fderiv ℝ (fderiv ℝ Y) (n, t)
  have h₁ : HasDerivAt (fun r => fderiv ℝ Y (r, t) (0, 1)) (H (1, 0) (0, 1)) n :=
    ((ContinuousLinearMap.apply ℝ V ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt n
      (parameter_deriv hf))
  have h₂ : HasDerivAt (parameterTangent Y n) (H (0, 1) (1, 0)) t :=
    (ContinuousLinearMap.apply ℝ V ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
      (hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t n).prodMk (hasDerivAt_id t)))
  exact h₂.congr_deriv ((hY.isSymmSndFDerivAt (by simp) (0, 1) (1, 0)).trans (h₁.unique hz))

/-- Regularity and the nonlinear interaction-picture equation near one member of a
family. Bounded representatives are needed for the cubic multiplication. The time
equation is imposed locally in the parameter, at times in the observed period. -/
structure IsBranchAt (a : Background) (Y : ℝ × ℝ → X) (n P : ℝ) : Prop where
  /-- Local smoothness at the reference member. -/
  smooth : ∀ t ∈ Icc 0 P, ContDiffAt ℝ 2 Y (n, t)
  /-- Bounded representatives of the laboratory amplitudes and their first variation. -/
  dynamics : ∀ t ∈ Icc 0 P, ∃ (b : ℝ → Spin → Bdd) (e : Spin → Bdd),
    b n = a.b t ∧ (∀ j, HasDerivAt (fun r => b r j) (e j) n) ∧
    (∀ᶠ r in 𝓝 n, ∀ j, ⇑(b r j) =ᵐ[volume] ⇑(a.frame t (Y (r, t)) j)) ∧
    (∀ j, ⇑(e j) =ᵐ[volume] ⇑(a.frame t (parameterTangent Y n t) j)) ∧
    (∀ i q, ⇑(a.f t i q) =ᵐ[volume]
      ⇑(pairField (a.m i q) (a.b t q.1) (a.frame t (Y (n, t)) q.2.1))) ∧
    ∀ᶠ r in 𝓝 n, fderiv ℝ Y (r, t) (0, 1) =
      (a.frame t).symm ((-Complex.I) • cubic a.m (b r) (a.frame t (Y (r, t))))

/-- Differentiation of the nonlinear branch yields a solution of the continuum BdG
equation with the explicit three-leg interaction Hessian. -/
lemma IsBranchAt.variation {a Y n P} (h : IsBranchAt a Y n P) {t} (ht : t ∈ Icc 0 P) :
    HasDerivAt (parameterTangent Y n) (inFrame a t (parameterTangent Y n t)) t := by
  obtain ⟨b, e, hb, hd, hs, he, hf, hG⟩ := h.dynamics t ht
  have hu := parameter_deriv ((h.smooth t ht).differentiableAt (by norm_num))
  have hL := ((a.frame t).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt n hu
  have hc := cubic_path_derivative a.m (b := b) (u := fun r => a.frame t (Y (r, t)))
    hd (hasDerivAt_pi.mp hL) hs.self_of_nhds he (a.f t) (hb ▸ hf)
  rw [hb] at hc
  have hr := ((a.frame t).symm.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    n (hc.const_smul (-Complex.I))
  exact parameterTangent_hasDerivAt (h.smooth t ht) (hr.congr_of_eventuallyEq hG)

/-- The Dyson return acts on the tangent to a relative-periodic branch by the derivative
of its phase per period. The ambient solution map need not be differentiable. -/
lemma IsBranchAt.periodMap_tangent {a Y n P} (h : IsBranchAt a Y n P) (hP : 0 < P)
    {θ : ℝ → ℝ} {c : ℝ} (hθ : HasDerivAt θ c n)
    (hret : (fun r => a.restore P (phase (θ n)) (Y (r, P))) =ᶠ[𝓝 n]
      fun r => phase (θ r - θ n) • Y (r, 0)) :
    a.periodMap hP (phase (θ n)) (parameterTangent Y n 0) =
      parameterTangent Y n 0 + c • (Complex.I • Y (n, 0)) := by
  rw [a.periodMap_of_deriv hP _ (fun _ ht => h.variation ht)]
  have hd {t} (ht : t ∈ Icc 0 P) :=
    parameter_deriv ((h.smooth t ht).differentiableAt (by norm_num))
  have h₁ := (a.restore P (phase (θ n))).hasFDerivAt.comp_hasDerivAt n
    (hd (right_mem_Icc.mpr hP.le))
  exact (h₁.congr_of_eventuallyEq hret.symm).unique
    (relative_deriv (hd (left_mem_Icc.mpr hP.le)) hθ)

/-- The infinitesimal phase rotation follows the same continuum variational evolution. -/
lemma IsBranchAt.gauge_variation {a Y n P} (h : IsBranchAt a Y n P) {t} (ht : t ∈ Icc 0 P) :
    HasDerivAt (fun s => Complex.I • Y (n, s)) (inFrame a t (Complex.I • Y (n, t))) t := by
  obtain ⟨b, _, hb, _, hs, _, hf, hG⟩ := h.dynamics t ht
  have he := hG.self_of_nhds
  rw [hb] at he
  have hbase := ((h.smooth t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t n).prodMk (hasDerivAt_id t))
  have hg := hbase.const_smul Complex.I
  apply hg.congr_deriv
  change Complex.I • fderiv ℝ Y (n, t) (0, 1) = _
  rw [he]
  change _ = (a.frame t).symm ((-Complex.I) • hessian a.m (a.b t) (a.f t)
    (a.frame t (Complex.I • Y (n, t))))
  rw [(a.frame t).map_smul, hessian_phase _ _ _ _ (hb ▸ hs.self_of_nhds) hf,
    ← (a.frame t).symm.map_smul]
  exact congrArg (a.frame t).symm (smul_comm ..)

/-- A nonlinear relative return at the reference member fixes its phase vector. -/
lemma IsBranchAt.periodMap_phase {a Y n P} (h : IsBranchAt a Y n P) (hP : 0 < P) {ζ : ℂ}
    (hret : a.restore P ζ (Y (n, P)) = Y (n, 0)) :
    a.periodMap hP ζ (Complex.I • Y (n, 0)) = Complex.I • Y (n, 0) := by
  rw [a.periodMap_of_deriv hP _ (v := fun s => Complex.I • Y (n, s))
    (fun _ ht => h.gauge_variation ht), ← hret]
  simp [Background.restore, smul_comm Complex.I]

/-- Exact secular term on a mass branch after any number of periods. The coefficient
is the derivative of the relative phase, and the fixed phase vector is obtained from
the nonlinear dynamics of that same branch. -/
lemma IsBranchAt.iterate_tangent {a Y n P} (h : IsBranchAt a Y n P) (hP : 0 < P)
    {θ : ℝ → ℝ} {c : ℝ} (hθ : HasDerivAt θ c n)
    (hret : (fun r => a.restore P (phase (θ n)) (Y (r, P))) =ᶠ[𝓝 n]
      fun r => phase (θ r - θ n) • Y (r, 0)) (k : ℕ) :
    ((a.periodMap hP (phase (θ n))).toLinearMap ^ k) (parameterTangent Y n 0) =
      parameterTangent Y n 0 + ((k : ℝ) * c) • (Complex.I • Y (n, 0)) := by
  apply LinearMap.FixedLine.iterate_of_shear _ _ (h.periodMap_tangent hP hθ hret)
  apply h.periodMap_phase hP
  simpa [phase_zero] using hret.self_of_nhds

/-- A local Hamiltonian identity on the continuum BdG generator suffices for the
period map to preserve the canonical form. -/
lemma periodMap_symplectic_of_generator (a : Background) {P : ℝ} (hP : 0 < P) (ζ : ℂ)
    (hA : ∀ t ∈ Icc 0 P, ∀ x y, symplecticPair (inFrame a t x) y +
      symplecticPair x (inFrame a t y) = 0)
    (hW : ∀ x y, symplecticPair (a.restore P ζ x) (a.restore P ζ y) = symplecticPair x y)
    (x y : X) : symplecticPair (a.periodMap hP ζ x) (a.periodMap hP ζ y) = symplecticPair x y := by
  simpa only [symplecticForm_apply] using!
    DipolarFloquetExpansion.endpoint_preserves_bilinear (a.generator hP) (a.restore P ζ)
      symplecticForm (by simpa only [symplecticForm_apply] using! hA)
      (by simpa only [symplecticForm_apply] using! hW) x y

/-- For a canonical free frame, symmetry of the position-space interaction Hessian
gives the infinitesimal conservation law, with the Schrödinger factor included. -/
lemma inFrame_skew_of_hessian (a : Background) {t : ℝ}
    (hF : ∀ x y, symplecticPair (a.frame t x) (a.frame t y) = symplecticPair x y)
    (hH : ∀ x y, massSlope (hessian a.m (a.b t) (a.f t) x) y =
      massSlope (hessian a.m (a.b t) (a.f t) y) x) (x y : X) :
    symplecticPair (inFrame a t x) y + symplecticPair x (inFrame a t y) = 0 := by
  rw [← hF (inFrame a t x) y, ← hF x (inFrame a t y)]
  have he (v : X) : a.frame t (inFrame a t v) =
      (-Complex.I) • hessian a.m (a.b t) (a.f t) (a.frame t v) := by
    simp [inFrame]
  rw [he, he]
  have hn (u v : X) : symplecticPair (-u) v = -symplecticPair u v := by
    rw [← symplecticForm_apply, map_neg, neg_apply, symplecticForm_apply]
  rw [neg_smul, neg_smul, hn, map_neg, symplecticPair_phase_left,
    symplecticPair_phase_right, neg_neg, hH, add_neg_cancel]

/-- Number of neutral directions after fixing particle number and dividing out phase,
for a nonzero phase slope. The mass differential must be conserved by the full
return. Local particle-number conservation implies this via `massSlope_return`. -/
lemma IsBranchAt.finrank_reduced {a Y n P} (h : IsBranchAt a Y n P) (hP : 0 < P)
    {θ : ℝ → ℝ} {c : ℝ} (hθ : HasDerivAt θ c n) (hc : c ≠ 0)
    (hn : (fun r => particleNumber (Y (r, 0))) =ᶠ[𝓝 n] id)
    (hret : (fun r => a.restore P (phase (θ n)) (Y (r, P))) =ᶠ[𝓝 n]
      fun r => phase (θ r - θ n) • Y (r, 0))
    (hM : ∀ x, massSlope (Y (n, 0)) (a.periodMap hP (phase (θ n)) x) =
      massSlope (Y (n, 0)) x)
    [FiniteDimensional ℝ (LinearMap.ker ((a.periodMap hP (phase (θ n))).toLinearMap -
      LinearMap.id))] :
    let M := (a.periodMap hP (phase (θ n))).toLinearMap
    let hg := h.periodMap_phase hP (by simpa [phase_zero] using hret.self_of_nhds)
    let T := LinearMap.FixedLine.tangentMap M (ℓ := (massSlope (Y (n, 0))).toLinearMap) hM
    let ht := LinearMap.FixedLine.tangent_fixed M hg hM (massSlope_phase (Y (n, 0)))
    Module.finrank ℝ (LinearMap.ker (LinearMap.FixedLine.quotientMap T ht - LinearMap.id)) + 1 =
      Module.finrank ℝ (LinearMap.ker (M - LinearMap.id)) := by
  have hw := massSlope_branch (parameter_deriv
    ((h.smooth 0 (left_mem_Icc.mpr hP.le)).differentiableAt (by norm_num))) hn
  have hne : Y (n, 0) ≠ 0 := by
    intro hz
    simp [hz, massSlope] at hw
  exact LinearMap.FixedLine.finrank_reduction_of_shear (a.periodMap hP (phase (θ n))).toLinearMap
    (h.periodMap_phase hP (by simpa [phase_zero] using hret.self_of_nhds))
    (ℓ := (massSlope (Y (n, 0))).toLinearMap) hM (massSlope_phase _)
    (smul_ne_zero Complex.I_ne_zero hne) (h.periodMap_tangent hP hθ hret) hw hc

/-- For a symplectic continuum return, the phase slope decides the exact dimension loss
in both cases. Only the neutral eigenspace needs to be finite-dimensional. -/
lemma IsBranchAt.finrank_symplectic {a Y n P} (h : IsBranchAt a Y n P) (hP : 0 < P)
    {θ : ℝ → ℝ} {c : ℝ} (hθ : HasDerivAt θ c n)
    (hn : (fun r => particleNumber (Y (r, 0))) =ᶠ[𝓝 n] id)
    (hret : (fun r => a.restore P (phase (θ n)) (Y (r, P))) =ᶠ[𝓝 n]
      fun r => phase (θ r - θ n) • Y (r, 0))
    (hω : ∀ x y, symplecticPair (a.periodMap hP (phase (θ n)) x)
      (a.periodMap hP (phase (θ n)) y) = symplecticPair x y)
    [FiniteDimensional ℝ (LinearMap.ker ((a.periodMap hP (phase (θ n))).toLinearMap -
      LinearMap.id))] :
    let M := (a.periodMap hP (phase (θ n))).toLinearMap
    let hg := h.periodMap_phase hP (by simpa [phase_zero] using hret.self_of_nhds)
    let hℓ := massSlope_of_symplectic (M := M) hω hg
    let T := LinearMap.FixedLine.tangentMap M (ℓ := (massSlope (Y (n, 0))).toLinearMap) hℓ
    let ht := LinearMap.FixedLine.tangent_fixed M hg hℓ (massSlope_phase (Y (n, 0)))
    Module.finrank ℝ (LinearMap.ker (LinearMap.FixedLine.quotientMap T ht - LinearMap.id)) +
      (if c = 0 then 2 else 1) = Module.finrank ℝ (LinearMap.ker (M - LinearMap.id)) := by
  let M := (a.periodMap hP (phase (θ n))).toLinearMap
  let u := Y (n, 0)
  have hg : M (Complex.I • u) = Complex.I • u :=
    h.periodMap_phase hP (by simpa [phase_zero] using hret.self_of_nhds)
  have hℓ := massSlope_of_symplectic (M := M) hω hg
  by_cases hc : c = 0
  · subst c
    have hw : M (parameterTangent Y n 0) = parameterTangent Y n 0 := by
      simpa [M] using! h.periodMap_tangent hP hθ hret
    have h₁ := massSlope_branch (parameter_deriv
      ((h.smooth 0 (left_mem_Icc.mpr hP.le)).differentiableAt (by norm_num))) hn
    have he := phase_notMem_range_of_fixed (M := M) hω hw h₁
    have hg₀ : Complex.I • u ≠ 0 := fun hz => he (hz ▸ Submodule.zero_mem _)
    have h₀ := massSlope_phase u
    let T := LinearMap.FixedLine.tangentMap M (ℓ := (massSlope u).toLinearMap) hℓ
    have hno : (⟨Complex.I • u, h₀⟩ : LinearMap.ker (massSlope u).toLinearMap) ∉
        LinearMap.range (T - LinearMap.id) := by
      rintro ⟨v, hv⟩
      exact he ⟨v.val, congrArg Subtype.val hv⟩
    have hd := LinearMap.FixedLine.finrank_reduction_of_fixed M hg
      (ℓ := (massSlope u).toLinearMap) hℓ h₀ hg₀ hw h₁
    dsimp only at hd
    split_ifs at hd with hz
    · exact (hno hz).elim
    · simpa only [↓reduceIte, add_zero] using! hd
  · simpa [hc] using h.finrank_reduced hP hθ hc hn hret hℓ

end ColdAtoms.DipolarFloquetBranch
