/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Physlib.QuantumMechanics.Operators.SpectralTheory.SelfAdjoint
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stone's theorem: existence of the unitary group

A self-adjoint operator generates a strongly continuous one-parameter unitary group.

## i. Overview

Let `T` be a (possibly unbounded) self-adjoint operator on a complex Hilbert space `H`. This
file constructs `U(t) = e^{-itT}` and proves that it is a strongly continuous one-parameter group
of unitaries whose generator acts as `-iT` on the domain of `T`. This is the existence half of
Stone's theorem. It is the basic input for quantum dynamics with unbounded Hamiltonians.

The construction avoids the projection-valued spectral theorem. The resolvent
`R = (T + i)⁻¹` is a bounded normal operator; its spectrum away from `0` consists of points
`w = (λ + i)⁻¹` with `λ` real. The function `h_t(w) = w e^{-itλ(w)}`, with `λ(w) = Re w⁻¹`, is
continuous on all of `ℂ`, so the continuous functional calculus gives `V(t) = h_t(R)`. Since
`|h_t(w)| = |w|`, the map `R y ↦ V(t) y` is isometric on the dense range of `R` and extends to
an isometry `U(t)`. The group law, unitarity and strong continuity follow from identities of
the functional calculus. The generator is identified first on `R² H`, where `t ↦ V(t) R` is
differentiable in operator norm, and then on the whole domain through the integral equation
`U(t) x - x = ∫₀ᵗ -i U(s) T x ds`.

## ii. Key results

- `resolventCLM` : the resolvent `(T - z)⁻¹` at a non-real `z` as a bounded operator.
- `im_inv_eq_one_of_mem_spectrum` : the spectrum of `(T + i)⁻¹` away from `0`.
- `unitaryGroup` : the one-parameter group `U(t) = e^{-itT}`.
- `unitaryGroup_add`, `unitaryGroup_mem_unitary`, `continuous_unitaryGroup_apply` : group law,
  unitarity and strong continuity.
- `hasDerivAt_unitaryGroup` : `d/dt U(t) x = -i U(t) T x` for `x` in the domain of `T`.
- `exists_unitaryGroup` : Stone's theorem, existence direction.

## iii. Table of contents

- A. Scalar phase functions
- B. The resolvent as a bounded operator
- C. The resolvent at `-i`
- D. Functional calculus of the resolvent
- E. The unitary group
- F. Group law, unitarity and strong continuity
- G. The generator

## iv. References

- M. H. Stone, *On one-parameter unitary groups in Hilbert space*, Ann. of Math. 33, 643–648
  (1932). https://doi.org/10.2307/1968538
- M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Theorem VIII.7.
-/

@[expose] public noncomputable section

/-!
## A. Scalar phase functions
-/

namespace StoneFunctions

open Complex Filter Topology

/-- `λ(w) = Re (w⁻¹)`. On the spectrum of `(T + i)⁻¹` this recovers the spectral value of `T`. -/
def lam (w : ℂ) : ℝ := (w⁻¹).re

/-- The phase factor `e^{-i t λ(w)}`. -/
def expPhase (t : ℝ) (w : ℂ) : ℂ := exp ((-(t * lam w) : ℝ) * I)

/-- The function `h_t(w) = w e^{-i t λ(w)}`, continuous on all of `ℂ`. -/
def phase (t : ℝ) (w : ℂ) : ℂ := w * expPhase t w

lemma norm_expPhase (t : ℝ) (w : ℂ) : ‖expPhase t w‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma norm_phase (t : ℝ) (w : ℂ) : ‖phase t w‖ = ‖w‖ := by
  rw [phase, norm_mul, norm_expPhase, mul_one]

lemma phase_zero_right (t : ℝ) : phase t 0 = 0 := by simp [phase]

lemma phase_zero_left (w : ℂ) : phase 0 w = w := by simp [phase, expPhase]

lemma continuous_phase (t : ℝ) : Continuous (phase t) := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · rw [ContinuousAt, phase_zero_right, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_phase]
    simpa using (continuous_norm.tendsto (0 : ℂ))
  · have hl : ContinuousAt lam w :=
      Complex.continuous_re.continuousAt.comp (continuousAt_inv₀ hw)
    unfold phase expPhase
    exact continuousAt_id.mul (((continuous_ofReal.continuousAt.comp
      ((continuousAt_const.mul hl).neg)).mul continuousAt_const).cexp)

lemma star_expPhase_mul (t : ℝ) (w : ℂ) : star (expPhase t w) * expPhase t w = 1 := by
  rw [RCLike.star_def, Complex.conj_mul', norm_expPhase]
  simp

lemma star_phase_mul (t : ℝ) (w : ℂ) : star (phase t w) * phase t w = star w * w := by
  rw [phase, star_mul', show star w * star (expPhase t w) * (w * expPhase t w) =
    star w * w * (star (expPhase t w) * expPhase t w) by ring, star_expPhase_mul, mul_one]

lemma expPhase_add (s t : ℝ) (w : ℂ) : expPhase s w * expPhase t w = expPhase (s + t) w := by
  rw [expPhase, expPhase, expPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma phase_mul_phase (s t : ℝ) (w : ℂ) : phase s w * phase t w = phase (s + t) w * w := by
  rw [phase, phase, phase, ← expPhase_add]
  ring

/-- On the spectrum, `λ(w) w = 1 - i w`. -/
lemma lam_mul {w : ℂ} (hw : w ≠ 0) (h : (w⁻¹).im = 1) : (lam w : ℂ) * w = 1 - I * w := by
  have hinv : w⁻¹ = (lam w : ℂ) + I := Complex.ext (by simp [lam]) (by simp [h])
  have : (lam w : ℂ) = w⁻¹ - I := by rw [hinv]; ring
  rw [this, sub_mul, inv_mul_cancel₀ hw]

/-- `‖e^{iθ} - 1 - iθ‖ ≤ θ²`. -/
lemma norm_exp_I_mul_sub_one_sub_le (x : ℝ) :
    ‖exp (I * x) - 1 - I * x‖ ≤ x ^ 2 := by
  let f : ℝ → ℂ := fun y => exp (I * y) - 1 - I * y
  have hf (y : ℝ) : HasDerivAt f (I * (exp (I * y) - 1)) y := by
    have h1 : HasDerivAt (fun y : ℝ => I * (y : ℂ)) I y := by
      simpa using (hasDerivAt_id y).ofReal_comp.const_mul I
    convert (h1.cexp.sub_const 1).sub h1 using 1
    ring
  have hb (y : ℝ) (hy : y ∈ Set.uIcc 0 x) : ‖I * (exp (I * y) - 1)‖ ≤ |x| := by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs]
    rcases Set.mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
    · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
  have := (convex_uIcc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (fun y _ => (hf y).hasDerivWithinAt) hb Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [f, sq, abs_mul_abs_self] using this

lemma norm_expPhase_sub_one_le (r : ℝ) (w : ℂ) : ‖expPhase r w - 1‖ ≤ |r| * |lam w| := by
  rw [expPhase, mul_comm, ← abs_mul, ← Real.norm_eq_abs, ← norm_neg (r * lam w)]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma norm_phase_sub_le (t s : ℝ) (w : ℂ) :
    ‖phase t w - phase s w‖ ≤ |t - s| * ‖(lam w : ℂ) * w‖ := by
  have h : phase t w - phase s w = phase s w * (expPhase (t - s) w - 1) := by
    rw [phase, phase, mul_sub, mul_one, mul_assoc, expPhase_add, add_sub_cancel]
  rw [h, norm_mul, norm_phase, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ‖w‖ * (|t - s| * |lam w|) := by gcongr; exact norm_expPhase_sub_one_le _ _
    _ = _ := by ring

end StoneFunctions

namespace LinearPMap
namespace IsSelfAdjoint

open Complex ComplexConjugate Set Filter Topology
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
include hT

/-!
## B. The resolvent as a bounded operator
-/

lemma inner_apply_comm (x y : T.domain) : ⟪T x, (y : H)⟫_ℂ = ⟪(x : H), T y⟫_ℂ :=
  (isSymmetric hT) x y

/-- The symmetric lower bound `|Im z| ‖x‖ ≤ ‖T x - z x‖`. -/
lemma abs_im_mul_norm_le (z : ℂ) (x : T.domain) :
    |z.im| * ‖(x : H)‖ ≤ ‖T x - z • (x : H)‖ := by
  have hr : (⟪(x : H), T x⟫_ℂ).im = 0 := by
    have h := inner_apply_comm hT x x
    rw [← inner_conj_symm] at h
    exact Complex.conj_eq_iff_im.mp h
  have him : (⟪(x : H), T x - z • (x : H)⟫_ℂ).im = -(z.im * ‖(x : H)‖ ^ 2) := by
    have h1 : (⟪(x : H), (x : H)⟫_ℂ).im = 0 := by simpa using inner_self_im (𝕜 := ℂ) (x : H)
    have h2 : (⟪(x : H), (x : H)⟫_ℂ).re = ‖(x : H)‖ ^ 2 := by
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (x : H)
    rw [inner_sub_right, inner_smul_right, Complex.sub_im, hr, Complex.mul_im, h1, h2]
    ring
  have h1 : |z.im| * ‖(x : H)‖ ^ 2 ≤ ‖(x : H)‖ * ‖T x - z • (x : H)‖ := by
    calc
      _ = |(⟪(x : H), T x - z • (x : H)⟫_ℂ).im| := by
        rw [him, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖(x : H)‖)]
      _ ≤ ‖⟪(x : H), T x - z • (x : H)⟫_ℂ‖ := Complex.abs_im_le_norm _
      _ ≤ _ := norm_inner_le_norm _ _
  rcases (norm_nonneg (x : H)).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact norm_nonneg _
  · refine le_of_mul_le_mul_left ?_ h
    linarith [h1, show ‖(x : H)‖ * (|z.im| * ‖(x : H)‖) = |z.im| * ‖(x : H)‖ ^ 2 by ring]

lemma exists_sub_eq {z : ℂ} (hz : z.im ≠ 0) (y : H) : ∃ x : T.domain, T x - z • (x : H) = y := by
  obtain ⟨x, hx⟩ := sub_smul_surjective hT hz y
  exact ⟨⟨x, x.2.1⟩, by simpa [sub_apply] using hx⟩

lemma eq_of_sub_eq {z : ℂ} (hz : z.im ≠ 0) {x x' : T.domain}
    (h : T x - z • (x : H) = T x' - z • (x' : H)) : x = x' := by
  have hb := abs_im_mul_norm_le hT z (x - x')
  have h0 : T (x - x') - z • ((x - x' : T.domain) : H) = 0 := by
    rw [LinearPMap.map_sub, Submodule.coe_sub, smul_sub, sub_sub_sub_comm, h, sub_self]
  rw [h0, norm_zero] at hb
  have hn : ‖((x - x' : T.domain) : H)‖ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hb (abs_pos.mpr hz)) (norm_nonneg _)
  rw [norm_eq_zero, Submodule.coe_eq_zero] at hn
  exact sub_eq_zero.mp hn

/-- The preimage `(T - z)⁻¹ y` in the domain of `T`. -/
def resolventPt {z : ℂ} (hz : z.im ≠ 0) (y : H) : T.domain :=
  Classical.choose (exists_sub_eq hT hz y)

lemma resolventPt_spec {z : ℂ} (hz : z.im ≠ 0) (y : H) :
    T (resolventPt hT hz y) - z • (resolventPt hT hz y : H) = y :=
  Classical.choose_spec (exists_sub_eq hT hz y)

lemma resolventPt_eq {z : ℂ} (hz : z.im ≠ 0) {x : T.domain} {y : H}
    (hx : T x - z • (x : H) = y) : resolventPt hT hz y = x :=
  eq_of_sub_eq hT hz ((resolventPt_spec hT hz y).trans hx.symm)

/-- The resolvent `(T - z)⁻¹` as a linear map. -/
def resolventLM {z : ℂ} (hz : z.im ≠ 0) : H →ₗ[ℂ] H where
  toFun y := (resolventPt hT hz y : H)
  map_add' a b := by
    have ha := resolventPt_spec hT hz a
    have hb := resolventPt_spec hT hz b
    rw [resolventPt_eq hT hz (x := resolventPt hT hz a + resolventPt hT hz b)]
    · rfl
    rw [LinearPMap.map_add, Submodule.coe_add, smul_add]
    rw [show ∀ p q r s : H, p + q - (r + s) = (p - r) + (q - s) from fun _ _ _ _ => by abel,
      ha, hb]
  map_smul' c a := by
    have ha := resolventPt_spec hT hz a
    rw [resolventPt_eq hT hz (x := c • resolventPt hT hz a)]
    · rfl
    rw [LinearPMap.map_smul, Submodule.coe_smul, smul_comm z c, ← smul_sub, ha]

lemma norm_resolventLM_le {z : ℂ} (hz : z.im ≠ 0) (y : H) :
    ‖resolventLM hT hz y‖ ≤ |z.im|⁻¹ * ‖y‖ := by
  have h := abs_im_mul_norm_le hT z (resolventPt hT hz y)
  rw [resolventPt_spec] at h
  exact (le_inv_mul_iff₀ (abs_pos.mpr hz)).mpr h

/-- The resolvent `(T - z)⁻¹` of a self-adjoint operator at a non-real point, as a bounded
operator on `H`. -/
def resolventCLM {z : ℂ} (hz : z.im ≠ 0) : H →L[ℂ] H :=
  (resolventLM hT hz).mkContinuous (|z.im|⁻¹) (norm_resolventLM_le hT hz)

variable {z : ℂ} (hz : z.im ≠ 0)

lemma resolventCLM_apply (y : H) : resolventCLM hT hz y = resolventPt hT hz y := rfl

lemma resolventCLM_mem (y : H) : resolventCLM hT hz y ∈ T.domain := (resolventPt hT hz y).2

lemma resolventCLM_spec (y : H) :
    T ⟨resolventCLM hT hz y, resolventCLM_mem hT hz y⟩ - z • resolventCLM hT hz y = y :=
  resolventPt_spec hT hz y

lemma resolventCLM_sub (x : T.domain) : resolventCLM hT hz (T x - z • (x : H)) = x := by
  rw [resolventCLM_apply, resolventPt_eq hT hz rfl]

/-- The adjoint of the resolvent at `z` is the resolvent at `conj z`. -/
lemma inner_resolventCLM {w : ℂ} (hw : w.im ≠ 0) (hzw : w = conj z) (y y' : H) :
    ⟪resolventCLM hT hz y, y'⟫_ℂ = ⟪y, resolventCLM hT hw y'⟫_ℂ := by
  set a : T.domain := resolventPt hT hz y
  set b : T.domain := resolventPt hT hw y'
  have ha : T a - z • (a : H) = y := resolventPt_spec hT hz y
  have hb : T b - w • (b : H) = y' := resolventPt_spec hT hw y'
  change ⟪(a : H), y'⟫_ℂ = ⟪y, (b : H)⟫_ℂ
  rw [← ha, ← hb, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
    inner_apply_comm hT, hzw]

lemma star_resolventCLM {w : ℂ} (hw : w.im ≠ 0) (hzw : w = conj z) :
    star (resolventCLM hT hz) = resolventCLM hT hw := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro y y'
  rw [inner_resolventCLM hT hw (z := w) hz (by rw [hzw, Complex.conj_conj]) y y']

/-- The first resolvent identity `R_z - R_w = (z - w) R_z R_w`. -/
lemma resolventCLM_sub_resolventCLM {w : ℂ} (hw : w.im ≠ 0) :
    resolventCLM hT hz - resolventCLM hT hw =
      (z - w) • (resolventCLM hT hz * resolventCLM hT hw) := by
  ext y
  have ha := resolventCLM_spec hT hw y
  have hz' : resolventCLM hT hz (y - (z - w) • resolventCLM hT hw y) = resolventCLM hT hw y := by
    calc
      _ = resolventCLM hT hz (T ⟨resolventCLM hT hw y, resolventCLM_mem hT hw y⟩ -
          z • resolventCLM hT hw y) := by
        congr 1
        nth_rewrite 1 [← ha]
        module
      _ = _ := resolventCLM_sub hT hz ⟨resolventCLM hT hw y, resolventCLM_mem hT hw y⟩
  simp only [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul] at hz'
  change resolventCLM hT hz y - resolventCLM hT hw y =
    (z - w) • resolventCLM hT hz (resolventCLM hT hw y)
  calc
    _ = resolventCLM hT hz y - (resolventCLM hT hz y -
        (z - w) • resolventCLM hT hz (resolventCLM hT hw y)) := by rw [hz']
    _ = _ := by abel

lemma resolventCLM_commute {w : ℂ} (hw : w.im ≠ 0) :
    resolventCLM hT hz * resolventCLM hT hw = resolventCLM hT hw * resolventCLM hT hz := by
  by_cases h : z = w
  · subst h
    rfl
  · have h1 := resolventCLM_sub_resolventCLM hT hz hw
    have h2 := resolventCLM_sub_resolventCLM hT hw hz
    have h3 : (z - w) • (resolventCLM hT hz * resolventCLM hT hw) =
        (z - w) • (resolventCLM hT hw * resolventCLM hT hz) := by
      rw [← h1, show z - w = -(w - z) by ring, neg_smul, ← h2, neg_sub]
    exact smul_right_injective _ (sub_ne_zero.mpr h) h3

/-!
## C. The resolvent at `-i`
-/

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] hT in
lemma im_neg_I_ne_zero : (-I : ℂ).im ≠ 0 := by simp

/-- The resolvent `R = (T + i)⁻¹`, a bounded normal operator encoding `T`. -/
def res : H →L[ℂ] H := resolventCLM hT im_neg_I_ne_zero

lemma res_mem (y : H) : res hT y ∈ T.domain := resolventCLM_mem hT _ y

/-- `T R y = y - i R y`. -/
lemma apply_res (y : H) : T ⟨res hT y, res_mem hT y⟩ = y - I • res hT y := by
  have h := resolventCLM_spec hT im_neg_I_ne_zero y
  rw [neg_smul, sub_neg_eq_add] at h
  exact eq_sub_of_add_eq h

lemma res_apply_add (x : T.domain) : res hT (T x + I • (x : H)) = x := by
  have h := resolventCLM_sub hT im_neg_I_ne_zero x
  rwa [neg_smul, sub_neg_eq_add] at h

lemma res_injective : Function.Injective (res hT) := by
  intro a b hab
  rw [← resolventCLM_spec hT im_neg_I_ne_zero a, ← resolventCLM_spec hT im_neg_I_ne_zero b]
  simp only [res] at hab
  simp only [hab]

lemma domain_subset_range_res : (T.domain : Set H) ⊆ Set.range (res hT) :=
  fun x hx => ⟨_, res_apply_add hT ⟨x, hx⟩⟩

lemma denseRange_res : DenseRange (res hT) :=
  Dense.mono (domain_subset_range_res hT) hT.dense_domain

lemma star_res : star (res hT) = resolventCLM hT (z := I) (by simp) :=
  star_resolventCLM hT _ _ (by simp)

instance isStarNormal_res : IsStarNormal (res hT) :=
  ⟨by rw [commute_iff_eq, star_res]; exact resolventCLM_commute hT _ _⟩

/-- Away from `0`, the spectrum of `R = (T + i)⁻¹` consists of points `w` with
`w⁻¹ = λ + i` for some real `λ`. -/
lemma im_inv_eq_one_of_mem_spectrum {w : ℂ} (hwσ : w ∈ _root_.spectrum ℂ (res hT)) (hw : w ≠ 0) :
    (w⁻¹).im = 1 := by
  by_contra h
  have hμ : (-I + w⁻¹).im ≠ 0 := by
    simp only [Complex.add_im, Complex.neg_im, Complex.I_im]
    intro h'
    exact h (by linarith)
  have hid := resolventCLM_sub_resolventCLM hT hμ im_neg_I_ne_zero
  rw [show -I + w⁻¹ - -I = w⁻¹ by ring] at hid
  set S := resolventCLM hT hμ
  set R := res hT
  change S - R = w⁻¹ • (S * R) at hid
  have hSR : S * R = w • (S - R) := by
    rw [hid, smul_smul, mul_inv_cancel₀ hw, one_smul]
  have hRS : R * S = w • (S - R) := by
    rw [← hSR]
    exact resolventCLM_commute hT im_neg_I_ne_zero hμ
  set X : H →L[ℂ] H := w⁻¹ • 1 + (w⁻¹) ^ 2 • S
  have k : w⁻¹ ^ 2 * w = w⁻¹ := by field_simp
  have k' : w * w⁻¹ ^ 2 = w⁻¹ := by field_simp
  have h1 : (algebraMap ℂ (H →L[ℂ] H) w - R) * X = 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [X, sub_mul, mul_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, hRS]
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hw, k, one_smul]
    abel
  have h2 : X * (algebraMap ℂ (H →L[ℂ] H) w - R) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [X, mul_sub, add_mul, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, hSR,
      smul_smul]
    simp only [smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hw, k, k', one_smul]
    abel
  exact (spectrum.mem_iff.mp hwσ) ⟨⟨_, X, h1, h2⟩, rfl⟩

/-!
## D. Functional calculus of the resolvent
-/

open StoneFunctions

omit hT in
/-- Two operators with the same `A† A` have the same norm on every vector. -/
lemma norm_apply_eq_of_star_mul_eq {A B : H →L[ℂ] H} (h : star A * A = star B * B) (y : H) :
    ‖A y‖ = ‖B y‖ := by
  have key (C : H →L[ℂ] H) : ‖C y‖ ^ 2 = (⟪(star C * C) y, y⟫_ℂ).re := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact C.apply_norm_sq_eq_inner_adjoint_left y
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [key, key, h])

lemma norm_res_le : ‖res hT‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  change ‖resolventLM hT im_neg_I_ne_zero y‖ ≤ 1 * ‖y‖
  simpa using norm_resolventLM_le hT im_neg_I_ne_zero y

/-- On the spectrum of `R`, `‖λ(w) w‖ ≤ 2`. -/
lemma norm_lam_mul_le {w : ℂ} (hw : w ∈ _root_.spectrum ℂ (res hT)) :
    ‖(lam w : ℂ) * w‖ ≤ 2 := by
  rcases eq_or_ne w 0 with rfl | h0
  · simp
  rw [lam_mul h0 (im_inv_eq_one_of_mem_spectrum hT hw h0)]
  have hw1 : ‖w‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial H with hH | hH
    · rw [spectrum.of_subsingleton] at hw
      exact hw.elim
    · exact (spectrum.norm_le_norm_of_mem hw).trans (norm_res_le hT)
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖I * w‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_one, norm_mul, Complex.norm_I, one_mul]; linarith

/-- The operator `V(t) = h_t(R)` with `h_t(w) = w e^{-i t λ(w)}`. -/
def phaseOp (t : ℝ) : H →L[ℂ] H := cfc (phase t) (res hT)

lemma star_phaseOp_mul (t : ℝ) : star (phaseOp hT t) * phaseOp hT t = star (res hT) * res hT := by
  have hc := (continuous_phase t).continuousOn (s := _root_.spectrum ℂ (res hT))
  have hcs := (continuous_star.comp (continuous_phase t)).continuousOn
    (s := _root_.spectrum ℂ (res hT))
  calc
    _ = cfc (fun w => star (phase t w)) (res hT) * cfc (phase t) (res hT) := by
      rw [phaseOp, cfc_star]
    _ = cfc (fun w => star (phase t w) * phase t w) (res hT) := (cfc_mul _ _ _ hcs hc).symm
    _ = cfc (fun w : ℂ => star w * w) (res hT) := by
      congr 1
      funext w
      exact star_phase_mul t w
    _ = _ := by
      rw [cfc_mul (fun w : ℂ => star w) (fun w : ℂ => w) (res hT), cfc_star, cfc_id' ℂ (res hT)]

lemma norm_phaseOp_apply (t : ℝ) (y : H) : ‖phaseOp hT t y‖ = ‖res hT y‖ :=
  norm_apply_eq_of_star_mul_eq (star_phaseOp_mul hT t) y

lemma phaseOp_mul (s t : ℝ) : phaseOp hT s * phaseOp hT t = phaseOp hT (s + t) * res hT := by
  have hc (r : ℝ) := (continuous_phase r).continuousOn (s := _root_.spectrum ℂ (res hT))
  rw [phaseOp, phaseOp, phaseOp, ← cfc_mul _ _ _ (hc s) (hc t)]
  simp_rw [phase_mul_phase]
  rw [cfc_mul (phase (s + t)) (fun w : ℂ => w) _ (hc (s + t)), cfc_id' ℂ (res hT)]

lemma phaseOp_zero : phaseOp hT 0 = res hT := by
  rw [phaseOp, show phase 0 = fun w => w from funext phase_zero_left, cfc_id' ℂ (res hT)]

lemma phaseOp_mul_res (t : ℝ) : phaseOp hT t * res hT = res hT * phaseOp hT t := by
  have hc := (continuous_phase t).continuousOn (s := _root_.spectrum ℂ (res hT))
  have hid : cfc (fun w : ℂ => w) (res hT) = res hT := cfc_id' ℂ (res hT)
  calc
    _ = cfc (phase t) (res hT) * cfc (fun w : ℂ => w) (res hT) := by rw [phaseOp, hid]
    _ = cfc (fun w => phase t w * w) (res hT) := (cfc_mul _ _ _ hc).symm
    _ = cfc (fun w => w * phase t w) (res hT) := by simp_rw [mul_comm]
    _ = cfc (fun w : ℂ => w) (res hT) * cfc (phase t) (res hT) :=
      cfc_mul _ _ _ continuousOn_id hc
    _ = _ := by rw [hid]; rfl

/-- `V(t)` is Lipschitz in operator norm. -/
lemma norm_phaseOp_sub_le (t s : ℝ) : ‖phaseOp hT t - phaseOp hT s‖ ≤ 2 * |t - s| := by
  have hc (r : ℝ) := (continuous_phase r).continuousOn (s := _root_.spectrum ℂ (res hT))
  rw [phaseOp, phaseOp, ← cfc_sub _ _ _ (hc t) (hc s)]
  refine norm_cfc_le (by positivity) fun w hw => ?_
  calc
    _ ≤ |t - s| * ‖(lam w : ℂ) * w‖ := norm_phase_sub_le t s w
    _ ≤ |t - s| * 2 := by gcongr; exact norm_lam_mul_le hT hw
    _ = _ := by ring

/-!
## E. The unitary group
-/

/-- `U(t) = e^{-itT}`: the isometric extension of `R y ↦ h_t(R) y` from the dense range of
`R = (T + i)⁻¹`. -/
def unitaryGroup (t : ℝ) : H →L[ℂ] H :=
  (LinearMap.extendOfIsometry (phaseOp hT t).toLinearMap (e := (res hT).toLinearMap)
    (denseRange_res hT) (norm_phaseOp_apply hT t)).toContinuousLinearMap

lemma unitaryGroup_res (t : ℝ) (y : H) : unitaryGroup hT t (res hT y) = phaseOp hT t y :=
  LinearMap.extendOfIsometry_eq _ (denseRange_res hT) (norm_phaseOp_apply hT t) y

lemma norm_unitaryGroup_apply (t : ℝ) (x : H) : ‖unitaryGroup hT t x‖ = ‖x‖ :=
  LinearIsometry.norm_map _ x

lemma unitaryGroup_mul_res (t : ℝ) : unitaryGroup hT t * res hT = phaseOp hT t := by
  ext y
  exact unitaryGroup_res hT t y

/-- Operators agreeing after composition with `R` agree. -/
lemma eq_of_mul_res {A B : H →L[ℂ] H} (h : A * res hT = B * res hT) : A = B := by
  ext x
  refine (denseRange_res hT).induction_on x (isClosed_eq A.continuous B.continuous) fun y => ?_
  exact congrArg (fun C : H →L[ℂ] H => C y) h

/-!
## F. Group law, unitarity and strong continuity
-/

lemma unitaryGroup_zero : unitaryGroup hT 0 = 1 :=
  eq_of_mul_res hT (by rw [unitaryGroup_mul_res, phaseOp_zero, one_mul])

lemma unitaryGroup_add (s t : ℝ) :
    unitaryGroup hT (s + t) = unitaryGroup hT s * unitaryGroup hT t := by
  refine eq_of_mul_res hT (eq_of_mul_res hT ?_)
  symm
  calc
    _ = unitaryGroup hT s * (unitaryGroup hT t * res hT) * res hT := by simp only [mul_assoc]
    _ = unitaryGroup hT s * (phaseOp hT t * res hT) := by
      rw [unitaryGroup_mul_res, mul_assoc]
    _ = unitaryGroup hT s * res hT * phaseOp hT t := by rw [phaseOp_mul_res, mul_assoc]
    _ = phaseOp hT (s + t) * res hT := by rw [unitaryGroup_mul_res, phaseOp_mul]
    _ = _ := by rw [unitaryGroup_mul_res]

lemma star_unitaryGroup_mul (t : ℝ) : star (unitaryGroup hT t) * unitaryGroup hT t = 1 := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp (norm_unitaryGroup_apply hT t)

lemma star_unitaryGroup (t : ℝ) : star (unitaryGroup hT t) = unitaryGroup hT (-t) := by
  calc
    _ = star (unitaryGroup hT t) * (unitaryGroup hT t * unitaryGroup hT (-t)) := by
      rw [← unitaryGroup_add, add_neg_cancel, unitaryGroup_zero, mul_one]
    _ = _ := by rw [← mul_assoc, star_unitaryGroup_mul, one_mul]

lemma unitaryGroup_mem_unitary (t : ℝ) : unitaryGroup hT t ∈ unitary (H →L[ℂ] H) :=
  Unitary.mem_iff.mpr ⟨star_unitaryGroup_mul hT t, by
    rw [star_unitaryGroup, ← unitaryGroup_add, add_neg_cancel, unitaryGroup_zero]⟩

lemma continuous_unitaryGroup_res (y : H) : Continuous fun t => unitaryGroup hT t (res hT y) := by
  simp_rw [unitaryGroup_res]
  refine (LipschitzWith.of_dist_le' (K := 2 * ‖y‖) fun t s => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← _root_.sub_apply, Real.norm_eq_abs]
  calc
    _ ≤ ‖phaseOp hT t - phaseOp hT s‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 2 * |t - s| * ‖y‖ := by gcongr; exact norm_phaseOp_sub_le hT t s
    _ = _ := by ring

/-- The group is strongly continuous. -/
lemma continuous_unitaryGroup_apply (x : H) : Continuous fun t => unitaryGroup hT t x := by
  obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.mp (denseRange_res hT x)
  refine TendstoUniformly.continuous (F := fun n t => unitaryGroup hT t (u n)) (p := atTop) ?_
    (Frequently.of_forall fun n => ?_)
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hux ε hε] with n hn t
    rw [dist_eq_norm, ← ContinuousLinearMap.map_sub, norm_unitaryGroup_apply, ← dist_eq_norm,
      dist_comm]
    exact hn
  · obtain ⟨y, hy⟩ := hu n
    simp only [← hy]
    exact continuous_unitaryGroup_res hT y

/-!
## G. The generator
-/

lemma phaseOp_mul_res_eq (t : ℝ) :
    phaseOp hT t * res hT = cfc (fun w => phase t w * w) (res hT) := by
  rw [cfc_mul (phase t) (fun w : ℂ => w) (res hT) ((continuous_phase t).continuousOn)
    continuousOn_id, cfc_id' ℂ (res hT)]
  rfl

/-- The derivative `(w ↦ -i h_t(w) (1 - i w))(R)` of `t ↦ V(t) R`. -/
def phaseOpDeriv (t : ℝ) : H →L[ℂ] H := cfc (fun w => -I * phase t w * (1 - I * w)) (res hT)

lemma phaseOpDeriv_eq (t : ℝ) :
    phaseOpDeriv hT t = -I • (phaseOp hT t - I • (phaseOp hT t * res hT)) := by
  have hc := (continuous_phase t).continuousOn (s := _root_.spectrum ℂ (res hT))
  have hc' : ContinuousOn (fun w => phase t w * w) (_root_.spectrum ℂ (res hT)) :=
    hc.mul continuousOn_id
  rw [phaseOp_mul_res_eq, phaseOp, phaseOpDeriv,
    ← cfc_const_mul I (fun w => phase t w * w) _ hc',
    ← cfc_sub (phase t) (fun w => I * (phase t w * w)) _ hc (continuousOn_const.mul hc'),
    ← cfc_const_mul (-I) (fun w => phase t w - I * (phase t w * w)) _
      (hc.sub (continuousOn_const.mul hc'))]
  congr 1
  funext w
  ring

/-- Pointwise second-order bound on the spectrum. -/
lemma norm_phase_taylor_le {w : ℂ} (hw : w ∈ _root_.spectrum ℂ (res hT)) (t h : ℝ) :
    ‖phase (t + h) w * w - phase t w * w - (h : ℂ) * (-I * phase t w * (1 - I * w))‖ ≤
      4 * h ^ 2 := by
  rcases eq_or_ne w 0 with rfl | h0
  · simp [phase_zero_right]
    positivity
  have hl := lam_mul h0 (im_inv_eq_one_of_mem_spectrum hT hw h0)
  set x : ℝ := -(h * lam w)
  have hx : expPhase h w = exp (I * x) := by rw [expPhase, mul_comm]
  have e : phase (t + h) w * w - phase t w * w - (h : ℂ) * (-I * phase t w * (1 - I * w)) =
      phase t w * w * (exp (I * x) - 1 - I * x) := by
    rw [← hl, ← hx, show phase (t + h) w = phase t w * expPhase h w by
      rw [phase, phase, mul_assoc, expPhase_add]]
    simp only [x]
    push_cast
    ring
  rw [e, norm_mul, norm_mul, norm_phase]
  have hlw := norm_lam_mul_le hT hw
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hlw
  calc
    _ ≤ ‖w‖ * ‖w‖ * x ^ 2 := by gcongr; exact norm_exp_I_mul_sub_one_sub_le x
    _ = h ^ 2 * (|lam w| * ‖w‖) ^ 2 := by
      simp only [x]
      rw [neg_sq, mul_pow, mul_pow, sq_abs]
      ring
    _ ≤ h ^ 2 * 2 ^ 2 := by gcongr
    _ = _ := by ring

/-- `t ↦ V(t) R` is differentiable in operator norm. -/
lemma hasDerivAt_phaseOp_mul_res (t : ℝ) :
    HasDerivAt (fun s => phaseOp hT s * res hT) (phaseOpDeriv hT t) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine (Asymptotics.IsBigO.of_bound 4 (Eventually.of_forall fun h => ?_)).trans_isLittleO
    (Asymptotics.isLittleO_pow_id one_lt_two)
  have hc (r : ℝ) : ContinuousOn (fun w => phase r w * w) (_root_.spectrum ℂ (res hT)) :=
    (continuous_phase r).continuousOn.mul continuousOn_id
  have hd : ContinuousOn (fun w => -I * phase t w * (1 - I * w)) (_root_.spectrum ℂ (res hT)) :=
    (continuousOn_const.mul (continuous_phase t).continuousOn).mul
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
  rw [show h • phaseOpDeriv hT t = (h : ℂ) • phaseOpDeriv hT t from
    RCLike.real_smul_eq_coe_smul (K := ℂ) h _, phaseOp_mul_res_eq, phaseOp_mul_res_eq,
    phaseOpDeriv,
    ← cfc_const_mul (h : ℂ) (fun w => -I * phase t w * (1 - I * w)) _ hd,
    ← cfc_sub (fun w => phase (t + h) w * w) (fun w => phase t w * w) _ (hc _) (hc _),
    ← cfc_sub (fun w => phase (t + h) w * w - phase t w * w)
      (fun w => (h : ℂ) * (-I * phase t w * (1 - I * w))) _ ((hc _).sub (hc _))
      (continuousOn_const.mul hd),
    norm_pow, Real.norm_eq_abs, sq_abs]
  exact norm_cfc_le (by positivity) fun w hw => norm_phase_taylor_le hT hw t h

lemma unitaryGroup_res_res (s : ℝ) (y : H) :
    unitaryGroup hT s (res hT (res hT y)) = (phaseOp hT s * res hT) y :=
  unitaryGroup_res hT s (res hT y)

/-- On `R² H` the group is differentiable with derivative `-i U(t) T x`. -/
lemma hasDerivAt_unitaryGroup_res_res (y : H) (t : ℝ) :
    HasDerivAt (fun s => unitaryGroup hT s (res hT (res hT y)))
      (-I • unitaryGroup hT t (T ⟨res hT (res hT y), res_mem hT _⟩)) t := by
  simp_rw [unitaryGroup_res_res]
  have L := ((ContinuousLinearMap.apply ℂ H y).restrictScalars ℝ).hasFDerivAt
    (x := phaseOp hT t * res hT)
  refine (L.comp_hasDerivAt t (hasDerivAt_phaseOp_mul_res hT t)).congr_deriv ?_
  rw [apply_res, ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul, unitaryGroup_res,
    unitaryGroup_res_res, phaseOpDeriv_eq]
  simp

/-- The map `v ↦ ∫₀ᵗ -i U(s) v ds` is Lipschitz. -/
lemma continuous_integral_unitaryGroup (t : ℝ) :
    Continuous fun v : H => ∫ s in (0 : ℝ)..t, -I • unitaryGroup hT s v := by
  have hint (v : H) : IntervalIntegrable (fun s => -I • unitaryGroup hT s v) MeasureTheory.volume
      0 t := ((continuous_unitaryGroup_apply hT v).const_smul _).intervalIntegrable _ _
  refine (LipschitzWith.of_dist_le' (K := |t|) fun a b => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← intervalIntegral.integral_sub (hint a) (hint b)]
  calc
    _ ≤ ‖a - b‖ * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => by
        rw [← smul_sub, ← ContinuousLinearMap.map_sub, norm_smul, norm_neg, Complex.norm_I,
          one_mul, norm_unitaryGroup_apply]
    _ = _ := by rw [sub_zero, mul_comm]

/-- The integral form `U(t) x - x = ∫₀ᵗ -i U(s) T x ds` on `R² H`. -/
lemma unitaryGroup_sub_res_res (y : H) (t : ℝ) :
    unitaryGroup hT t (res hT (res hT y)) - res hT (res hT y) =
      ∫ s in (0 : ℝ)..t, -I • unitaryGroup hT s (T ⟨res hT (res hT y), res_mem hT _⟩) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_unitaryGroup_res_res hT y s)
    (((continuous_unitaryGroup_apply hT _).const_smul _).intervalIntegrable _ _),
    unitaryGroup_zero]
  rfl

/-- The integral form `U(t) x - x = ∫₀ᵗ -i U(s) T x ds` on the whole domain of `T`. -/
lemma unitaryGroup_sub_eq_integral (x : T.domain) (t : ℝ) :
    unitaryGroup hT t x - x = ∫ s in (0 : ℝ)..t, -I • unitaryGroup hT s (T x) := by
  set y := T x + I • (x : H)
  have hxy : res hT y = x := res_apply_add hT x
  have hTx : T x = y - I • res hT y := by
    rw [← apply_res hT y]
    congr 1
    exact Subtype.ext hxy.symm
  obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.mp (denseRange_res hT y)
  choose z hz using hu
  have hRy : Tendsto (fun n => res hT (u n)) atTop (𝓝 (res hT y)) :=
    ((res hT).continuous.tendsto y).comp hux
  have hR : Tendsto (fun n => res hT (res hT (z n))) atTop (𝓝 (x : H)) := by
    rw [← hxy]
    simp_rw [hz]
    exact hRy
  have hT' : Tendsto (fun n => T ⟨res hT (res hT (z n)), res_mem hT _⟩) atTop (𝓝 (T x)) := by
    simp_rw [apply_res, hz, hTx]
    exact hux.sub (hRy.const_smul I)
  have hL : Tendsto (fun n => unitaryGroup hT t (res hT (res hT (z n))) - res hT (res hT (z n)))
      atTop (𝓝 (unitaryGroup hT t x - x)) :=
    (((unitaryGroup hT t).continuous.tendsto _).comp hR).sub hR
  have hRt := ((continuous_integral_unitaryGroup hT t).tendsto _).comp hT'
  have heq : (fun n => unitaryGroup hT t (res hT (res hT (z n))) - res hT (res hT (z n))) =
      (fun v : H => ∫ s in (0 : ℝ)..t, -I • unitaryGroup hT s v) ∘
        fun n => T ⟨res hT (res hT (z n)), res_mem hT _⟩ := by
    funext n
    exact unitaryGroup_sub_res_res hT (z n) t
  rw [heq] at hL
  exact tendsto_nhds_unique hL hRt

/-- On the domain of `T` the group is differentiable with derivative `-i U(t) T x`. -/
lemma hasDerivAt_unitaryGroup (x : T.domain) (t : ℝ) :
    HasDerivAt (fun s => unitaryGroup hT s x) (-I • unitaryGroup hT t (T x)) t := by
  have hc : Continuous fun s => -I • unitaryGroup hT s (T x) :=
    (continuous_unitaryGroup_apply hT _).const_smul _
  have h := ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add (x : H)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [← unitaryGroup_sub_eq_integral, add_sub_cancel]

/-- **Stone's theorem (existence).** A self-adjoint operator `T` generates a strongly continuous
one-parameter group of unitaries `U(t) = e^{-itT}`: `U(0) = 1`, `U(s + t) = U(s) U(t)`, each
`U(t)` is unitary, `t ↦ U(t) x` is continuous for every `x`, and for `x` in the domain of `T`,
`t ↦ U(t) x` is differentiable with `d/dt U(t) x = -i U(t) T x`. -/
theorem exists_unitaryGroup :
    ∃ U : ℝ → H →L[ℂ] H, (∀ t, U t ∈ unitary (H →L[ℂ] H)) ∧ U 0 = 1 ∧
      (∀ s t, U (s + t) = U s * U t) ∧ (∀ x, Continuous fun t => U t x) ∧
      ∀ (x : T.domain) (t : ℝ), HasDerivAt (fun s => U s x) (-I • U t (T x)) t :=
  ⟨unitaryGroup hT, unitaryGroup_mem_unitary hT, unitaryGroup_zero hT, unitaryGroup_add hT,
    continuous_unitaryGroup_apply hT, hasDerivAt_unitaryGroup hT⟩

end IsSelfAdjoint
end LinearPMap
