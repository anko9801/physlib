/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic

/-!
# Centre-of-mass motion in a rotating anisotropic trap

The centre of mass of a condensate in a harmonic trap stirred by a rotating anisotropy obeys a
closed linear system, whatever the interaction. Its invariants and its stability window are
exact.

## i. Overview

For a harmonic trap and a Galilean-invariant interaction, the Ehrenfest equations close on the
centre of mass (the generalized Kohn theorem): the interaction force integrates to zero. In the
frame rotating with the trap anisotropy at angular velocity `Ω`, with trap frequencies `ω_x`,
`ω_y` and unit mass, the centre of mass `(X, Y)` with velocity `(U, V)` obeys

`X' = U`, `Y' = V`, `U' = 2 Ω V - (ω_x² - Ω²) X`, `V' = -2 Ω U - (ω_y² - Ω²) Y`.

The Coriolis terms do no work, so the Jacobi energy
`H = (U² + V²) / 2 + ((ω_x² - Ω²) X² + (ω_y² - Ω²) Y²) / 2` is conserved. The lab-frame angular
momentum `ℓ = X V - Y U + Ω (X² + Y²)` changes at the rate `(ω_x² - ω_y²) X Y` of the trap
torque, so it is conserved exactly for an axisymmetric trap.

Exponential solutions `e^{λ t}` exist exactly at the roots of the characteristic polynomial
`(λ² + ω_x² - Ω²)(λ² + ω_y² - Ω²) + 4 Ω² λ²`. A positive real root exists if and only if
`Ω²` lies strictly between `ω_x²` and `ω_y²`; it gives a centre-of-mass trajectory that runs
away exponentially. Outside this window every root is purely imaginary; below the window the
Jacobi energy is positive definite and bounds every trajectory (Lyapunov stability). This is the
centre-of-mass instability observed when stirring at `Ω ≈ ω⊥`.

## ii. Key results

- `IsTrajectory.jacobi_const` : conservation of the Jacobi energy in the rotating frame.
- `IsTrajectory.hasDerivAt_labAngularMomentum` and `IsTrajectory.labAngularMomentum_const` :
  the torque balance and conservation of angular momentum in an axisymmetric trap.
- `IsTrajectory.sq_le_of_below` : boundedness below the window.
- `isTrajectory_exp` : exponential solutions from roots of the characteristic polynomial.
- `exists_pos_root_iff` and `mul_neg_iff_window` : a growing mode exists exactly inside the
  window `min(ω_x, ω_y) < |Ω| < max(ω_x, ω_y)`.
- `not_bounded_of_root` : the growing mode is unbounded.
- `re_eq_zero_of_root` : outside the window all characteristic roots are purely imaginary.

## iii. Table of contents

- A. The equations of motion and their invariants
- B. The characteristic polynomial
- C. The instability window
- D. Spectral stability outside the window

## iv. References

- P. Rosenbusch, D. S. Petrov, S. Sinha, F. Chevy, V. Bretin, Y. Castin, G. Shlyapnikov and
  J. Dalibard, *Critical rotation of a harmonically trapped Bose gas*, Phys. Rev. Lett. 88
  (2002), 250403. https://doi.org/10.1103/PhysRevLett.88.250403
- A. Recati, F. Zambelli and S. Stringari, *Overcritical rotation of a trapped Bose–Einstein
  condensate*, Phys. Rev. Lett. 86 (2001), 377. https://doi.org/10.1103/PhysRevLett.86.377
- W. Kohn, *Cyclotron resonance and de Haas–van Alphen oscillations of an interacting electron
  gas*, Phys. Rev. 123 (1961), 1242.
-/

@[expose] public noncomputable section

namespace ColdAtoms.RotatingCenterOfMass

open Real

/-! ## A. The equations of motion and their invariants -/

/-- The centre of mass `(X, Y)` with velocity `(U, V)` moves in the frame rotating at `Ω` with
the trap of frequencies `ωx`, `ωy` (unit mass). -/
structure IsTrajectory (ωx ωy Ω : ℝ) (X Y U V : ℝ → ℝ) : Prop where
  hasDerivAt_X : ∀ t, HasDerivAt X (U t) t
  hasDerivAt_Y : ∀ t, HasDerivAt Y (V t) t
  hasDerivAt_U : ∀ t, HasDerivAt U (2 * Ω * V t - (ωx ^ 2 - Ω ^ 2) * X t) t
  hasDerivAt_V : ∀ t, HasDerivAt V (-(2 * Ω * U t) - (ωy ^ 2 - Ω ^ 2) * Y t) t

/-- The Jacobi energy, the energy in the rotating frame. -/
def jacobi (ωx ωy Ω : ℝ) (X Y U V : ℝ → ℝ) (t : ℝ) : ℝ :=
  (U t ^ 2 + V t ^ 2) / 2 + ((ωx ^ 2 - Ω ^ 2) * X t ^ 2 + (ωy ^ 2 - Ω ^ 2) * Y t ^ 2) / 2

/-- The lab-frame angular momentum of the centre of mass, written in rotating coordinates. -/
def labAngularMomentum (Ω : ℝ) (X Y U V : ℝ → ℝ) (t : ℝ) : ℝ :=
  X t * V t - Y t * U t + Ω * (X t ^ 2 + Y t ^ 2)

namespace IsTrajectory

variable {ωx ωy Ω : ℝ} {X Y U V : ℝ → ℝ} (h : IsTrajectory ωx ωy Ω X Y U V)
include h

lemma hasDerivAt_jacobi (t : ℝ) : HasDerivAt (jacobi ωx ωy Ω X Y U V) 0 t := by
  have hX := h.hasDerivAt_X t
  have hY := h.hasDerivAt_Y t
  have hU := h.hasDerivAt_U t
  have hV := h.hasDerivAt_V t
  have := ((((hU.pow 2).add (hV.pow 2)).div_const 2).add
    ((((hX.pow 2).const_mul (ωx ^ 2 - Ω ^ 2)).add
      ((hY.pow 2).const_mul (ωy ^ 2 - Ω ^ 2))).div_const 2))
  convert this using 1
  simp only [Nat.cast_ofNat]
  ring

/-- **Jacobi integral.** The energy in the rotating frame is conserved. -/
lemma jacobi_const (t s : ℝ) : jacobi ωx ωy Ω X Y U V t = jacobi ωx ωy Ω X Y U V s :=
  is_const_of_deriv_eq_zero (fun t => (h.hasDerivAt_jacobi t).differentiableAt)
    (fun t => (h.hasDerivAt_jacobi t).deriv) t s

/-- **Torque balance.** The lab-frame angular momentum changes at the rate
`(ω_x² - ω_y²) X Y`. -/
lemma hasDerivAt_labAngularMomentum (t : ℝ) :
    HasDerivAt (labAngularMomentum Ω X Y U V) ((ωx ^ 2 - ωy ^ 2) * X t * Y t) t := by
  have hX := h.hasDerivAt_X t
  have hY := h.hasDerivAt_Y t
  have hU := h.hasDerivAt_U t
  have hV := h.hasDerivAt_V t
  have := ((hX.mul hV).sub (hY.mul hU)).add (((hX.pow 2).add (hY.pow 2)).const_mul Ω)
  convert this using 1
  simp only [Nat.cast_ofNat]
  ring

/-- **Angular momentum in an axisymmetric trap.** If `ω_x = ω_y` the lab-frame angular momentum
of the centre of mass is conserved. -/
lemma labAngularMomentum_const (hω : ωx = ωy) (t s : ℝ) :
    labAngularMomentum Ω X Y U V t = labAngularMomentum Ω X Y U V s := by
  have hd : ∀ t, HasDerivAt (labAngularMomentum Ω X Y U V) 0 t := fun t => by
    simpa [hω] using h.hasDerivAt_labAngularMomentum t
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t s

/-- **Stability below the window.** If `Ω² < ω_x²` and `Ω² < ω_y²`, the Jacobi energy is
positive definite and bounds the trajectory at all times. -/
lemma sq_le_of_below (hx : Ω ^ 2 < ωx ^ 2) (hy : Ω ^ 2 < ωy ^ 2) (t : ℝ) :
    X t ^ 2 ≤ 2 * jacobi ωx ωy Ω X Y U V 0 / (ωx ^ 2 - Ω ^ 2) ∧
      Y t ^ 2 ≤ 2 * jacobi ωx ωy Ω X Y U V 0 / (ωy ^ 2 - Ω ^ 2) := by
  rw [← h.jacobi_const t 0]
  have ha : 0 < ωx ^ 2 - Ω ^ 2 := by linarith
  have hb : 0 < ωy ^ 2 - Ω ^ 2 := by linarith
  unfold jacobi
  constructor <;> rw [le_div_iff₀ (by assumption)] <;>
    nlinarith [sq_nonneg (U t), sq_nonneg (V t), mul_nonneg ha.le (sq_nonneg (X t)),
      mul_nonneg hb.le (sq_nonneg (Y t))]

end IsTrajectory

/-! ## B. The characteristic polynomial -/

/-- The characteristic polynomial of the rotating-frame centre-of-mass motion. -/
def charPoly (ωx ωy Ω : ℝ) (λ' : ℝ) : ℝ :=
  (λ' ^ 2 + (ωx ^ 2 - Ω ^ 2)) * (λ' ^ 2 + (ωy ^ 2 - Ω ^ 2)) + 4 * Ω ^ 2 * λ' ^ 2

/-- **Exponential modes.** A real root `λ` of the characteristic polynomial gives the trajectory
`X = 2 Ω λ e^{λ t}`, `Y = (λ² + ω_x² - Ω²) e^{λ t}`. -/
lemma isTrajectory_exp {ωx ωy Ω λ' : ℝ} (hλ : charPoly ωx ωy Ω λ' = 0) :
    IsTrajectory ωx ωy Ω (fun t => 2 * Ω * λ' * exp (λ' * t))
      (fun t => (λ' ^ 2 + (ωx ^ 2 - Ω ^ 2)) * exp (λ' * t))
      (fun t => λ' * (2 * Ω * λ' * exp (λ' * t)))
      (fun t => λ' * ((λ' ^ 2 + (ωx ^ 2 - Ω ^ 2)) * exp (λ' * t))) := by
  have he : ∀ t, HasDerivAt (fun t => exp (λ' * t)) (λ' * exp (λ' * t)) t := fun t => by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul λ').exp
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · convert (he t).const_mul (2 * Ω * λ') using 1; ring
  · convert (he t).const_mul (λ' ^ 2 + (ωx ^ 2 - Ω ^ 2)) using 1; ring
  · convert (he t).const_mul (λ' * (2 * Ω * λ')) using 1
    · ext s; ring
    · ring
  · convert (he t).const_mul (λ' * (λ' ^ 2 + (ωx ^ 2 - Ω ^ 2))) using 1
    · ext s; ring
    · unfold charPoly at hλ
      linear_combination (-exp (λ' * t)) * hλ

/-! ## C. The instability window -/

/-- `(ω_x² - Ω²)(ω_y² - Ω²) < 0` says that `Ω²` lies strictly between `ω_x²` and `ω_y²`. -/
lemma mul_neg_iff_window (ωx ωy Ω : ℝ) :
    (ωx ^ 2 - Ω ^ 2) * (ωy ^ 2 - Ω ^ 2) < 0 ↔
      (ωx ^ 2 < Ω ^ 2 ∧ Ω ^ 2 < ωy ^ 2) ∨ (ωy ^ 2 < Ω ^ 2 ∧ Ω ^ 2 < ωx ^ 2) := by
  rw [mul_neg_iff]
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩

/-- **The instability window.** In a trap with `ω_x² + ω_y² > 0`, a growing exponential mode
`λ > 0` exists if and only if `Ω²` lies strictly between `ω_x²` and `ω_y²`. -/
lemma exists_pos_root_iff {ωx ωy Ω : ℝ} (hω : 0 < ωx ^ 2 + ωy ^ 2) :
    (∃ λ' > 0, charPoly ωx ωy Ω λ' = 0) ↔ (ωx ^ 2 - Ω ^ 2) * (ωy ^ 2 - Ω ^ 2) < 0 := by
  set a := ωx ^ 2 - Ω ^ 2
  set b := ωy ^ 2 - Ω ^ 2
  have hB : 0 < a + b + 4 * Ω ^ 2 := by simp only [a, b]; nlinarith [sq_nonneg Ω]
  constructor
  · rintro ⟨λ', hλ, h⟩
    unfold charPoly at h
    have hs : 0 < λ' ^ 2 := by positivity
    have : a * b = -(λ' ^ 2 * λ' ^ 2 + (a + b + 4 * Ω ^ 2) * λ' ^ 2) := by
      linear_combination h
    rw [this]
    have := mul_pos hB hs
    nlinarith [mul_pos hs hs]
  · intro hab
    set B := a + b + 4 * Ω ^ 2
    have hD : 0 ≤ B ^ 2 - 4 * (a * b) := by nlinarith [sq_nonneg B]
    set r := √(B ^ 2 - 4 * (a * b))
    have hr : r ^ 2 = B ^ 2 - 4 * (a * b) := Real.sq_sqrt hD
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hrB : B < r := by nlinarith
    set s := (r - B) / 2
    have hs : 0 < s := by simp only [s]; linarith
    refine ⟨√s, Real.sqrt_pos.2 hs, ?_⟩
    have hss : √s ^ 2 = s := Real.sq_sqrt hs.le
    unfold charPoly
    rw [hss]
    simp only [s]
    linear_combination (1 / 4) * hr

/-- **Runaway.** A growing mode with `Ω ≠ 0` gives a trajectory that leaves every bounded set. -/
lemma not_bounded_of_root {ωx ωy Ω λ' : ℝ} (hΩ : Ω ≠ 0) (hλ : 0 < λ')
    (M : ℝ) : ∃ t, M < |2 * Ω * λ' * exp (λ' * t)| := by
  set k := 2 * |Ω| * λ'
  have hk : 0 < k := by simp only [k]; have := abs_pos.2 hΩ; positivity
  refine ⟨|M| / (k * λ'), ?_⟩
  have habs : |2 * Ω * λ' * exp (λ' * (|M| / (k * λ')))| =
      k * exp (λ' * (|M| / (k * λ'))) := by
    simp only [k, abs_mul, abs_two, abs_of_pos hλ, abs_of_pos (exp_pos _)]
  rw [habs]
  have h1 := Real.add_one_le_exp (λ' * (|M| / (k * λ')))
  have h2 : k * (λ' * (|M| / (k * λ'))) = |M| := by field_simp
  have h3 : M ≤ |M| := le_abs_self M
  nlinarith [mul_le_mul_of_nonneg_left h1 hk.le]

/-! ## D. Spectral stability outside the window -/

/-- The characteristic polynomial at a complex exponent. -/
def charPolyC (ωx ωy Ω : ℝ) (λ' : ℂ) : ℂ :=
  (λ' ^ 2 + ((ωx ^ 2 - Ω ^ 2 : ℝ) : ℂ)) * (λ' ^ 2 + ((ωy ^ 2 - Ω ^ 2 : ℝ) : ℂ)) +
    4 * (Ω : ℂ) ^ 2 * λ' ^ 2

private lemma re_eq_zero_of_sq_eq {λ' : ℂ} {r : ℝ} (hr : r < 0) (h : λ' ^ 2 = (r : ℂ)) :
    λ'.re = 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
  by_contra hne
  have : λ'.im = 0 := by
    have : λ'.re * (2 * λ'.im) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hne
    · linarith
  rw [this] at hre
  nlinarith [sq_nonneg λ'.re]

/-- **Spectral stability outside the window.** If `Ω²` is not in the closed window, i.e.
`(ω_x² - Ω²)(ω_y² - Ω²) > 0`, every exponent of the centre-of-mass motion is purely imaginary. -/
lemma re_eq_zero_of_root {ωx ωy Ω : ℝ} (hω : 0 < ωx ^ 2 + ωy ^ 2)
    (hab : 0 < (ωx ^ 2 - Ω ^ 2) * (ωy ^ 2 - Ω ^ 2)) {λ' : ℂ} (h : charPolyC ωx ωy Ω λ' = 0) :
    λ'.re = 0 := by
  set a := ωx ^ 2 - Ω ^ 2
  set b := ωy ^ 2 - Ω ^ 2
  set B := a + b + 4 * Ω ^ 2
  have hB : 0 < B := by simp only [B, a, b]; nlinarith [sq_nonneg Ω]
  have hD : 0 ≤ B ^ 2 - 4 * (a * b) := by
    have : B ^ 2 - 4 * (a * b) = (a - b) ^ 2 + 8 * Ω ^ 2 * (ωx ^ 2 + ωy ^ 2) := by
      simp only [B, a, b]; ring
    rw [this]; positivity
  set r := √(B ^ 2 - 4 * (a * b))
  have hr : r ^ 2 = B ^ 2 - 4 * (a * b) := Real.sq_sqrt hD
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrB : r < B := by nlinarith
  have hfac : (λ' ^ 2 - (((r - B) / 2 : ℝ) : ℂ)) * (λ' ^ 2 - (((-r - B) / 2 : ℝ) : ℂ)) = 0 := by
    have hr' : (r : ℂ) ^ 2 = (B : ℂ) ^ 2 - 4 * ((a : ℂ) * b) := by exact_mod_cast hr
    unfold charPolyC at h
    simp only [B, a, b] at hr' ⊢
    push_cast at hr' h ⊢
    linear_combination h - (1 / 4) * hr'
  rcases mul_eq_zero.1 hfac with h1 | h1
  · exact re_eq_zero_of_sq_eq (by linarith) (sub_eq_zero.1 h1)
  · exact re_eq_zero_of_sq_eq (by linarith) (sub_eq_zero.1 h1)

end ColdAtoms.RotatingCenterOfMass
