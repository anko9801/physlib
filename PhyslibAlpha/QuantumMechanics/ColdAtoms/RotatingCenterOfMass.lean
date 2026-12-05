/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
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
- `jacobiForm_pos_iff` : energetic stability exactly below the window.
- `stable_but_not_energetic` : above the window the motion is spectrally stable but has an
  anomalous (negative-energy) direction.
- `charPolyC_isotropic` : the rotating-frame Kohn frequencies `ω ± Ω`.

## iii. Table of contents

- A. The equations of motion and their invariants
- B. The characteristic polynomial
- C. The instability window
- D. Spectral stability outside the window
- E. Energetic versus dynamical stability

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
  exact this.congr_deriv (by ring)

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
  exact this.congr_deriv (by ring)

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
def charPoly (ωx ωy Ω : ℝ) (μ : ℝ) : ℝ :=
  (μ ^ 2 + (ωx ^ 2 - Ω ^ 2)) * (μ ^ 2 + (ωy ^ 2 - Ω ^ 2)) + 4 * Ω ^ 2 * μ ^ 2

/-- **Exponential modes.** A real root `λ` of the characteristic polynomial gives the trajectory
`X = 2 Ω λ e^{λ t}`, `Y = (λ² + ω_x² - Ω²) e^{λ t}`. -/
lemma isTrajectory_exp {ωx ωy Ω μ : ℝ} (hμ : charPoly ωx ωy Ω μ = 0) :
    IsTrajectory ωx ωy Ω (fun t => 2 * Ω * μ * exp (μ * t))
      (fun t => (μ ^ 2 + (ωx ^ 2 - Ω ^ 2)) * exp (μ * t))
      (fun t => μ * (2 * Ω * μ * exp (μ * t)))
      (fun t => μ * ((μ ^ 2 + (ωx ^ 2 - Ω ^ 2)) * exp (μ * t))) := by
  have he : ∀ t, HasDerivAt (fun t => exp (μ * t)) (μ * exp (μ * t)) t := fun t => by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul μ).exp
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · convert (he t).const_mul (2 * Ω * μ) using 1; ring
  · convert (he t).const_mul (μ ^ 2 + (ωx ^ 2 - Ω ^ 2)) using 1; ring
  · convert (he t).const_mul (μ * (2 * Ω * μ)) using 1
    · ext s; ring
    · ring
  · convert (he t).const_mul (μ * (μ ^ 2 + (ωx ^ 2 - Ω ^ 2))) using 1
    · ext s; ring
    · unfold charPoly at hμ
      linear_combination (-exp (μ * t)) * hμ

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
    (∃ μ > 0, charPoly ωx ωy Ω μ = 0) ↔ (ωx ^ 2 - Ω ^ 2) * (ωy ^ 2 - Ω ^ 2) < 0 := by
  set a := ωx ^ 2 - Ω ^ 2
  set b := ωy ^ 2 - Ω ^ 2
  have hB : 0 < a + b + 4 * Ω ^ 2 := by simp only [a, b]; nlinarith [sq_nonneg Ω]
  constructor
  · rintro ⟨μ, hμ, h⟩
    unfold charPoly at h
    have hs : 0 < μ ^ 2 := by positivity
    have : a * b = -(μ ^ 2 * μ ^ 2 + (a + b + 4 * Ω ^ 2) * μ ^ 2) := by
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
lemma not_bounded_of_root {Ω μ : ℝ} (hΩ : Ω ≠ 0) (hμ : 0 < μ)
    (M : ℝ) : ∃ t, M < |2 * Ω * μ * exp (μ * t)| := by
  set k := 2 * |Ω| * μ
  have hk : 0 < k := by simp only [k]; have := abs_pos.2 hΩ; positivity
  refine ⟨|M| / (k * μ), ?_⟩
  have habs : |2 * Ω * μ * exp (μ * (|M| / (k * μ)))| =
      k * exp (μ * (|M| / (k * μ))) := by
    simp only [k, abs_mul, abs_two, abs_of_pos hμ, abs_of_pos (exp_pos _)]
  rw [habs]
  have h1 := Real.add_one_le_exp (μ * (|M| / (k * μ)))
  have h2 : k * (μ * (|M| / (k * μ))) = |M| := by field_simp
  have h3 : M ≤ |M| := le_abs_self M
  nlinarith [mul_le_mul_of_nonneg_left h1 hk.le]

/-! ## D. Spectral stability outside the window -/

/-- The characteristic polynomial at a complex exponent. -/
def charPolyC (ωx ωy Ω : ℝ) (μ : ℂ) : ℂ :=
  (μ ^ 2 + ((ωx ^ 2 - Ω ^ 2 : ℝ) : ℂ)) * (μ ^ 2 + ((ωy ^ 2 - Ω ^ 2 : ℝ) : ℂ)) +
    4 * (Ω : ℂ) ^ 2 * μ ^ 2

private lemma re_eq_zero_of_sq_eq {μ : ℂ} {r : ℝ} (hr : r < 0) (h : μ ^ 2 = (r : ℂ)) :
    μ.re = 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
  by_contra hne
  have : μ.im = 0 := by
    have : μ.re * (2 * μ.im) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hne
    · linarith
  rw [this] at hre
  nlinarith [sq_nonneg μ.re]

/-- **Spectral stability outside the window.** If `Ω²` is not in the closed window, i.e.
`(ω_x² - Ω²)(ω_y² - Ω²) > 0`, every exponent of the centre-of-mass motion is purely imaginary. -/
lemma re_eq_zero_of_root {ωx ωy Ω : ℝ} (hω : 0 < ωx ^ 2 + ωy ^ 2)
    (hab : 0 < (ωx ^ 2 - Ω ^ 2) * (ωy ^ 2 - Ω ^ 2)) {μ : ℂ} (h : charPolyC ωx ωy Ω μ = 0) :
    μ.re = 0 := by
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
  have hfac : (μ ^ 2 - (((r - B) / 2 : ℝ) : ℂ)) * (μ ^ 2 - (((-r - B) / 2 : ℝ) : ℂ)) = 0 := by
    have hr' : (r : ℂ) ^ 2 = (B : ℂ) ^ 2 - 4 * ((a : ℂ) * b) := by exact_mod_cast hr
    unfold charPolyC at h
    simp only [B, a, b] at hr' ⊢
    push_cast at hr' h ⊢
    linear_combination h - (1 / 4) * hr'
  rcases mul_eq_zero.1 hfac with h1 | h1
  · exact re_eq_zero_of_sq_eq (by linarith) (sub_eq_zero.1 h1)
  · exact re_eq_zero_of_sq_eq (by linarith) (sub_eq_zero.1 h1)

/-! ## E. Energetic versus dynamical stability -/

/-- The Jacobi energy as a quadratic form of a phase-space point. -/
def jacobiForm (ωx ωy Ω X Y U V : ℝ) : ℝ :=
  (U ^ 2 + V ^ 2) / 2 + ((ωx ^ 2 - Ω ^ 2) * X ^ 2 + (ωy ^ 2 - Ω ^ 2) * Y ^ 2) / 2

/-- **Energetic stability.** The Jacobi energy is positive definite exactly below the window,
`Ω² < min(ω_x², ω_y²)`. -/
lemma jacobiForm_pos_iff (ωx ωy Ω : ℝ) :
    (∀ X Y U V : ℝ, (X, Y, U, V) ≠ 0 → 0 < jacobiForm ωx ωy Ω X Y U V) ↔
      Ω ^ 2 < ωx ^ 2 ∧ Ω ^ 2 < ωy ^ 2 := by
  constructor
  · intro h
    have hx := h 1 0 0 0 (by simp)
    have hy := h 0 1 0 0 (by simp)
    simp only [jacobiForm] at hx hy
    constructor <;> nlinarith
  · rintro ⟨hx, hy⟩ X Y U V hne
    have ha : 0 < ωx ^ 2 - Ω ^ 2 := by linarith
    have hb : 0 < ωy ^ 2 - Ω ^ 2 := by linarith
    unfold jacobiForm
    by_contra hle
    rw [not_lt] at hle
    have hX2 := mul_nonneg ha.le (sq_nonneg X)
    have hY2 := mul_nonneg hb.le (sq_nonneg Y)
    have hU : U = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by
      nlinarith [sq_nonneg U, sq_nonneg V])
    have hV : V = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by
      nlinarith [sq_nonneg U, sq_nonneg V])
    have hX : X = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      ((mul_eq_zero.1 (by nlinarith [sq_nonneg U, sq_nonneg V] :
        (ωx ^ 2 - Ω ^ 2) * X ^ 2 = 0)).resolve_left ha.ne')
    have hY : Y = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      ((mul_eq_zero.1 (by nlinarith [sq_nonneg U, sq_nonneg V] :
        (ωy ^ 2 - Ω ^ 2) * Y ^ 2 = 0)).resolve_left hb.ne')
    exact hne (by simp [hX, hY, hU, hV])

/-- **Anomalous mode above the window.** For `Ω² > max(ω_x², ω_y²)` every exponent of the
centre-of-mass motion is purely imaginary (spectral stability), yet a displacement along `x`
has negative Jacobi energy: the motion is dynamically stable but energetically unstable, the
mechanism by which dissipation drives a stirred cloud away. -/
lemma stable_but_not_energetic {ωx ωy Ω : ℝ} (hω : 0 < ωx ^ 2 + ωy ^ 2)
    (hx : ωx ^ 2 < Ω ^ 2) (hy : ωy ^ 2 < Ω ^ 2) :
    (∀ μ : ℂ, charPolyC ωx ωy Ω μ = 0 → μ.re = 0) ∧ jacobiForm ωx ωy Ω 1 0 0 0 < 0 := by
  refine ⟨fun μ h => re_eq_zero_of_root hω ?_ h, ?_⟩
  · nlinarith
  · simp only [jacobiForm]; nlinarith

/-- **Rotating-frame Kohn frequencies.** In an isotropic trap the centre of mass oscillates in
the rotating frame at `ω + Ω` and `ω - Ω`; the lower one vanishes at `Ω = ω`. -/
lemma charPolyC_isotropic (ω Ω : ℝ) :
    charPolyC ω ω Ω (Complex.I * ((ω + Ω : ℝ) : ℂ)) = 0 ∧
      charPolyC ω ω Ω (Complex.I * ((ω - Ω : ℝ) : ℂ)) = 0 := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  unfold charPolyC
  push_cast
  constructor
  · set ν : ℂ := (ω : ℂ) + Ω
    linear_combination (ν ^ 2 * ((Complex.I ^ 2 - 1) * ν ^ 2 + 2 * ((ω : ℂ) ^ 2 - Ω ^ 2)) +
      4 * (Ω : ℂ) ^ 2 * ν ^ 2) * hI
  · set ν : ℂ := (ω : ℂ) - Ω
    linear_combination (ν ^ 2 * ((Complex.I ^ 2 - 1) * ν ^ 2 + 2 * ((ω : ℂ) ^ 2 - Ω ^ 2)) +
      4 * (Ω : ℂ) ^ 2 * ν ^ 2) * hI

end ColdAtoms.RotatingCenterOfMass
