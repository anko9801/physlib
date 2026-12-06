/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.RotatingVariational
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# The rotating Gross–Pitaevskii functional in a harmonic trap

In a harmonic trap the rotating-frame Gross–Pitaevskii energy density is a magnetic kinetic
energy plus a trap weakened by the centrifugal force, pointwise. From this follow the exact
range of stable rotation `|Ω| ≤ ω`, the bound `ω |L| ≤ E_kin + E_trap`, and a concrete
instance of the variational framework of `RotatingVariational` with its time reversal.

## i. Overview

Take a two-dimensional condensate (or the transverse plane of a pancake) with `ħ = m = 1`,
radial trap frequency `ω` and contact coupling `g`. At a point `(x, y)` write `z = ψ`,
`z_x = ∂ₓψ`, `z_y = ∂_yψ`. The lab-frame energy density is

`e = (|z_x|² + |z_y|²) / 2 + ω² (x² + y²) |z|² / 2 + g |z|⁴ / 2`

and the angular-momentum density is `ℓ = Re(z̄ (-i)(x z_y - y z_x))`. With the vector potential
`A = Ω (-y, x)` of the rotation,

`e - Ω ℓ = |(∇ - i A) z|² / 2 + (ω² - Ω²)(x² + y²) |z|² / 2 + g |z|⁴ / 2`

holds exactly, pointwise and without integration by parts. Consequences:

* for `|Ω| ≤ ω` and `g ≥ 0` the rotating energy density is nonnegative;
* `ω |ℓ| ≤ e_kin + e_trap` pointwise, hence `ω |L| ≤ E_kin + E_trap`;
* for `|Ω| ≤ ω` the rotating energy is coercive,
  `E₀ - Ω L ≥ (1 - |Ω| / ω)(E_kin + E_trap) + E_int`;
* at `Ω = ω` the trap is exactly cancelled and only the Landau-level energy and the
  interaction remain, the lowest-Landau-level regime of fast rotation.

Collecting the densities over normalized states with integrable densities gives the concrete
functionals `E₀`, `L`. Complex conjugation is a time reversal in the sense of
`RotatingVariational.TimeReversal`, so all results there (monotone angular momentum, `Ω_c`
characterization, rigidity below `Ω_c`) apply to this functional.

## ii. Key results

- `rotDensity_eq` : the pointwise completion of the square.
- `rotDensity_nonneg`, `abs_angularDensity_le`, `rotDensity_ge` : pointwise bounds.
- `rotDensity_at_trap` : at `Ω = ω` the trap cancels.
- `State.rotEnergy_nonneg`, `State.abs_angularMomentum_le`, `State.rotEnergy_ge` : the
  integrated bounds.
- `timeReversal` : complex conjugation as a time reversal of the concrete functional.
- `CriticalBelowTrap`, `SingleQuantumJump` : precise statements of a known-but-unformalized
  bound and of an open problem.

## iii. Table of contents

- A. Pointwise densities
- B. Completion of the square
- C. States and the integrated functionals
- D. Time reversal
- E. Statements beyond this file

## iv. References

- R. Seiringer, *Gross–Pitaevskii theory of the rotating Bose gas*, Comm. Math. Phys. 229
  (2002), 491–509. https://doi.org/10.1007/s00220-002-0695-2
- A. Aftalion, X. Blanc and F. Nier, *Lowest Landau level functional and Bargmann spaces for
  Bose–Einstein condensates*, J. Funct. Anal. 241 (2006), 661–702.
- A. L. Fetter, *Rotating trapped Bose–Einstein condensates*, Rev. Mod. Phys. 81 (2009), 647.
-/

@[expose] public noncomputable section

namespace ColdAtoms.RotatingEnergyDensity

open Complex MeasureTheory ComplexConjugate

/-! ## A. Pointwise densities -/

/-- Kinetic energy density `(|z_x|² + |z_y|²) / 2`. -/
def kineticDensity (zx zy : ℂ) : ℝ := (normSq zx + normSq zy) / 2

/-- Trap energy density `ω² (x² + y²) |z|² / 2`. -/
def trapDensity (ω x y : ℝ) (z : ℂ) : ℝ := ω ^ 2 * (x ^ 2 + y ^ 2) * normSq z / 2

/-- Contact interaction density `g |z|⁴ / 2`. -/
def interactionDensity (g : ℝ) (z : ℂ) : ℝ := g * normSq z ^ 2 / 2

/-- Lab-frame Gross–Pitaevskii energy density. -/
def energyDensity (ω g x y : ℝ) (z zx zy : ℂ) : ℝ :=
  kineticDensity zx zy + trapDensity ω x y z + interactionDensity g z

/-- Angular-momentum density `Re(z̄ (-i)(x z_y - y z_x))`. -/
def angularDensity (x y : ℝ) (z zx zy : ℂ) : ℝ :=
  (conj z * (-I) * (x * zy - y * zx)).re

/-- Magnetic kinetic density `|(∇ - i A) z|² / 2` with `A = Ω (-y, x)`. -/
def magneticDensity (Ω x y : ℝ) (z zx zy : ℂ) : ℝ :=
  (normSq (zx + I * (Ω * y) * z) + normSq (zy - I * (Ω * x) * z)) / 2

/-! ## B. Completion of the square -/

/-- **Completion of the square.** The rotating-frame energy density is the magnetic kinetic
density plus the centrifugally weakened trap plus the interaction. -/
lemma rotDensity_eq (ω g Ω x y : ℝ) (z zx zy : ℂ) :
    energyDensity ω g x y z zx zy - Ω * angularDensity x y z zx zy =
      magneticDensity Ω x y z zx zy +
        (ω ^ 2 - Ω ^ 2) * (x ^ 2 + y ^ 2) * normSq z / 2 + interactionDensity g z := by
  simp only [energyDensity, kineticDensity, trapDensity, interactionDensity, angularDensity,
    magneticDensity, normSq_apply, mul_re, mul_im, add_re, add_im, sub_re, sub_im, conj_re,
    conj_im, I_re, I_im, neg_re, neg_im, ofReal_re, ofReal_im]
  ring

lemma magneticDensity_nonneg (Ω x y : ℝ) (z zx zy : ℂ) : 0 ≤ magneticDensity Ω x y z zx zy :=
  div_nonneg (add_nonneg (normSq_nonneg _) (normSq_nonneg _)) zero_le_two

/-- **Stable rotation.** For `Ω² ≤ ω²` and `g ≥ 0` the rotating energy density is
nonnegative. -/
lemma rotDensity_nonneg {ω g Ω : ℝ} (hΩ : Ω ^ 2 ≤ ω ^ 2) (hg : 0 ≤ g) (x y : ℝ) (z zx zy : ℂ) :
    0 ≤ energyDensity ω g x y z zx zy - Ω * angularDensity x y z zx zy := by
  rw [rotDensity_eq]
  have := magneticDensity_nonneg Ω x y z zx zy
  have : 0 ≤ (ω ^ 2 - Ω ^ 2) * (x ^ 2 + y ^ 2) * normSq z / 2 := by
    have := normSq_nonneg z
    have : 0 ≤ ω ^ 2 - Ω ^ 2 := by linarith
    positivity
  have : 0 ≤ interactionDensity g z := by unfold interactionDensity; positivity
  linarith

/-- **Trap cancellation at `Ω = ω`.** Only the Landau-level energy and the interaction
remain. -/
lemma rotDensity_at_trap (ω g x y : ℝ) (z zx zy : ℂ) :
    energyDensity ω g x y z zx zy - ω * angularDensity x y z zx zy =
      magneticDensity ω x y z zx zy + interactionDensity g z := by
  rw [rotDensity_eq]; ring

/-- **Pointwise angular-momentum bound.** `ω |ℓ| ≤ e_kin + e_trap`. -/
lemma abs_angularDensity_le (ω x y : ℝ) (z zx zy : ℂ) :
    ω * |angularDensity x y z zx zy| ≤ kineticDensity zx zy + trapDensity ω x y z := by
  have h₁ := rotDensity_nonneg (ω := ω) (g := 0) (Ω := ω) le_rfl le_rfl x y z zx zy
  have h₂ := rotDensity_nonneg (ω := ω) (g := 0) (Ω := -ω) (by ring_nf; rfl) le_rfl x y z zx zy
  simp only [energyDensity, interactionDensity] at h₁ h₂
  rcases abs_cases (angularDensity x y z zx zy) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
    nlinarith

/-- **Pointwise coercivity.** For `|Ω| ≤ ω` with `ω > 0`,
`e - Ω ℓ ≥ (1 - |Ω| / ω)(e_kin + e_trap) + e_int`. -/
lemma rotDensity_ge {ω g Ω : ℝ} (hω : 0 < ω) (x y : ℝ) (z zx zy : ℂ) :
    (1 - |Ω| / ω) * (kineticDensity zx zy + trapDensity ω x y z) + interactionDensity g z ≤
      energyDensity ω g x y z zx zy - Ω * angularDensity x y z zx zy := by
  have h := abs_angularDensity_le ω x y z zx zy
  have h' : Ω * angularDensity x y z zx zy ≤
      |Ω| / ω * (kineticDensity zx zy + trapDensity ω x y z) := by
    calc Ω * angularDensity x y z zx zy ≤ |Ω| * |angularDensity x y z zx zy| := by
          rw [← abs_mul]; exact le_abs_self _
      _ = |Ω| / ω * (ω * |angularDensity x y z zx zy|) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  unfold energyDensity
  linarith

/-! ## C. States and the integrated functionals -/

/-- A normalized condensate wave function on the plane, with its partial derivatives and
integrable energy and angular-momentum densities. -/
structure State where
  /-- The wave function. -/
  ψ : ℝ × ℝ → ℂ
  /-- Its `x` derivative. -/
  ψx : ℝ × ℝ → ℂ
  /-- Its `y` derivative. -/
  ψy : ℝ × ℝ → ℂ
  hasDerivAt_x : ∀ p : ℝ × ℝ, HasDerivAt (fun x => ψ (x, p.2)) (ψx p) p.1
  hasDerivAt_y : ∀ p : ℝ × ℝ, HasDerivAt (fun y => ψ (p.1, y)) (ψy p) p.2
  normalized : ∫ p, normSq (ψ p) = 1
  integrable_kinetic : Integrable fun p => kineticDensity (ψx p) (ψy p)
  integrable_normSq_sq : Integrable fun p => normSq (ψ p) ^ 2
  integrable_trap : Integrable fun p => (p.1 ^ 2 + p.2 ^ 2) * normSq (ψ p)
  integrable_angular : Integrable fun p => angularDensity p.1 p.2 (ψ p) (ψx p) (ψy p)

namespace State

variable (ω g : ℝ) (S : State)

/-- Kinetic energy. -/
def kinetic : ℝ := ∫ p, kineticDensity (S.ψx p) (S.ψy p)

/-- Trap energy. -/
def trap : ℝ := ∫ p, trapDensity ω p.1 p.2 (S.ψ p)

/-- Interaction energy. -/
def interaction : ℝ := ∫ p, interactionDensity g (S.ψ p)

/-- The lab-frame Gross–Pitaevskii energy. -/
def energy : ℝ := ∫ p, energyDensity ω g p.1 p.2 (S.ψ p) (S.ψx p) (S.ψy p)

/-- The angular momentum `⟨L_z⟩`. -/
def angularMomentum : ℝ := ∫ p, angularDensity p.1 p.2 (S.ψ p) (S.ψx p) (S.ψy p)

lemma integrable_trapDensity : Integrable fun p => trapDensity ω p.1 p.2 (S.ψ p) := by
  have := (S.integrable_trap.const_mul (ω ^ 2)).div_const 2
  refine this.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [trapDensity]; ring

lemma integrable_interactionDensity : Integrable fun p => interactionDensity g (S.ψ p) := by
  have := (S.integrable_normSq_sq.const_mul g).div_const 2
  exact this.congr (Filter.Eventually.of_forall fun p => rfl)

lemma integrable_energyDensity :
    Integrable fun p => energyDensity ω g p.1 p.2 (S.ψ p) (S.ψx p) (S.ψy p) :=
  (S.integrable_kinetic.add (S.integrable_trapDensity ω)).add (S.integrable_interactionDensity g)

lemma energy_eq : S.energy ω g = S.kinetic + S.trap ω + S.interaction g := by
  unfold energy kinetic trap interaction energyDensity
  rw [← integral_add S.integrable_kinetic (S.integrable_trapDensity ω), ← integral_add]
  · exact S.integrable_kinetic.add (S.integrable_trapDensity ω)
  · exact S.integrable_interactionDensity g

/-- The rotating energy is the integral of the rotating density. -/
lemma rotEnergy_eq (Ω : ℝ) :
    S.energy ω g - Ω * S.angularMomentum =
      ∫ p, (energyDensity ω g p.1 p.2 (S.ψ p) (S.ψx p) (S.ψy p) -
        Ω * angularDensity p.1 p.2 (S.ψ p) (S.ψx p) (S.ψy p)) := by
  unfold energy angularMomentum
  rw [integral_sub (S.integrable_energyDensity ω g) (S.integrable_angular.const_mul Ω),
    integral_const_mul]

/-- **Stable rotation.** For `Ω² ≤ ω²` and `g ≥ 0` the rotating energy is nonnegative. -/
lemma rotEnergy_nonneg {Ω : ℝ} (hΩ : Ω ^ 2 ≤ ω ^ 2) (hg : 0 ≤ g) :
    0 ≤ S.energy ω g - Ω * S.angularMomentum := by
  rw [rotEnergy_eq]
  exact integral_nonneg fun p => rotDensity_nonneg hΩ hg _ _ _ _ _

/-- **Angular-momentum bound.** `ω |⟨L_z⟩| ≤ E_kin + E_trap`. -/
lemma abs_angularMomentum_le {ω : ℝ} (hω : 0 ≤ ω) :
    ω * |S.angularMomentum| ≤ S.kinetic + S.trap ω := by
  unfold angularMomentum kinetic trap
  have h1 := mul_le_mul_of_nonneg_left
    (abs_integral_le_integral_abs (f := fun p => angularDensity p.1 p.2 (S.ψ p) (S.ψx p) (S.ψy p))
      (μ := volume)) hω
  have h2 := (integral_const_mul (μ := volume) ω
    fun p => |angularDensity p.1 p.2 (S.ψ p) (S.ψx p) (S.ψy p)|).symm
  have h3 := integral_mono (S.integrable_angular.abs.const_mul ω)
    (S.integrable_kinetic.add (S.integrable_trapDensity ω))
    fun p => abs_angularDensity_le ω p.1 p.2 (S.ψ p) (S.ψx p) (S.ψy p)
  have h4 := integral_add S.integrable_kinetic (S.integrable_trapDensity ω)
  simp only [Pi.add_apply] at h3 h4
  linarith

/-- **Coercivity.** For `ω > 0`,
`E₀ - Ω L ≥ (1 - |Ω| / ω)(E_kin + E_trap) + E_int`. -/
lemma rotEnergy_ge {ω : ℝ} (hω : 0 < ω) (Ω : ℝ) :
    (1 - |Ω| / ω) * (S.kinetic + S.trap ω) + S.interaction g ≤
      S.energy ω g - Ω * S.angularMomentum := by
  have h := S.abs_angularMomentum_le hω.le
  have h' : Ω * S.angularMomentum ≤ |Ω| / ω * (S.kinetic + S.trap ω) := by
    calc Ω * S.angularMomentum ≤ |Ω| * |S.angularMomentum| := by
          rw [← abs_mul]; exact le_abs_self _
      _ = |Ω| / ω * (ω * |S.angularMomentum|) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  rw [S.energy_eq]
  linarith

/-! ## D. Time reversal -/

/-- The complex conjugate state `ψ̄`, the time reversal of `ψ`. -/
def reverse : State where
  ψ p := starRingEnd ℂ (S.ψ p)
  ψx p := starRingEnd ℂ (S.ψx p)
  ψy p := starRingEnd ℂ (S.ψy p)
  hasDerivAt_x p := (S.hasDerivAt_x p).star
  hasDerivAt_y p := (S.hasDerivAt_y p).star
  normalized := by simpa only [normSq_conj] using S.normalized
  integrable_kinetic := by simpa only [kineticDensity, normSq_conj] using S.integrable_kinetic
  integrable_normSq_sq := by simpa only [normSq_conj] using S.integrable_normSq_sq
  integrable_trap := by simpa only [normSq_conj] using S.integrable_trap
  integrable_angular := by
    refine S.integrable_angular.neg.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Pi.neg_apply, angularDensity, mul_re, mul_im, sub_re, sub_im, conj_re, conj_im,
      I_re, I_im, neg_re, neg_im, ofReal_re, ofReal_im, conj_conj]
    ring

lemma energy_reverse : S.reverse.energy ω g = S.energy ω g := by
  simp only [energy, reverse, energyDensity, kineticDensity, trapDensity, interactionDensity,
    normSq_conj]

lemma angularMomentum_reverse : S.reverse.angularMomentum = -S.angularMomentum := by
  rw [angularMomentum, angularMomentum, ← integral_neg]
  congr 1
  ext p
  simp only [reverse, angularDensity, mul_re, mul_im, sub_re, sub_im, conj_re, conj_im, I_re, I_im,
    neg_re, neg_im, ofReal_re, ofReal_im, conj_conj]
  ring

end State

/-- **Time reversal.** Complex conjugation preserves the lab-frame energy and reverses the
angular momentum, so `RotatingVariational` applies to the rotating Gross–Pitaevskii functional:
the angular momentum of minimizers is nondecreasing in `Ω`, `Ω_c` is the exact onset of the
lowering of the ground energy, and below `Ω_c` all minimizers are non-rotating ground
states. -/
def timeReversal (ω g : ℝ) :
    RotatingVariational.TimeReversal (fun S : State => S.energy ω g)
      (fun S => S.angularMomentum) where
  rev := State.reverse
  energy S := S.energy_reverse ω g
  angularMomentum S := S.angularMomentum_reverse

/-- The lab-frame energy is bounded below by `0` for `g ≥ 0`. -/
lemma bddBelow_energy {ω g : ℝ} (hg : 0 ≤ g) : BddBelow (Set.range fun S : State => S.energy ω g) :=
  ⟨0, Set.forall_mem_range.2 fun S => by
    simpa using S.rotEnergy_nonneg ω g (Ω := 0) (by nlinarith [sq_nonneg ω]) hg⟩

/-- For `|Ω| ≤ ω` and `g ≥ 0` the rotating energy is bounded below, so the ground energy is
finite. -/
lemma bddBelow_rotEnergy {ω g Ω : ℝ} (hΩ : Ω ^ 2 ≤ ω ^ 2) (hg : 0 ≤ g) :
    BddBelow (Set.range (RotatingVariational.rotEnergy (fun S : State => S.energy ω g)
      (fun S => S.angularMomentum) Ω)) :=
  ⟨0, Set.forall_mem_range.2 fun S => S.rotEnergy_nonneg ω g hΩ hg⟩

/-- **Nucleation threshold for the concrete functional.** For `0 ≤ Ω < Ω_c`, every minimizer of
the rotating Gross–Pitaevskii energy is a non-rotating ground state. -/
lemma isMinimizer_zero_of_lt_critical {ω g Ω : ℝ} (hg : 0 ≤ g) (h0 : 0 ≤ Ω)
    (hc : Ω < RotatingVariational.criticalFrequency (fun S : State => S.energy ω g)
      (fun S => S.angularMomentum)) {S : State}
    (hS : RotatingVariational.IsMinimizer (fun S : State => S.energy ω g)
      (fun S => S.angularMomentum) Ω S) :
    S.angularMomentum = 0 ∧ RotatingVariational.IsMinimizer (fun S : State => S.energy ω g)
      (fun S => S.angularMomentum) 0 S :=
  haveI : Nonempty State := ⟨S⟩
  RotatingVariational.isMinimizer_zero_of_lt_critical (timeReversal ω g) (bddBelow_energy hg) h0
    hc hS

/-! ## E. Statements beyond this file

The two statements below are recorded precisely but not proved here. -/

/-- **`Ω_c < ω` for repulsive interactions.** Expected to follow from `rotDensity_at_trap`: at
`Ω = ω` lowest-Landau-level states `zⁿ e^{-|z|²/2}` make the interaction arbitrarily small, so
`e(ω) = ω`, while `e(0) > ω` by the harmonic-oscillator bound and `g > 0`; then
`RotatingVariational.groundEnergy_eq_of_le_critical` forces `Ω_c < ω`. Formalizing it needs the
oscillator lower bound (integration by parts) and Gaussian moment integrals. -/
def CriticalBelowTrap : Prop :=
  ∀ ω g : ℝ, 0 < ω → 0 < g →
    RotatingVariational.criticalFrequency (fun S : State => S.energy ω g)
      (fun S => S.angularMomentum) < ω

/-- **The first vortex carries exactly one quantum (open).** Just above `Ω_c` every minimizer has
angular momentum exactly `1` (a single centred vortex), for every `g > 0`. Known in the
weak-coupling and Thomas–Fermi asymptotic regimes and supported by numerics; as far as we know
open at fixed intermediate coupling. -/
def SingleQuantumJump : Prop :=
  ∀ ω g : ℝ, 0 < ω → 0 < g → ∃ δ > 0, ∀ Ω : ℝ,
    RotatingVariational.criticalFrequency (fun S : State => S.energy ω g)
      (fun S => S.angularMomentum) < Ω →
    Ω < RotatingVariational.criticalFrequency (fun S : State => S.energy ω g)
      (fun S => S.angularMomentum) + δ →
    ∀ S : State, RotatingVariational.IsMinimizer (fun S : State => S.energy ω g)
      (fun S => S.angularMomentum) Ω S → S.angularMomentum = 1

end ColdAtoms.RotatingEnergyDensity
