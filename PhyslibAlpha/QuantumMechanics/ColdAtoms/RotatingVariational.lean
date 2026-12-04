/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# The rotating-frame variational principle and the critical rotation frequency

A condensate stirred at angular velocity `Ω` (a rotating anisotropy such as an optical spoon or
a rotating magnetic field, in the limit of a vanishing anisotropy) relaxes in the rotating frame
to a minimizer of `E_Ω = E₀ - Ω L`, where `E₀` is the lab-frame Gross–Pitaevskii energy and `L`
the angular momentum about the stirring axis. Many qualitative facts about vortex nucleation
depend only on this affine structure in `Ω`, and are proved here for arbitrary functionals.

## i. Overview

Let `E₀, L : X → ℝ` on a set of states `X`. The ground energy `e(Ω) = inf E_Ω` is an infimum of
affine functions of `Ω`, hence concave. Comparing the minimizers at two frequencies shows that
the angular momentum of minimizers is nondecreasing in `Ω`, and that their lab-frame energy is
nondecreasing for `Ω ≥ 0`.

If `X` carries a time reversal `τ` (complex conjugation) with `E₀ ∘ τ = E₀` and `L ∘ τ = -L`,
then `e` is even and nonincreasing on `[0, ∞)`. The energetic critical frequency is

`Ω_c = inf { (E₀ φ - e(0)) / L φ : L φ > 0 }`,

the smallest energy cost per unit of angular momentum. It controls nucleation exactly:

* for `0 ≤ Ω ≤ Ω_c` the ground energy is not lowered, `e(Ω) = e(0)`;
* for `Ω > Ω_c` it is strictly lowered, and every minimizer carries `L > 0`;
* for `0 ≤ Ω < Ω_c` every minimizer is a non-rotating ground state (`L = 0`), so the
  uniqueness of the non-rotating ground state passes to the rotating problem (rigidity).

Every minimizer at `Ω` is a supergradient of `e` at `Ω` in the sense that
`e(Ω') ≤ e(Ω) - (Ω' - Ω) L ψ`. Hence one-sided bounds on the angular momentum gained at
`Ω_c` follow from the ground energy alone.

Finally, an isotropic harmonic trap of frequency `ω` admits the Kohn family obtained by
translating a ground state by `a` and boosting it by `v`; for a Galilean-invariant interaction
`E₀` increases by `(v² + ω² a²) / 2` and `L` by `a v` (per particle, `ħ = m = 1`). We record this
as a hypothesis (`KohnFamily`) and derive from it `Ω_c ≤ ω` and the unboundedness of `E_Ω` for
`|Ω| > ω` (centrifugal instability).

## ii. Key results

- `angularMomentum_mono` : the angular momentum of minimizers is nondecreasing in `Ω`.
- `labEnergy_mono` : the lab-frame energy of minimizers is nondecreasing on `Ω ≥ 0`.
- `groundEnergy_concave` : the ground energy is concave.
- `groundEnergy_le_sub` : a minimizer's angular momentum is a supergradient.
- `groundEnergy_eq_of_le_critical`, `groundEnergy_lt_of_critical_lt` : `Ω_c` is exactly the
  onset of the lowering of the ground energy.
- `angularMomentum_pos_of_critical_lt` : above `Ω_c` every minimizer rotates.
- `isMinimizer_zero_of_lt_critical` : below `Ω_c` every minimizer is a non-rotating ground state.
- `KohnFamily.critical_le` and `KohnFamily.not_bddBelow` : `Ω_c ≤ ω`, and instability for
  `|Ω| > ω`.

## iii. Table of contents

- A. Rotating energy and minimizers
- B. Ground energy
- C. Time reversal
- D. The critical frequency
- E. The Kohn family in a harmonic trap

## iv. References

- R. Seiringer, *Gross–Pitaevskii theory of the rotating Bose gas*, Comm. Math. Phys. 229
  (2002), 491–509. https://doi.org/10.1007/s00220-002-0695-2
- A. Aftalion, *Vortices in Bose–Einstein condensates*, Birkhäuser (2006), Chapter 1.
- A. L. Fetter, *Rotating trapped Bose–Einstein condensates*, Rev. Mod. Phys. 81 (2009), 647.
  https://doi.org/10.1103/RevModPhys.81.647
-/

@[expose] public noncomputable section

namespace ColdAtoms.RotatingVariational

variable {X : Type*} (E₀ L : X → ℝ)

/-! ## A. Rotating energy and minimizers -/

/-- The energy `E₀ - Ω L` in the frame rotating at angular velocity `Ω`. -/
def rotEnergy (Ω : ℝ) (ψ : X) : ℝ := E₀ ψ - Ω * L ψ

/-- `ψ` minimizes the rotating-frame energy at `Ω`. -/
def IsMinimizer (Ω : ℝ) (ψ : X) : Prop := ∀ φ, rotEnergy E₀ L Ω ψ ≤ rotEnergy E₀ L Ω φ

variable {E₀ L}

/-- Comparing two minimizers: `Ω₁ (L₂ - L₁) ≤ E₀ ψ₂ - E₀ ψ₁ ≤ Ω₂ (L₂ - L₁)`. -/
lemma IsMinimizer.sandwich {Ω₁ Ω₂ : ℝ} {ψ₁ ψ₂ : X} (h₁ : IsMinimizer E₀ L Ω₁ ψ₁)
    (h₂ : IsMinimizer E₀ L Ω₂ ψ₂) :
    Ω₁ * (L ψ₂ - L ψ₁) ≤ E₀ ψ₂ - E₀ ψ₁ ∧ E₀ ψ₂ - E₀ ψ₁ ≤ Ω₂ * (L ψ₂ - L ψ₁) := by
  have a := h₁ ψ₂
  have b := h₂ ψ₁
  simp only [rotEnergy] at a b
  constructor <;> linarith

/-- **Monotonicity of the angular momentum.** Faster stirring never produces minimizers with less
angular momentum. -/
lemma angularMomentum_mono {Ω₁ Ω₂ : ℝ} {ψ₁ ψ₂ : X} (h₁ : IsMinimizer E₀ L Ω₁ ψ₁)
    (h₂ : IsMinimizer E₀ L Ω₂ ψ₂) (hΩ : Ω₁ < Ω₂) : L ψ₁ ≤ L ψ₂ := by
  obtain ⟨a, b⟩ := h₁.sandwich h₂
  have : 0 ≤ (Ω₂ - Ω₁) * (L ψ₂ - L ψ₁) := by linarith
  have := nonneg_of_mul_nonneg_right (by linarith) (sub_pos.2 hΩ)
  nlinarith [(mul_nonneg_iff_of_pos_left (sub_pos.2 hΩ)).1 this]

/-- **Monotonicity of the lab-frame energy.** For `0 ≤ Ω₁ < Ω₂` the lab-frame energy of a
minimizer at `Ω₂` is at least that of a minimizer at `Ω₁`. -/
lemma labEnergy_mono {Ω₁ Ω₂ : ℝ} {ψ₁ ψ₂ : X} (h₁ : IsMinimizer E₀ L Ω₁ ψ₁)
    (h₂ : IsMinimizer E₀ L Ω₂ ψ₂) (h0 : 0 ≤ Ω₁) (hΩ : Ω₁ < Ω₂) : E₀ ψ₁ ≤ E₀ ψ₂ := by
  have hL := angularMomentum_mono h₁ h₂ hΩ
  obtain ⟨a, -⟩ := h₁.sandwich h₂
  nlinarith [mul_nonneg h0 (sub_nonneg.2 hL)]

/-! ## B. Ground energy -/

variable (E₀ L)

/-- The ground energy `e(Ω) = inf_ψ (E₀ ψ - Ω L ψ)`. -/
def groundEnergy (Ω : ℝ) : ℝ := ⨅ ψ, rotEnergy E₀ L Ω ψ

variable {E₀ L}

lemma groundEnergy_le (Ω : ℝ) (hb : BddBelow (Set.range (rotEnergy E₀ L Ω))) (ψ : X) :
    groundEnergy E₀ L Ω ≤ rotEnergy E₀ L Ω ψ :=
  ciInf_le hb ψ

lemma le_groundEnergy [Nonempty X] {Ω c : ℝ} (h : ∀ ψ, c ≤ rotEnergy E₀ L Ω ψ) :
    c ≤ groundEnergy E₀ L Ω :=
  le_ciInf h

lemma IsMinimizer.groundEnergy_eq {Ω : ℝ} {ψ : X} (h : IsMinimizer E₀ L Ω ψ) :
    groundEnergy E₀ L Ω = rotEnergy E₀ L Ω ψ :=
  le_antisymm (ciInf_le ⟨_, Set.forall_mem_range.2 h⟩ ψ) (le_ciInf h)

/-- **Supergradient.** If `ψ` minimizes at `Ω`, then `e(Ω') ≤ e(Ω) - (Ω' - Ω) L ψ`. -/
lemma groundEnergy_le_sub {Ω : ℝ} {ψ : X} (h : IsMinimizer E₀ L Ω ψ) (Ω' : ℝ)
    (hb : BddBelow (Set.range (rotEnergy E₀ L Ω'))) :
    groundEnergy E₀ L Ω' ≤ groundEnergy E₀ L Ω - (Ω' - Ω) * L ψ := by
  rw [h.groundEnergy_eq]
  refine (groundEnergy_le Ω' hb ψ).trans (le_of_eq ?_)
  simp only [rotEnergy]; ring

/-- **Concavity.** On a convex set of frequencies where `E_Ω` is bounded below, the ground
energy is concave. -/
lemma groundEnergy_concave [Nonempty X] {S : Set ℝ} (hS : Convex ℝ S)
    (hb : ∀ Ω ∈ S, BddBelow (Set.range (rotEnergy E₀ L Ω))) :
    ConcaveOn ℝ S (groundEnergy E₀ L) := by
  refine ⟨hS, fun Ω₁ h₁ Ω₂ h₂ a b ha hb' hab => ?_⟩
  simp only [smul_eq_mul]
  refine le_ciInf fun ψ => ?_
  have e₁ := groundEnergy_le Ω₁ (hb Ω₁ h₁) ψ
  have e₂ := groundEnergy_le Ω₂ (hb Ω₂ h₂) ψ
  have : rotEnergy E₀ L (a * Ω₁ + b * Ω₂) ψ =
      a * rotEnergy E₀ L Ω₁ ψ + b * rotEnergy E₀ L Ω₂ ψ := by
    simp only [rotEnergy]
    linear_combination (-(E₀ ψ)) * hab
  rw [this]
  exact add_le_add (mul_le_mul_of_nonneg_left e₁ ha) (mul_le_mul_of_nonneg_left e₂ hb')

/-! ## C. Time reversal -/

/-- A time reversal on the states: an involution (complex conjugation) that preserves the lab
energy and reverses the angular momentum. -/
structure TimeReversal (E₀ L : X → ℝ) where
  /-- The reversal map. -/
  τ : X → X
  energy : ∀ ψ, E₀ (τ ψ) = E₀ ψ
  angularMomentum : ∀ ψ, L (τ ψ) = -L ψ

namespace TimeReversal

variable (T : TimeReversal E₀ L)

lemma rotEnergy_neg (Ω : ℝ) (ψ : X) : rotEnergy E₀ L (-Ω) (T.τ ψ) = rotEnergy E₀ L Ω ψ := by
  simp only [rotEnergy, T.energy, T.angularMomentum]; ring

/-- Below every state at `Ω ≥ 0` lies a state of nonnegative angular momentum with no larger
rotating energy. -/
lemma exists_nonneg (Ω : ℝ) (hΩ : 0 ≤ Ω) (ψ : X) :
    ∃ φ, 0 ≤ L φ ∧ rotEnergy E₀ L Ω φ ≤ E₀ ψ ∧ E₀ φ = E₀ ψ := by
  rcases le_total 0 (L ψ) with h | h
  · exact ⟨ψ, h, by simp only [rotEnergy]; nlinarith, rfl⟩
  · refine ⟨T.τ ψ, by rw [T.angularMomentum]; linarith, ?_, T.energy ψ⟩
    simp only [rotEnergy, T.energy, T.angularMomentum]; nlinarith

/-- With a time reversal, stirring at `Ω ≥ 0` never raises the ground energy. -/
lemma groundEnergy_le_zero [Nonempty X] {Ω : ℝ} (hΩ : 0 ≤ Ω)
    (hb : BddBelow (Set.range (rotEnergy E₀ L Ω))) :
    groundEnergy E₀ L Ω ≤ groundEnergy E₀ L 0 := by
  refine le_ciInf fun ψ => ?_
  obtain ⟨φ, -, hφ, -⟩ := T.exists_nonneg Ω hΩ ψ
  refine (groundEnergy_le Ω hb φ).trans (hφ.trans (le_of_eq ?_))
  simp [rotEnergy]

end TimeReversal

/-! ## D. The critical frequency -/

variable (E₀ L)

/-- The energetic critical frequency `Ω_c = inf {(E₀ φ - e(0)) / L φ : L φ > 0}`, the least
lab-frame energy cost per unit of angular momentum. -/
def criticalFrequency : ℝ :=
  ⨅ φ : {φ : X // 0 < L φ}, (E₀ φ - groundEnergy E₀ L 0) / L φ

variable {E₀ L}

/-- Hypotheses for the critical frequency: `E₀` is bounded below. -/
lemma rotEnergy_zero (ψ : X) : rotEnergy E₀ L 0 ψ = E₀ ψ := by simp [rotEnergy]

lemma groundEnergy_zero_le (hb : BddBelow (Set.range E₀)) (ψ : X) :
    groundEnergy E₀ L 0 ≤ E₀ ψ := by
  have : rotEnergy E₀ L 0 = E₀ := funext rotEnergy_zero
  have := groundEnergy_le (E₀ := E₀) (L := L) 0 (by rwa [this]) ψ
  rwa [rotEnergy_zero] at this

lemma bddBelow_ratio (hb : BddBelow (Set.range E₀)) :
    BddBelow (Set.range fun φ : {φ : X // 0 < L φ} => (E₀ φ - groundEnergy E₀ L 0) / L φ) :=
  ⟨0, Set.forall_mem_range.2 fun φ =>
    div_nonneg (sub_nonneg.2 (groundEnergy_zero_le hb φ)) φ.2.le⟩

/-- **Trial-state bound.** Any state with positive angular momentum bounds `Ω_c` from above. -/
lemma criticalFrequency_le (hb : BddBelow (Set.range E₀)) {φ : X} (hφ : 0 < L φ) :
    criticalFrequency E₀ L ≤ (E₀ φ - groundEnergy E₀ L 0) / L φ :=
  ciInf_le (bddBelow_ratio hb) ⟨φ, hφ⟩

lemma le_criticalFrequency (hb : BddBelow (Set.range E₀)) {φ : X} (hφ : 0 < L φ) :
    criticalFrequency E₀ L * L φ ≤ E₀ φ - groundEnergy E₀ L 0 :=
  (le_div_iff₀ hφ).1 (criticalFrequency_le hb hφ)

lemma criticalFrequency_nonneg (hb : BddBelow (Set.range E₀)) [Nonempty {φ : X // 0 < L φ}] :
    0 ≤ criticalFrequency E₀ L :=
  le_ciInf fun φ => div_nonneg (sub_nonneg.2 (groundEnergy_zero_le hb φ)) φ.2.le

/-- Below `Ω_c` the rotating energy of every state is at least the non-rotating ground energy. -/
lemma groundEnergy_zero_le_rotEnergy (hb : BddBelow (Set.range E₀)) {Ω : ℝ} (h0 : 0 ≤ Ω)
    (hc : Ω ≤ criticalFrequency E₀ L) (ψ : X) :
    groundEnergy E₀ L 0 ≤ rotEnergy E₀ L Ω ψ := by
  have e := groundEnergy_zero_le (L := L) hb ψ
  simp only [rotEnergy]
  rcases le_or_gt (L ψ) 0 with hL | hL
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos h0 hL]
  · have := le_criticalFrequency hb hL
    nlinarith [mul_le_mul_of_nonneg_right hc hL.le]

/-- **No lowering below `Ω_c`.** For `0 ≤ Ω ≤ Ω_c`, stirring leaves the ground energy unchanged. -/
lemma groundEnergy_eq_of_le_critical [Nonempty X] (T : TimeReversal E₀ L)
    (hb : BddBelow (Set.range E₀)) {Ω : ℝ} (h0 : 0 ≤ Ω) (hc : Ω ≤ criticalFrequency E₀ L) :
    groundEnergy E₀ L Ω = groundEnergy E₀ L 0 :=
  le_antisymm
    (T.groundEnergy_le_zero h0 ⟨_, Set.forall_mem_range.2
      (groundEnergy_zero_le_rotEnergy hb h0 hc)⟩)
    (le_ciInf (groundEnergy_zero_le_rotEnergy hb h0 hc))

/-- Above `Ω_c` some state has rotating energy strictly below the non-rotating ground energy. -/
lemma exists_rotEnergy_lt (hb : BddBelow (Set.range E₀)) [Nonempty {φ : X // 0 < L φ}]
    {Ω : ℝ} (hc : criticalFrequency E₀ L < Ω) :
    ∃ φ, 0 < L φ ∧ rotEnergy E₀ L Ω φ < groundEnergy E₀ L 0 := by
  obtain ⟨⟨φ, hφ⟩, h⟩ := exists_lt_of_ciInf_lt hc
  refine ⟨φ, hφ, ?_⟩
  have := (div_lt_iff₀ hφ).1 h
  simp only [rotEnergy]; linarith

/-- **Lowering above `Ω_c`.** For `Ω > Ω_c` the ground energy drops strictly. -/
lemma groundEnergy_lt_of_critical_lt (hb : BddBelow (Set.range E₀))
    [Nonempty {φ : X // 0 < L φ}] {Ω : ℝ} (hc : criticalFrequency E₀ L < Ω)
    (hbΩ : BddBelow (Set.range (rotEnergy E₀ L Ω))) :
    groundEnergy E₀ L Ω < groundEnergy E₀ L 0 := by
  obtain ⟨φ, -, hφ⟩ := exists_rotEnergy_lt hb hc
  exact (groundEnergy_le Ω hbΩ φ).trans_lt hφ

/-- **Nucleation above `Ω_c`.** For `Ω > Ω_c` every minimizer carries positive angular momentum,
and its lab-frame energy exceeds the non-rotating ground energy. -/
lemma angularMomentum_pos_of_critical_lt (hb : BddBelow (Set.range E₀))
    [Nonempty {φ : X // 0 < L φ}] {Ω : ℝ} (hc : criticalFrequency E₀ L < Ω) {ψ : X}
    (hψ : IsMinimizer E₀ L Ω ψ) : 0 < L ψ ∧ groundEnergy E₀ L 0 < E₀ ψ := by
  obtain ⟨φ, -, hφ⟩ := exists_rotEnergy_lt hb hc
  have h1 := hψ φ
  have h2 := groundEnergy_zero_le (L := L) hb ψ
  have hΩ : 0 < Ω := (criticalFrequency_nonneg hb).trans_lt hc
  simp only [rotEnergy] at h1 hφ
  have hL : 0 < Ω * L ψ := by linarith
  exact ⟨pos_of_mul_pos_right hL hΩ.le, by linarith⟩

/-- **Rigidity below `Ω_c`.** For `0 ≤ Ω < Ω_c` every minimizer of the rotating energy has zero
angular momentum and is a non-rotating ground state. -/
lemma isMinimizer_zero_of_lt_critical [Nonempty X] (T : TimeReversal E₀ L)
    (hb : BddBelow (Set.range E₀)) {Ω : ℝ} (h0 : 0 ≤ Ω) (hc : Ω < criticalFrequency E₀ L)
    {ψ : X} (hψ : IsMinimizer E₀ L Ω ψ) : L ψ = 0 ∧ IsMinimizer E₀ L 0 ψ := by
  have he := hψ.groundEnergy_eq
  rw [groundEnergy_eq_of_le_critical T hb h0 hc.le] at he
  have e0 := groundEnergy_zero_le (L := L) hb ψ
  have hL : L ψ = 0 := by
    rcases lt_trichotomy (L ψ) 0 with hL | hL | hL
    · -- the reversed state has positive angular momentum and the same lab energy
      have hτ : 0 < L (T.τ ψ) := by rw [T.angularMomentum]; linarith
      have := le_criticalFrequency hb hτ
      rw [T.energy, T.angularMomentum] at this
      simp only [rotEnergy] at he
      have : 0 ≤ E₀ ψ - groundEnergy E₀ L 0 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hc.le (by linarith : (0 : ℝ) ≤ -L ψ),
        mul_nonneg h0 (by linarith : (0 : ℝ) ≤ -L ψ)]
    · exact hL
    · have := le_criticalFrequency hb hL
      simp only [rotEnergy] at he
      nlinarith [mul_lt_mul_of_pos_right hc hL]
  refine ⟨hL, fun φ => ?_⟩
  rw [rotEnergy_zero, rotEnergy_zero]
  have : E₀ ψ = groundEnergy E₀ L 0 := by simp only [rotEnergy, hL] at he; linarith
  rw [this]
  exact groundEnergy_zero_le hb φ

/-! ## E. The Kohn family in a harmonic trap -/

/-- The translated and boosted copies `e^{i v·x} ψ₀(x - a)` of a ground state `ψ₀` in an
isotropic harmonic trap of frequency `ω` (per particle, `ħ = m = 1`). For a Galilean-invariant
interaction and a ground state with vanishing centre of mass and momentum, translating by `a`
and boosting perpendicularly by `v` raises the lab energy by `(v² + ω² a²) / 2` and the angular
momentum by `a v`. -/
structure KohnFamily (E₀ L : X → ℝ) (ω : ℝ) (ψ₀ : X) where
  /-- The translated and boosted state. -/
  shift : ℝ → ℝ → X
  energy : ∀ a v, E₀ (shift a v) = E₀ ψ₀ + (v ^ 2 + ω ^ 2 * a ^ 2) / 2
  angularMomentum : ∀ a v, L (shift a v) = L ψ₀ + a * v

namespace KohnFamily

variable {ω : ℝ} {ψ₀ : X} (K : KohnFamily E₀ L ω ψ₀)
include K

lemma rotEnergy_shift (Ω a v : ℝ) :
    rotEnergy E₀ L Ω (K.shift a v) =
      rotEnergy E₀ L Ω ψ₀ + ((v - Ω * a) ^ 2 + (ω ^ 2 - Ω ^ 2) * a ^ 2) / 2 := by
  simp only [rotEnergy, K.energy, K.angularMomentum]; ring

/-- **Kohn bound.** If the non-rotating ground state has no angular momentum, a harmonic trap of
frequency `ω > 0` nucleates angular momentum no later than at `Ω = ω`: `Ω_c ≤ ω`. -/
lemma critical_le (hb : BddBelow (Set.range E₀)) (hω : 0 < ω)
    (h₀ : IsMinimizer E₀ L 0 ψ₀) (hL : L ψ₀ = 0) : criticalFrequency E₀ L ≤ ω := by
  have hφ : 0 < L (K.shift 1 ω) := by rw [K.angularMomentum, hL]; linarith
  refine (criticalFrequency_le hb hφ).trans (le_of_eq ?_)
  have : groundEnergy E₀ L 0 = E₀ ψ₀ := by rw [h₀.groundEnergy_eq, rotEnergy_zero]
  rw [K.energy, K.angularMomentum, hL, this]
  field_simp
  ring

/-- **Centrifugal instability.** For `|Ω| > |ω|` the rotating energy is unbounded below: no
equilibrium exists in the rotating frame. -/
lemma not_bddBelow {Ω : ℝ} (hΩ : ω ^ 2 < Ω ^ 2) :
    ¬ BddBelow (Set.range (rotEnergy E₀ L Ω)) := by
  rintro ⟨M, hM⟩
  set c := (Ω ^ 2 - ω ^ 2) / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  obtain ⟨a, ha⟩ := exists_gt ((rotEnergy E₀ L Ω ψ₀ - M + 1) / c)
  have h := hM (Set.mem_range_self (K.shift a (Ω * a)))
  rw [K.rotEnergy_shift] at h
  have ha' : rotEnergy E₀ L Ω ψ₀ - M + 1 < c * a := by rwa [div_lt_iff₀' hc0] at ha
  have hsq : a ≤ a ^ 2 + 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2)]
  nlinarith [mul_le_mul_of_nonneg_left hsq hc0.le]

end KohnFamily

end ColdAtoms.RotatingVariational
