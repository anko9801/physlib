/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.RotatingEnergyDensity
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The virial theorem for rotating Gross–Pitaevskii minimizers

Every minimizer of the rotating Gross–Pitaevskii energy in a two-dimensional harmonic trap
satisfies `E_kin + E_int = E_trap`, whatever the rotation frequency.

## i. Overview

Dilating a state, `ψ_s(x) = s ψ(s x)` with `s > 0`, keeps it normalized and acts on the parts
of the energy in a simple way: in two dimensions the kinetic and the contact interaction
energies scale as `s²`, the trap energy as `s⁻²`, and the angular momentum `⟨L_z⟩` is invariant,
because `L_z` commutes with dilations. We prove these scaling laws for the concrete functional of
`RotatingEnergyDensity` by the change of variables `p ↦ s • p` on the plane.

Along the dilations of a minimizer the rotating energy
`s² (E_kin + E_int) + s⁻² E_trap - Ω L` is minimal at `s = 1`, so its derivative there vanishes:
`E_kin + E_int = E_trap`. The rotation drops out exactly because `L` is scale invariant. As
consequences, a minimizer has `e(Ω) = 2 E_trap - Ω L`, and for a repulsive gas the kinetic and
interaction energies are each at most the trap energy.

Seiringer's symmetry-breaking theorem is recorded as a precise statement.

## ii. Key results

- `State.scale` : the dilated state, with `State.kinetic_scale`, `State.trap_scale`,
  `State.interaction_scale` and `State.angularMomentum_scale`.
- `State.rotEnergy_scale` : the rotating energy along the dilations.
- `State.virial` : `E_kin + E_int = E_trap` for every minimizer.
- `State.groundEnergy_eq_virial` : `e(Ω) = 2 E_trap - Ω L` at a minimizer.
- `SymmetryBreaking` : the statement of Seiringer's theorem.

## iii. Table of contents

- A. Change of variables on the plane
- B. Dilations
- C. The virial theorem
- D. Symmetry breaking

## iv. References

- R. Seiringer, *Gross–Pitaevskii theory of the rotating Bose gas*, Comm. Math. Phys. 229
  (2002), 491–509, Theorem 4 and Corollary 1. https://doi.org/10.1007/s00220-002-0695-2
- L. P. Pitaevskii and A. Rosch, *Breathing modes and hidden symmetry of trapped atoms in two
  dimensions*, Phys. Rev. A 55 (1997), R853. https://doi.org/10.1103/PhysRevA.55.R853
-/

@[expose] public noncomputable section

namespace ColdAtoms.RotatingEnergyDensity

open Complex MeasureTheory ComplexConjugate

/-! ## A. Change of variables on the plane -/

/-- Lebesgue measure on the plane is an additive Haar measure. -/
instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- Dilating the argument of a function on the plane divides its integral by `s²`. -/
lemma integral_comp_smul_plane (f : ℝ × ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ p, f (s • p) = (s ^ 2)⁻¹ * ∫ p, f p := by
  rw [Measure.integral_comp_smul, smul_eq_mul]
  congr 1
  simp [Module.finrank_prod, abs_of_pos hs]

/-! ## B. Dilations -/

namespace State

variable (S : State) {s : ℝ}

/-- The dilated state `ψ_s(p) = s ψ(s p)`. -/
def scale (S : State) (s : ℝ) (hs : 0 < s) : State where
  ψ p := (s : ℂ) * S.ψ (s • p)
  ψx p := (s : ℂ) ^ 2 * S.ψx (s • p)
  ψy p := (s : ℂ) ^ 2 * S.ψy (s • p)
  hasDerivAt_x p := by
    have h : HasDerivAt (fun x => S.ψ (x, s * p.2)) (S.ψx (s • p)) (s * p.1) :=
      S.hasDerivAt_x (s • p)
    have hu : HasDerivAt (fun x : ℝ => s * x) s p.1 := by
      simpa using (hasDerivAt_id p.1).const_mul s
    convert (h.scomp p.1 hu).const_mul (s : ℂ) using 1
    all_goals first | rfl | (rw [Complex.real_smul]; ring)
  hasDerivAt_y p := by
    have h : HasDerivAt (fun y => S.ψ (s * p.1, y)) (S.ψy (s • p)) (s * p.2) :=
      S.hasDerivAt_y (s • p)
    have hu : HasDerivAt (fun y : ℝ => s * y) s p.2 := by
      simpa using (hasDerivAt_id p.2).const_mul s
    convert (h.scomp p.2 hu).const_mul (s : ℂ) using 1
    all_goals first | rfl | (rw [Complex.real_smul]; ring)
  normalized := by
    have := integral_comp_smul_plane (fun p => normSq (S.ψ p)) hs
    beta_reduce at this
    simp only [map_mul, normSq_ofReal, integral_const_mul]
    rw [this, S.normalized]
    field_simp
  integrable_kinetic := by
    refine ((S.integrable_kinetic.comp_smul hs.ne').const_mul (s ^ 4)).congr
      (Filter.Eventually.of_forall fun p => ?_)
    simp only [kineticDensity, map_mul, map_pow, normSq_ofReal]
    ring
  integrable_normSq_sq := by
    refine ((S.integrable_normSq_sq.comp_smul hs.ne').const_mul (s ^ 4)).congr
      (Filter.Eventually.of_forall fun p => ?_)
    simp only [map_mul, normSq_ofReal]
    ring
  integrable_trap := by
    refine (S.integrable_trap.comp_smul hs.ne').congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [map_mul, normSq_ofReal, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  integrable_angular := by
    refine ((S.integrable_angular.comp_smul hs.ne').const_mul (s ^ 2)).congr
      (Filter.Eventually.of_forall fun p => ?_)
    simp only [angularDensity, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul, conj_ofReal,
      mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im, neg_re, neg_im, conj_re,
      conj_im, sq]
    ring

variable (hs : 0 < s)
include hs

lemma kinetic_scale : (S.scale s hs).kinetic = s ^ 2 * S.kinetic := by
  have := integral_comp_smul_plane (fun p => kineticDensity (S.ψx p) (S.ψy p)) hs
  beta_reduce at this
  have e : (S.scale s hs).kinetic = s ^ 4 * ∫ p, kineticDensity (S.ψx (s • p)) (S.ψy (s • p)) := by
    rw [kinetic, ← integral_const_mul]
    congr 1; ext p
    simp only [scale, kineticDensity, map_mul, map_pow, normSq_ofReal]
    ring
  rw [e, this, kinetic]
  field_simp

lemma trap_scale (ω : ℝ) : (S.scale s hs).trap ω = (s ^ 2)⁻¹ * S.trap ω := by
  have := integral_comp_smul_plane (fun p => trapDensity ω p.1 p.2 (S.ψ p)) hs
  beta_reduce at this
  rw [trap, trap, ← this]
  congr 1; ext p
  simp only [scale, trapDensity, map_mul, normSq_ofReal, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

lemma interaction_scale (g : ℝ) : (S.scale s hs).interaction g = s ^ 2 * S.interaction g := by
  have := integral_comp_smul_plane (fun p => interactionDensity g (S.ψ p)) hs
  beta_reduce at this
  have e : (S.scale s hs).interaction g = s ^ 4 * ∫ p, interactionDensity g (S.ψ (s • p)) := by
    rw [interaction, ← integral_const_mul]
    congr 1; ext p
    simp only [scale, interactionDensity, map_mul, normSq_ofReal]
    ring
  rw [e, this, interaction]
  field_simp

/-- **Dilation invariance of `⟨L_z⟩`.** -/
lemma angularMomentum_scale : (S.scale s hs).angularMomentum = S.angularMomentum := by
  have := integral_comp_smul_plane
    (fun p => angularDensity p.1 p.2 (S.ψ p) (S.ψx p) (S.ψy p)) hs
  beta_reduce at this
  have e : (S.scale s hs).angularMomentum =
      s ^ 2 * ∫ p, angularDensity (s • p).1 (s • p).2 (S.ψ (s • p)) (S.ψx (s • p))
        (S.ψy (s • p)) := by
    rw [angularMomentum, ← integral_const_mul]
    congr 1; ext p
    simp only [scale, angularDensity, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul,
      conj_ofReal, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im, neg_re,
      neg_im, conj_re, conj_im, sq]
    ring
  rw [e, this, angularMomentum]
  field_simp

/-- The rotating energy along the dilations of a state. -/
lemma rotEnergy_scale (ω g Ω : ℝ) :
    (S.scale s hs).energy ω g - Ω * (S.scale s hs).angularMomentum =
      s ^ 2 * (S.kinetic + S.interaction g) + (s ^ 2)⁻¹ * S.trap ω - Ω * S.angularMomentum := by
  rw [energy_eq, kinetic_scale S hs, trap_scale S hs, interaction_scale S hs,
    angularMomentum_scale S hs]
  ring

omit hs

/-! ## C. The virial theorem -/

/-- **Virial theorem.** Every minimizer of the rotating energy, at any `Ω`, satisfies
`E_kin + E_int = E_trap`. -/
theorem virial {ω g Ω : ℝ}
    (hS : RotatingVariational.IsMinimizer (fun S : State => S.energy ω g)
      (fun S => S.angularMomentum) Ω S) :
    S.kinetic + S.interaction g = S.trap ω := by
  set A := S.kinetic + S.interaction g
  set T := S.trap ω
  let f : ℝ → ℝ := fun s => s ^ 2 * A + (s ^ 2)⁻¹ * T - Ω * S.angularMomentum
  have hmin : IsLocalMin f 1 := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with s (hs : 0 < s)
    have h := hS (S.scale s hs)
    simp only [RotatingVariational.rotEnergy] at h
    rw [rotEnergy_scale S hs, energy_eq] at h
    simp only [f]
    linarith
  have hd : HasDerivAt f (2 * A - 2 * T) 1 := by
    have h1 := ((hasDerivAt_pow 2 (1 : ℝ)).mul_const A).add
      (((hasDerivAt_pow 2 (1 : ℝ)).inv (by norm_num)).mul_const T)
    convert h1.sub_const (Ω * S.angularMomentum) using 1
    norm_num
    ring
  have := hmin.hasDerivAt_eq_zero hd
  linarith

/-- At a minimizer the ground energy is `2 E_trap - Ω L`. -/
lemma groundEnergy_eq_virial {ω g Ω : ℝ}
    (hS : RotatingVariational.IsMinimizer (fun S : State => S.energy ω g)
      (fun S => S.angularMomentum) Ω S) :
    RotatingVariational.groundEnergy (fun S : State => S.energy ω g)
      (fun S => S.angularMomentum) Ω = 2 * S.trap ω - Ω * S.angularMomentum := by
  rw [hS.groundEnergy_eq]
  simp only [RotatingVariational.rotEnergy]
  rw [energy_eq, ← S.virial hS]
  ring

lemma interaction_nonneg {g : ℝ} (hg : 0 ≤ g) : 0 ≤ S.interaction g :=
  integral_nonneg fun p => by unfold interactionDensity; positivity

lemma kinetic_nonneg : 0 ≤ S.kinetic :=
  integral_nonneg fun _ => div_nonneg (add_nonneg (normSq_nonneg _) (normSq_nonneg _)) zero_le_two

/-- For a repulsive gas a minimizer has kinetic and interaction energy each at most its trap
energy, and `ω |L| ≤ 2 E_trap`. -/
lemma le_trap_of_isMinimizer {ω g Ω : ℝ} (hω : 0 ≤ ω) (hg : 0 ≤ g)
    (hS : RotatingVariational.IsMinimizer (fun S : State => S.energy ω g)
      (fun S => S.angularMomentum) Ω S) :
    S.kinetic ≤ S.trap ω ∧ S.interaction g ≤ S.trap ω ∧
      ω * |S.angularMomentum| ≤ 2 * S.trap ω := by
  have hv := S.virial hS
  have hk := S.kinetic_nonneg
  have hi := S.interaction_nonneg hg
  have hL := S.abs_angularMomentum_le hω
  refine ⟨by linarith, by linarith, by linarith⟩

end State

/-! ## D. Symmetry breaking -/

/-- The density `|ψ|²` of a state is radial. -/
def State.IsRadial (S : State) : Prop :=
  ∀ p q : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = q.1 ^ 2 + q.2 ^ 2 → normSq (S.ψ p) = normSq (S.ψ q)

/-- **Symmetry breaking (Seiringer).** For every `0 < Ω < ω` there is a coupling beyond which
no minimizer of the rotating energy has a radial density; in particular minimizers are then not
unique, since rotating a minimizer gives another one. Proved by Seiringer (2002, Theorem 4 and
Corollary 1) through the instability of all vortices of large winding number; not formalized
here. -/
def SymmetryBreaking : Prop :=
  ∀ ω Ω : ℝ, 0 < Ω → Ω < ω → ∃ g₀ : ℝ, ∀ g ≥ g₀, ∀ S : State,
    RotatingVariational.IsMinimizer (fun S : State => S.energy ω g)
      (fun S => S.angularMomentum) Ω S → ¬ S.IsRadial

end ColdAtoms.RotatingEnergyDensity
