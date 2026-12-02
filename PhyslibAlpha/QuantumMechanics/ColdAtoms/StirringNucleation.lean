/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.MagneticStirring
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Vortex nucleation in a magnetically stirred condensate

Vortices enter through surface instabilities of the stirred cloud; their timing and number
follow from a few exact relations.

## i. Overview

With the tilting part of the dipolar kernel included, the stationary density is a general
quadratic form even in `y` and the flow is `α x y + β y z`. Continuity gives two linear
conditions; without tilt they reduce to the irrotational quadrupole flow. The angular momentum
of that flow, spread over vortices each carrying on average `2/7` quanta per atom, bounds the
number of vortices that enter.

The Thomas–Fermi ellipsoid with a linear velocity field evolves exactly by
`Ṡ = -(B S + S B)`. Near resonance the deformation obeys a swept cubic oscillator; rescaling it
to the standard form of autoresonance gives a capture threshold on the sweep rate that scales as
the `4/3` power of the drive.

Nucleation is controlled by a dynamical instability whose growth rate rises as a square root
above the onset frequency. Sweeping the rotation at a constant rate then delays the observed
critical frequency by a `2/3` power of the sweep rate. With dissipation, vortices can also
enter above the Landau frequency of the surface, set by a universal boundary layer at the cloud
edge; dipoles enter only through the edge gradient.

The onset frequency, the growth-rate constant, the seed amplification, the autoresonance
threshold `μ_c` and the boundary-layer constant `ν` are numerical inputs.

## ii. Key results

- `advection_eq_zero_iff` and `bernoulli_kinetic` give the stationary equations with tilt.
- `vortex_average` and `vortex_number` estimate the number of nucleated vortices.
- `seed_amplification` estimates the amplification needed from the seed.
- `continuity_shape` gives the exact Thomas–Fermi shape evolution `Ṡ = -(B S + S B)`.
- `autoresonance_parameter` and `capture_iff` give the capture threshold of a sweep.
- `integral_sqrt_growth` and `criticalFrequency_spec` give the `2/3` law of the delayed onset.
- `landau_eq`, `landau_contact` and `edgeGradient_eq` give the Landau frequency at the surface.

## iii. Table of contents

- A. Tilted stationary states and the vortex budget
- B. Thomas–Fermi evolution and autoresonant capture
- C. Delayed onset under a sweep
- D. Landau criterion at the surface

## iv. References

- A. Recati, F. Zambelli and S. Stringari, *Overcritical rotation of a trapped Bose–Einstein
  condensate*. https://doi.org/10.1103/PhysRevLett.86.377
- S. Sinha and Y. Castin, *Dynamic instability of a rotating Bose–Einstein condensate*.
  https://doi.org/10.1103/PhysRevLett.87.190402
- L. Klaus et al., *Observation of vortices and vortex stripes in a dipolar condensate*.
  https://doi.org/10.1038/s41567-022-01793-8
-/

@[expose] public noncomputable section

namespace ColdAtoms.StirringNucleation

open Real MeasureTheory intervalIntegral

/-! ## A. Tilted stationary states and the vortex budget -/

/-- Advection of the gradient of the density `n₀₀ (1 - rᵀ S r)` by the co-rotating flow
`v_c = ((α + Ω) y, (α - Ω) x + β z, β y)` of the potential `χ = α x y + β y z`. -/
def advection (Sxx Syy Szz Sxz α β Ω x y z : ℝ) : ℝ :=
  (α + Ω) * y * (Sxx * x + Sxz * z) + ((α - Ω) * x + β * z) * (Syy * y) +
    β * y * (Sxz * x + Szz * z)

lemma advection_eq (Sxx Syy Szz Sxz α β Ω x y z : ℝ) :
    advection Sxx Syy Szz Sxz α β Ω x y z =
      x * y * ((α + Ω) * Sxx + (α - Ω) * Syy + β * Sxz) +
        y * z * ((α + Ω) * Sxz + β * (Syy + Szz)) := by
  rw [advection]; ring

/-- **Continuity.** The tilted density is stationary in the co-rotating frame exactly when the
`x y` and `y z` coefficients of the advection vanish. -/
lemma advection_eq_zero_iff (Sxx Syy Szz Sxz α β Ω : ℝ) :
    (∀ x y z, advection Sxx Syy Szz Sxz α β Ω x y z = 0) ↔
      (α + Ω) * Sxx + (α - Ω) * Syy + β * Sxz = 0 ∧ (α + Ω) * Sxz + β * (Syy + Szz) = 0 := by
  constructor
  · intro h
    have h1 := h 1 1 0
    have h2 := h 0 1 1
    simp only [advection_eq] at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ x y z
    rw [advection_eq, h1, h2]
    ring

/-- Without tilt the flow is the irrotational quadrupole flow with
`α = Ω (R_x² - R_y²) / (R_x² + R_y²)`. -/
lemma untilted_flow {Rx Ry Rz α β Ω : ℝ} (hx : Rx ≠ 0) (hy : Ry ≠ 0) (hz : Rz ≠ 0)
    (h : ∀ x y z, advection (1 / Rx ^ 2) (1 / Ry ^ 2) (1 / Rz ^ 2) 0 α β Ω x y z = 0) :
    β = 0 ∧ α = Ω * (Rx ^ 2 - Ry ^ 2) / (Rx ^ 2 + Ry ^ 2) := by
  obtain ⟨h1, h2⟩ := (advection_eq_zero_iff _ _ _ _ _ _ _).1 h
  have hpos : 0 < 1 / Ry ^ 2 + 1 / Rz ^ 2 := by positivity
  have hβ : β = 0 := by
    have : β * (1 / Ry ^ 2 + 1 / Rz ^ 2) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  refine ⟨hβ, ?_⟩
  subst hβ
  have hs : Rx ^ 2 + Ry ^ 2 ≠ 0 := by positivity
  field_simp at h1 ⊢
  linarith

/-- The kinetic part `|v|² / 2 - (Ω × r) · v` of the co-rotating Bernoulli equation for the
potential `χ = α x y + β y z`, by quadratic coefficient. -/
lemma bernoulli_kinetic (α β Ω x y z : ℝ) :
    ((α * y) ^ 2 + (α * x + β * z) ^ 2 + (β * y) ^ 2) / 2 -
        ((-Ω * y) * (α * y) + (Ω * x) * (α * x + β * z)) =
      x ^ 2 * (α ^ 2 / 2 - Ω * α) + y ^ 2 * ((α ^ 2 + β ^ 2) / 2 + Ω * α) +
        z ^ 2 * (β ^ 2 / 2) + x * z * (α * β - Ω * β) := by
  ring

/-- Angular momentum per atom, in units of `m`, of the untilted quadrupole flow, from the
Thomas–Fermi moments `⟨x²⟩ = R_x² / 7`, `⟨y²⟩ = R_y² / 7`. -/
lemma flow_angularMomentum {Rx Ry : ℝ} (h : Rx ^ 2 + Ry ^ 2 ≠ 0) (Ω : ℝ) :
    Ω * (Rx ^ 2 - Ry ^ 2) / (Rx ^ 2 + Ry ^ 2) * (Rx ^ 2 / 7 - Ry ^ 2 / 7) =
      Ω / 7 * (Rx ^ 2 - Ry ^ 2) ^ 2 / (Rx ^ 2 + Ry ^ 2) := by
  field_simp

/-- A vortex at radius `r` in a Thomas–Fermi cloud carries `(1 - r² / R²)^{5/2}` quanta per atom;
averaged over a uniform areal distribution this is `2 / 7`. -/
lemma vortex_average : ∫ u in (0 : ℝ)..1, (1 - u) ^ (5 / 2 : ℝ) = 2 / 7 := by
  have h := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (5 / 2 : ℝ))
    (a := 0) (b := 1) 1
  simp only [sub_zero, sub_self] at h
  rw [h, intervalIntegral.integral_symm, integral_rpow (Or.inl (by norm_num))]
  norm_num

/-- **Vortex number.** If the angular momentum `L` per atom present at the instability, in units
of `ħ`, is carried by `N_v` uniformly spread vortices, then `N_v = (7/2) L`. -/
lemma vortex_number {L Nv : ℝ} (h : L = 2 / 7 * Nv) : Nv = 7 / 2 * L := by
  rw [h]; ring

/-- **Seed amplification.** A mode of energy `N μ a²` seeded at energy `E` grows to the observed
relative amplitude `a_obs` after `e^Λ` with `Λ = (1/2) log (N μ a_obs² / E)`. -/
lemma seed_amplification {Nμ E aObs : ℝ} (hN : 0 < Nμ) (hE : 0 < E) (ha : 0 < aObs) :
    log (aObs / √(E / Nμ)) = 1 / 2 * log (Nμ * aObs ^ 2 / E) := by
  have hs : 0 < √(E / Nμ) := sqrt_pos.2 (div_pos hE hN)
  rw [log_div ha.ne' hs.ne', log_sqrt (div_pos hE hN).le, log_div hE.ne' hN.ne',
    log_div (by positivity) hE.ne', log_mul hN.ne' (by positivity), log_pow]
  push_cast
  ring

/-! ## B. Thomas–Fermi evolution and autoresonant capture -/

/-- **Continuity of the Thomas–Fermi ellipsoid.** For `n = n₀ (1 - rᵀ S r)` and `v = B r`, the
constant part of the continuity equation gives `ṅ₀ = -n₀ tr B`; its quadratic part
`-n₀ Ṡ - n₀ (B S + S B) - n₀ (tr B) S - ṅ₀ S = 0` then reduces to `Ṡ = -(B S + S B)`. -/
lemma continuity_shape {S S' B : Matrix (Fin 3) (Fin 3) ℝ} {n₀ n₀' : ℝ} (hn : n₀ ≠ 0)
    (h0 : n₀' = -n₀ * B.trace)
    (h2 : -n₀ • S' - n₀ • (B * S + S * B) - (n₀ * B.trace) • S - n₀' • S = 0) :
    S' = -(B * S + S * B) := by
  subst h0
  have h3 : n₀ • (S' + (B * S + S * B)) = 0 := by
    linear_combination (norm := module) -h2
  have h4 := (smul_eq_zero.1 h3).resolve_left hn
  exact eq_neg_of_add_eq_zero_left h4

/-- Near the resonance the linear coefficient of the stationary cubic factorizes exactly. -/
lemma detuning_factor (ωQ Ω : ℝ) :
    (ωQ ^ 2 - 4 * Ω ^ 2) / 2 = (ωQ - 2 * Ω) * (ωQ + 2 * Ω) / 2 := by
  ring

/-- With the drive `F = ε / ω_Q` and nonlinearity `κ = ω_Q / 4` the capture parameter
`F κ^{1/2}` is `ε / (2 √ω_Q)`. -/
lemma drive_mul_sqrt_nonlinearity {ωQ : ℝ} (hω : 0 < ωQ) (ε : ℝ) :
    ε / ωQ * √(ωQ / 4) = ε / (2 * √ωQ) := by
  rw [sqrt_div hω.le, show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hs : 0 < √ωQ := sqrt_pos.2 hω
  field_simp
  rw [sq_sqrt hω.le]

/-- **Autoresonance scaling.** With `t = T τ`, `a = A Ψ`, `2 Ω̇ T² = 1` and `κ A² T = 1`, the
swept oscillator `i ȧ = -2 Ω̇ t a + κ |a|² a - F` becomes `i Ψ_τ + (τ - |Ψ|²) Ψ = μ` with
`μ = F T / A = F κ^{1/2} (2 Ω̇)^{-3/4}`. -/
lemma autoresonance_parameter {F κ T A sweep : ℝ} (hκ : 0 < κ) (hT : 0 < T) (hA : 0 < A)
    (hs : 0 < sweep) (hTs : 2 * sweep * T ^ 2 = 1) (hAκ : κ * A ^ 2 * T = 1) :
    F * T / A = F * √κ * (2 * sweep) ^ (-(3 / 4) : ℝ) := by
  have hT' : T = (2 * sweep) ^ (-(1 / 2) : ℝ) := by
    have : T ^ 2 = (2 * sweep)⁻¹ := by field_simp; linarith
    rw [← sqrt_sq hT.le, this, sqrt_eq_rpow, inv_rpow (by positivity), ← rpow_neg (by positivity)]
  have hA' : A = (κ * T) ^ (-(1 / 2) : ℝ) := by
    have : A ^ 2 = (κ * T)⁻¹ := by field_simp; linarith
    rw [← sqrt_sq hA.le, this, sqrt_eq_rpow, inv_rpow (by positivity), ← rpow_neg (by positivity)]
  rw [hA', mul_rpow hκ.le hT.le, hT', ← rpow_mul (by positivity), sqrt_eq_rpow]
  rw [div_eq_mul_inv, mul_inv, ← rpow_neg hκ.le, ← rpow_neg (by positivity)]
  rw [mul_assoc F, mul_comm ((2 * sweep) ^ _), mul_assoc, ← rpow_add (by positivity)]
  norm_num
  ring

/-- The critical sweep rate `½ (F κ^{1/2} / μ_c)^{4/3}` of autoresonant capture. -/
def criticalSweep (Fκ μc : ℝ) : ℝ := 1 / 2 * (Fκ / μc) ^ (4 / 3 : ℝ)

/-- **Capture threshold.** The swept condensate is captured on the upper branch, `μ > μ_c`,
exactly for sweep rates below `criticalSweep`. -/
lemma capture_iff {Fκ μc sweep : ℝ} (hF : 0 < Fκ) (hμ : 0 < μc) (hs : 0 < sweep) :
    μc < Fκ * (2 * sweep) ^ (-(3 / 4) : ℝ) ↔ sweep < criticalSweep Fκ μc := by
  have h2s : 0 < 2 * sweep := by positivity
  have hq : 0 < Fκ / μc := div_pos hF hμ
  rw [criticalSweep, ← div_lt_iff₀' hF, show μc / Fκ = (Fκ / μc)⁻¹ by rw [inv_div],
    rpow_neg h2s.le, inv_lt_inv₀ hq (rpow_pos_of_pos h2s _)]
  rw [show (2 * sweep) ^ (3 / 4 : ℝ) < Fκ / μc ↔
      2 * sweep < (Fκ / μc) ^ (4 / 3 : ℝ) by
    rw [← rpow_lt_rpow_iff (rpow_nonneg h2s.le _) hq.le (show (0 : ℝ) < 4 / 3 by norm_num),
      ← rpow_mul h2s.le]
    norm_num]
  constructor <;> intro h <;> linarith

/-! ## C. Delayed onset under a sweep -/

/-- A growth rate `G √ω √(Ω - Ω_on)` accumulated over a sweep from the onset `Ω_on` to `Ω_c`. -/
lemma integral_sqrt_growth (G ω a b : ℝ) :
    ∫ x in a..b, G * √ω * √(x - a) = 2 * G / 3 * √ω * (b - a) ^ (3 / 2 : ℝ) := by
  have h : ∫ x in a..b, √(x - a) = 2 / 3 * (b - a) ^ (3 / 2 : ℝ) := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => √x) a, sub_self]
    simp_rw [sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num))]
    rw [zero_rpow (by norm_num)]
    norm_num
    ring
  rw [intervalIntegral.integral_const_mul, h]
  ring

/-- The critical frequency observed in a sweep at rate `Ω̇` with seed amplification `e^Λ`. -/
def criticalFrequency (Ωon ω Λ sweep G : ℝ) : ℝ :=
  Ωon + ω * (3 * Λ * sweep / (2 * G * ω ^ 2)) ^ (2 / 3 : ℝ)

/-- **Delayed onset.** The accumulated growth `Λ Ω̇` is reached exactly at `criticalFrequency`:
the observed critical frequency lies above the onset by the `2/3` power of the sweep rate. -/
lemma criticalFrequency_spec {Ωon ω Λ sweep G : ℝ} (hω : 0 < ω) (hG : 0 < G)
    (hΛ : 0 ≤ Λ) (hs : 0 ≤ sweep) :
    ∫ x in Ωon..criticalFrequency Ωon ω Λ sweep G, G * √ω * √(x - Ωon) = Λ * sweep := by
  set q := 3 * Λ * sweep / (2 * G * ω ^ 2) with hq
  have hq0 : 0 ≤ q := by positivity
  rw [integral_sqrt_growth, criticalFrequency, add_sub_cancel_left,
    mul_rpow hω.le (rpow_nonneg hq0 _), ← rpow_mul hq0]
  norm_num
  rw [show ω ^ (3 / 2 : ℝ) = ω * √ω by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hω, rpow_one, sqrt_eq_rpow]]
  rw [hq]
  have hsq : √ω * √ω = ω := mul_self_sqrt hω.le
  field_simp
  linear_combination (Λ * sweep) * hsq

/-! ## D. Landau criterion at the surface -/

/-- **Boundary-layer scaling.** With `δ³ = ħ² / (2 m F)` the kinetic scale `ħ² / (2 m δ²)` equals
the potential scale `F δ`, so the Thomas–Fermi edge reduces to `-u'' + ξ u + u³ = 0`. -/
lemma boundaryLayer_scale {ħ m F δ : ℝ} (hm : m ≠ 0) (hδ : δ ≠ 0)
    (h : δ ^ 3 = ħ ^ 2 / (2 * m * F)) (hF : F ≠ 0) :
    ħ ^ 2 / (2 * m * δ ^ 2) = F * δ := by
  have : ħ ^ 2 = 2 * m * F * δ ^ 3 := by rw [h]; field_simp
  rw [this]
  field_simp

/-- In boundary-layer units the long-wavelength limit `Ω² = 2 q` is the Thomas–Fermi surface
wave `ω² = F k / m`. -/
lemma surfaceWave_units {ħ m F δ ω Ω k q : ℝ} (hm : m ≠ 0) (hδ : δ ≠ 0) (hF : F ≠ 0)
    (hħ : ħ ≠ 0) (h : δ ^ 3 = ħ ^ 2 / (2 * m * F)) (hω : ω ^ 2 = F * k / m)
    (hΩ : ω = F * δ * Ω / ħ) (hk : k = q / δ) : Ω ^ 2 = 2 * q := by
  have hħ2 : ħ ^ 2 = 2 * m * F * δ ^ 3 := by rw [h]; field_simp
  have : (F * δ * Ω / ħ) ^ 2 = F * (q / δ) / m := by rw [← hΩ, ← hk]; exact hω
  field_simp at this
  rw [hħ2] at this
  have hc : 2 * m ^ 2 * F ^ 2 * δ ^ 3 ≠ 0 := by positivity
  apply mul_left_cancel₀ hc
  linear_combination (2 * m * F) * this

/-- The Landau frequency `Ω_L = E₀ δ ν / (ħ R)` of the minimal surface phase velocity `ν`
equals `ħ ν / (2 m δ R)`. -/
lemma landau_eq {ħ m F δ R ν : ℝ} (hm : m ≠ 0) (hδ : δ ≠ 0) (hF : F ≠ 0) (hħ : ħ ≠ 0)
    (hR : R ≠ 0) (h : δ ^ 3 = ħ ^ 2 / (2 * m * F)) :
    F * δ * δ * ν / (ħ * R) = ħ * ν / (2 * m * δ * R) := by
  have hħ2 : ħ ^ 2 = 2 * m * F * δ ^ 3 := by rw [h]; field_simp
  field_simp
  linear_combination (-ν) * hħ2

/-- **Landau criterion without dipoles.** For the edge gradient `F = m ω⊥² R` and
`a⊥² = ħ / (m ω⊥)` the Landau frequency obeys `(Ω_L / ω⊥)³ = 2 (ν / 2)³ (a⊥ / R)²`, that is
`Ω_L / ω⊥ = (ν / 2) 2^{1/3} (a⊥ / R)^{2/3}`. -/
lemma landau_contact {ħ m ω R δ a ν : ℝ} (hm : 0 < m) (hω : 0 < ω) (hR : 0 < R)
    (ha : a ^ 2 = ħ / (m * ω)) (h : δ ^ 3 = ħ ^ 2 / (2 * m * (m * ω ^ 2 * R))) :
    (ħ * ν / (2 * m * δ * R) / ω) ^ 3 = 2 * (ν / 2) ^ 3 * (a / R) ^ 2 := by
  have hħ : ħ = a ^ 2 * m * ω := by rw [ha]; field_simp
  rw [hħ] at h ⊢
  have hδ3 : δ ^ 3 = a ^ 4 / (2 * R) := by rw [h]; field_simp
  rw [div_pow, div_pow, show (2 * m * δ * R) ^ 3 = 8 * m ^ 3 * δ ^ 3 * R ^ 3 by ring, hδ3]
  field_simp
  ring

/-- **Dipolar edge.** The local part of the static dipolar potential renormalizes the contact
coupling, so the edge gradient is `(1 - ε̄) 2 g n₀ / R = m ω⊥² R η` with
`η = (1 - ε̄) / (1 - ε̄ + (3/2) ε̄ j₁)`. -/
lemma edgeGradient_eq (E : MagneticStirring.Equilibrium)
    (hd : 1 - E.εbar + 3 / 2 * E.εbar * E.surfaceJ 1 ≠ 0) :
    (1 - E.εbar) * (2 * E.g * E.n₀ / E.R) =
      E.m * E.ω ^ 2 * E.R * ((1 - E.εbar) / (1 - E.εbar + 3 / 2 * E.εbar * E.surfaceJ 1)) := by
  have hR := E.R_ne_zero
  have hb : E.ω ^ 2 = E.ω₀ ^ 2 * (1 - E.εbar + 3 / 2 * E.εbar * E.surfaceJ 1) := by
    rw [E.radialBalance', Spheroid.surfaceJ_one]; ring
  rw [hb, show (1 - E.εbar) * (2 * E.g * E.n₀ / E.R) = (1 - E.εbar) * (2 * (E.g * E.n₀) / E.R)
    by ring, E.thomasFermi]
  have hd' : (1 - E.εbar) * 2 + E.εbar * 3 * E.surfaceJ 1 ≠ 0 := by
    intro h; apply hd; linarith
  field_simp

end ColdAtoms.StirringNucleation
