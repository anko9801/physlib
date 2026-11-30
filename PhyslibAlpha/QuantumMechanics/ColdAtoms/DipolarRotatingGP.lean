/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarFastRotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# High-frequency limit of the rotating dipolar spin-one Gross–Pitaevskii equation

The cubic spin-one flow with a rigidly rotating dipolar tensor converges to its secular flow.

## i. Overview

In free space we use the contact density and spin interactions and the full matrix-valued
dipolar Fourier multiplier. Relative rotation about the third axis mixes the first two spin
generators at both ends of a dipolar interaction. Expanding these two factors produces charges
zero, plus and minus one, and plus and minus two. We verify the instantaneous symbol and retain
the charge-zero terms in the limit. Frequencies are in cycles per unit time.

## ii. Key results

- `instantaneous_symbol` reconstructs the rotating interaction from its temporal harmonics.
- `secular_symbol` identifies the axial interaction with transverse coefficient minus one half.
- `exists_rotating_spinor_limit` gives convergence of the nonlinear spinor solutions.
- `exists_common_polar_solution` gives a common trajectory for all drive frequencies.

## iii. Table of contents

- A. Rotating spin matrices
- B. Interaction symbols
- C. Polar trajectories
- D. High-frequency convergence

## iv. References

- Y. Kawaguchi, H. Saito and M. Ueda, *Can Spinor Dipolar Effects Be Observed in Bose–Einstein
  Condensates?*, Larmor-averaged interaction. https://arxiv.org/abs/cond-mat/0611131
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarRotatingGP

open DipolarEuclidean DipolarFastRotation Matrix ComplexConjugate
open scoped FourierTransform Topology NNReal

/-! ## A. Rotating spin matrices -/

/-- Temporal charge of a constant, forward, or backward rotating matrix element. -/
def charge : Fin 3 → ℝ := ![0, 1, -1]

/-- Complex coefficients of a constant plus cosine and sine in the rotating phase. -/
def harmonic (v c s : ℂ) : Fin 3 → ℂ :=
  ![v, (c - Complex.I * s) / 2, (c + Complex.I * s) / 2]

private lemma phase_zero (ω t : ℝ) : phase 0 ω t = 1 := by simp [phase]
private lemma phase_neg (d ω t : ℝ) : phase (-d) ω t = star (phase d ω t) := by
  have h₂ : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
  simp [phase, Real.fourierChar_apply, ← Complex.exp_conj, h₂]
private lemma phase_add (a b ω t : ℝ) : phase (a + b) ω t = phase a ω t * phase b ω t := by
  simp only [phase, Real.fourierChar_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma harmonic_sum (ω t : ℝ) (v c s : ℂ) :
    ∑ h, phase (charge h) ω t * harmonic v c s h =
      v + ((phase 1 ω t).re : ℂ) * c + ((phase 1 ω t).im : ℂ) * s := by
  simp only [Fin.sum_univ_three, charge, harmonic, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, phase_zero, one_mul]
  change v + phase 1 ω t * _ + phase (-(1 : ℝ)) ω t * _ = _
  rw [phase_neg]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- The three spin matrices of a rigidly rotated frame. The rotation phasor is
`z = exp(-2π i ω t)` and the third generator is fixed. -/
def rotatedSpin (z : ℂ) (a i j : Fin 3) : ℂ :=
  ![(z.re : ℂ) * DipolarSpinor.spinOne 0 i j - (z.im : ℂ) * DipolarSpinor.spinOne 1 i j,
    (z.im : ℂ) * DipolarSpinor.spinOne 0 i j + (z.re : ℂ) * DipolarSpinor.spinOne 1 i j,
    DipolarSpinor.spinOne 2 i j] a

/-- Charge components of a rotated Cartesian spin matrix. -/
def spinMode (a h i j : Fin 3) : ℂ :=
  ![harmonic 0 (DipolarSpinor.spinOne 0 i j) (-DipolarSpinor.spinOne 1 i j) h,
    harmonic 0 (DipolarSpinor.spinOne 1 i j) (DipolarSpinor.spinOne 0 i j) h,
    harmonic (DipolarSpinor.spinOne 2 i j) 0 0 h] a

private lemma spinMode_sum (ω t : ℝ) (a i j : Fin 3) :
    ∑ h, phase (charge h) ω t * spinMode a h i j = rotatedSpin (phase 1 ω t) a i j := by
  fin_cases a <;> simp [spinMode, rotatedSpin, harmonic_sum] <;> ring

/-! ## B. Interaction symbols -/

/-- The contact channel and the spin-axis and charge labels at both dipolar vertices. -/
abbrev Channel := Option ((Fin 3 × Fin 3) × (Fin 3 × Fin 3))

/-- The temporal charge is additive across the two rotating spin matrices. -/
def frequency : Channel → ℝ
  | none => 0
  | some ((_, h), (_, l)) => charge h + charge l

/-- Physical interaction channels. The zero-momentum convention and Fourier normalization
are those of `dipoleEntry`; the contact channel has no time dependence. -/
def channels (g₀ g₁ c : ℝ) : Channel → Coupling
  | none => spinOneCoupling g₀ g₁ 0
  | some ((a, h), (b, l)) => fun i q =>
    let v := (c : ℂ) * spinMode a h i q.2.2 * spinMode b l q.1 q.2.1
    { toFun := fun k => (dipoleEntry a b k : ℂ) * v
      measurable := (Complex.continuous_ofReal.measurable.comp
        (measurable_dipoleEntry a b)).mul measurable_const
      bound := 4 * ‖v‖₊
      norm_le := fun k => by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, NNReal.coe_mul, NNReal.coe_ofNat,
          coe_nnNorm]
        exact mul_le_mul_of_nonneg_right (abs_dipoleEntry_le a b k) (norm_nonneg _) }

/-- Reconstruction at a fixed wave vector and spin vertex gives the contraction of
the actual dipolar tensor with the two rigidly rotated spin matrices. -/
lemma instantaneous_symbol (g₀ g₁ c ω t : ℝ) (i : Spin) (q : Inputs) (k : Wave) :
    ∑ j : Channel, weight (some ω) (frequency j) t * ((channels g₀ g₁ c j) i q).toFun k =
      physicalSymbol g₀ g₁ 0 i q k + ∑ a : Fin 3, ∑ b : Fin 3,
        (c * dipoleEntry a b k : ℝ) * rotatedSpin (phase 1 ω t) a i q.2.2 *
          rotatedSpin (phase 1 ω t) b q.1 q.2.1 := by
  have hw (d : ℝ) : weight (some ω) d t = phase d ω t := by
    by_cases he : d = 0 <;> simp [weight, he, phase_zero]
  rw [Fintype.sum_option]
  simp only [hw, frequency, phase_zero, one_mul, channels, Fintype.sum_prod_type, phase_add]
  change physicalSymbol g₀ g₁ 0 i q k + _ = _
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← spinMode_sum ω t a, ← spinMode_sum ω t b]
  simp only [Finset.mul_sum, Finset.sum_mul, Complex.ofReal_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro l _
  ring

private lemma dipole_symm (a b : Fin 3) (k : Wave) : dipoleEntry a b k = dipoleEntry b a k := by
  by_cases h : a = b
  · simp [h]
  · simp [dipoleEntry, h, Ne.symm h, mul_comm (k a / ‖k‖) (k b / ‖k‖)]

private lemma dipole_trace (k : Wave) :
    dipoleEntry 1 1 k = -dipoleEntry 0 0 k - dipoleEntry 2 2 k := by
  by_cases hk : k = 0
  · simp [dipoleEntry, hk]
  have hs := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) k
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hs
  simp [dipoleEntry, hk]
  field_simp [norm_ne_zero_iff.mpr hk]
  nlinarith [hs]

private lemma mean_pair (t : ℝ) (f g : Fin 3 → ℂ) :
    ∑ h, ∑ l, weight none (charge h + charge l) t * (f h * g l) =
      f 0 * g 0 + f 1 * g 2 + f 2 * g 1 := by
  norm_num [Fin.sum_univ_three, charge, weight]

/-- The secular dipolar vertex keeps the longitudinal spin product and subtracts
half of each transverse spin product, all with the same axial Fourier multiplier. -/
lemma secular_symbol (g₀ g₁ c t : ℝ) (i : Spin) (q : Inputs) (k : Wave) :
    ∑ j : Channel, weight none (frequency j) t * ((channels g₀ g₁ c j) i q).toFun k =
      physicalSymbol g₀ g₁ 0 i q k + (c * dipoleEntry 2 2 k : ℝ) *
        (spinWeight i q 2 2 - (spinWeight i q 0 0 + spinWeight i q 1 1) / 2) := by
  rw [Fintype.sum_option]
  simp only [frequency, channels, Fintype.sum_prod_type, show weight none 0 t = 1 by simp [weight],
    one_mul]
  change physicalSymbol g₀ g₁ 0 i q k + _ = _
  congr 1
  let S (a h : Fin 3) := spinMode a h i q.2.2
  let R (b l : Fin 3) := spinMode b l q.1 q.2.1
  calc
    _ = ∑ a : Fin 3, ∑ b : Fin 3, (c * dipoleEntry a b k : ℝ) *
        (∑ h, ∑ l, weight none (charge h + charge l) t * (S a h * R b l)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      simp only [Finset.mul_sum, Complex.ofReal_mul, S, R]
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = _ := by
      simp_rw [mean_pair t (S _) (R _)]
      simp [Fin.sum_univ_three, S, R, spinMode, harmonic, spinWeight,
        dipole_symm 1 0 k, dipole_trace k, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_neg]
      ring_nf
      simp only [Complex.I_sq]
      ring

/-! ## C. Polar trajectories -/

/-- A polar spinor with arbitrary spatial profile in a single Cartesian component. -/
def polarState (p : Spin) (v : Amplitude) : State := Pi.single p v

private lemma spin_diag (b p : Fin 3) : DipolarSpinor.spinOne b p p = 0 := by
  fin_cases b <;> fin_cases p <;> simp [DipolarSpinor.spinOne]

private lemma spinMode_diag (a h p : Fin 3) : spinMode a h p p = 0 := by
  fin_cases a <;> fin_cases h <;> simp [spinMode, harmonic, spin_diag]

private lemma evolve_polar (κ t : ℝ) (p : Spin) (v : Amplitude) :
    evolve κ t (polarState p v) = polarState p (free κ t v) := by
  funext i
  by_cases h : i = p <;> simp [evolve, polarState, h]

/-- Constant Fourier multiplier for the scalar contact interaction. -/
private def constSymbol (g : ℝ) : Symbol where
  toFun _ := g
  measurable := measurable_const
  bound := ‖(g : ℂ)‖₊
  norm_le _ := le_rfl

/-- Auxiliary cubic interaction which reads a single spin component. -/
private def scalarCoupling (g : ℝ) (p : Spin) : Coupling := fun _ q =>
  if q = (p, p, p) then constSymbol g else constSymbol 0

/-- Continuous projection onto one Cartesian polar sector. -/
private def polarProj (p : Spin) : State →L[ℝ] State :=
  ContinuousLinearMap.pi fun i => if i = p then ContinuousLinearMap.proj p else 0

private lemma polarProj_apply (p : Spin) (x : State) : polarProj p x = polarState p (x p) := by
  funext i
  by_cases h : i = p <;> simp [polarProj, polarState, h]

private lemma polarProj_evolve (κ t : ℝ) (p : Spin) (x : State) :
    polarProj p (evolve κ t x) = evolve κ t (polarProj p x) := by
  simp [polarProj_apply, evolve_polar, evolve]

private lemma scalar_interaction (g : ℝ) (p i : Spin) (x : State) :
    interaction (scalarCoupling g p) x x x i =
      (-Complex.I) • vertex (constSymbol g) (x p) (x p) (x p) := by
  unfold interaction
  congr 1
  rw [Finset.sum_eq_single (p, p, p)]
  · simp [scalarCoupling]
  · intro q _ h
    apply vertex_eq_zero_of_symbol
    simp [scalarCoupling, h, constSymbol]
  · simp

private lemma polar_interaction (g₀ g₁ c : ℝ) (p : Spin) (x : State) (j : Channel) :
    interaction (channels g₀ g₁ c j) (polarProj p x) (polarProj p x) (polarProj p x) =
      if j = none then polarProj p (interaction (scalarCoupling g₀ p) x x x) else 0 := by
  funext i
  simp only [polarProj_apply, interaction]
  rw [Finset.sum_eq_single (p, p, p)]
  · simp only [polarState, Pi.single_eq_same]
    cases j with
    | none =>
      simp only [ite_true]
      by_cases hi : i = p
      · subst i
        rw [Pi.single_eq_same]
        change _ = interaction (scalarCoupling g₀ p) x x x p
        rw [scalar_interaction]
        congr 1
        apply vertex_congr_symbol
        intro k
        change physicalSymbol g₀ g₁ 0 p (p,p,p) k = _
        simp [physicalSymbol, spinWeight, spin_diag, constSymbol]
      · rw [Pi.single_eq_of_ne hi, vertex_eq_zero_of_symbol]
        · simp
        · intro k
          change physicalSymbol g₀ g₁ 0 i (p,p,p) k = 0
          simp [physicalSymbol, spinWeight, spin_diag, hi]
    | some j =>
      obtain ⟨⟨a,h⟩,b,l⟩ := j
      rw [vertex_eq_zero_of_symbol]
      · simp
      · simp [channels, spinMode_diag]
  · rintro ⟨a,b,d⟩ _ h
    apply vertex_eq_zero_of_input
    by_cases h₁ : a = p
    · by_cases h₂ : b = p
      · have h₃ : d ≠ p := fun hd => h (by simp [h₁,h₂,hd])
        exact Or.inr (Or.inr (Pi.single_eq_of_ne h₃ _))
      · exact Or.inr (Or.inl (Pi.single_eq_of_ne h₂ _))
    · exact Or.inl (Pi.single_eq_of_ne h₁ _)
  · simp

private lemma polar_field (κ g₀ g₁ c t : ℝ) (p : Spin) (x : State) (drive : Option ℝ) :
    field κ (channels g₀ g₁ c) frequency drive t (polarProj p x) =
      polarProj p (rhs κ (scalarCoupling g₀ p) t x) := by
  rw [field, Fintype.sum_option]
  simp [rhs, ← polarProj_evolve, polar_interaction, frequency, weight,
    show evolve κ (-t) 0 = 0 by ext i; simp [evolve]]

private lemma field_polar_zero (κ g₁ c t : ℝ) (p : Spin) (v : Amplitude) (drive : Option ℝ) :
    field κ (channels 0 g₁ c) frequency drive t (polarState p v) = 0 := by
  have h (x : State) : interaction (scalarCoupling 0 p) x x x = 0 := by
    funext i
    rw [scalar_interaction, vertex_eq_zero_of_symbol (fun _ => rfl)]
    simp
  have hp : polarProj p (polarState p v) = polarState p v := by simp [polarProj_apply, polarState]
  rw [← hp, polar_field]
  simp [rhs, h, show evolve κ (-t) 0 = 0 by ext i; simp [evolve]]

/-- When the density-contact coupling is zero, any single Cartesian polar component
with arbitrary spatial profile evolves freely at every frequency, for every forward time.
The spin-contact and dipole coupling strengths are unrestricted. -/
lemma polar_free_solution (κ g₁ c T : ℝ) (p : Spin) (v : Amplitude) (drive : Option ℝ) :
    IsDrivenSolution κ (channels 0 g₁ c) frequency drive (polarState p v) T
      (fun t => evolve κ t (polarState p v)) := by
  refine ⟨((evolve_continuous κ).comp (continuous_id.prodMk continuous_const)).continuousOn, ?_⟩
  intro t _
  simp [evolve_group, evolve_zero, field_polar_zero]

/-- All finite drives and their secular average share exactly the same polar solution,
including a nonzero density-contact interaction. Its spatial profile can be arbitrary. -/
lemma exists_common_polar_solution (κ g₀ : ℝ) (p : Spin) (a : Amplitude) :
    ∃ T > 0, ∃ u : ℝ → Amplitude, ∀ (g₁ c : ℝ) (drive : Option ℝ),
      IsDrivenSolution κ (channels g₀ g₁ c) frequency drive (polarState p a) T
        (fun t => polarState p (u t)) := by
  let m := scalarCoupling g₀ p
  obtain ⟨T, hT, v, _, hv, _, _⟩ := exists_solutions_average κ (fun _ : Unit => m)
    (fun _ => 0) (polarState p a)
  have hc : ContinuousOn (fun s => evolve κ (-s) (v s)) (Set.Icc 0 T) :=
    (evolve_continuous κ).comp_continuousOn' (continuous_neg.continuousOn.prodMk hv.1)
  refine ⟨T, hT, fun t => v t p, fun g₁ c drive => ?_⟩
  simp_rw [← polarProj_apply]
  refine ⟨(polarProj p).continuous.comp_continuousOn hv.1, fun t ht => ?_⟩
  have hi : IntervalIntegrable (fun s => rhs κ m s (evolve κ (-s) (v s)))
      MeasureTheory.volume 0 t := ((rhs_along_continuousOn κ m hc).mono
    (Set.uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht)).intervalIntegrable
  have he := congrArg (polarProj p) (hv.2 t ht)
  simp only [field, weight, ↓reduceIte, Finset.univ_unique, Finset.sum_singleton, one_smul] at he
  rw [polarProj_evolve, map_add, ← (polarProj p).intervalIntegral_comp_comm hi] at he
  have ha : polarProj p (polarState p a) = polarState p a := by
    simp [polarProj_apply, polarState]
  rw [ha] at he
  simp only [← polarProj_evolve, polar_field]
  exact he

/-! ## D. High-frequency convergence -/

/-- On a common interval the rotating three-dimensional spin-one GP solutions converge
uniformly in the Fourier Wiener norm to the flow with precisely the secular spin couplings. -/
lemma exists_rotating_spinor_limit (κ g₀ g₁ c : ℝ) (a : State) :
    let m := channels g₀ g₁ c
    ∃ T > 0, ∃ (u : ℝ → State) (v : ℝ → ℝ → State),
      IsDrivenSolution κ m frequency none a T u ∧
      (∀ ω, IsDrivenSolution κ m frequency (some ω) a T (v ω)) ∧
      TendstoUniformlyOn v u Filter.atTop (Set.Icc 0 T) :=
  exists_solutions_average κ _ _ a

/-- The rapidly rotating solutions converge uniformly in physical position and time
after inverse Fourier reconstruction in the rotating spin frame. -/
lemma exists_rotating_spatial_limit (κ g₀ g₁ c : ℝ) (a : State) :
    let m := channels g₀ g₁ c
    ∃ T > 0, ∃ (u : ℝ → State) (v : ℝ → ℝ → State),
      IsDrivenSolution κ m frequency none a T u ∧
      (∀ ω, IsDrivenSolution κ m frequency (some ω) a T (v ω)) ∧
      TendstoUniformlyOn (fun ω t => spatialSpinor (v ω t))
        (fun t => spatialSpinor (u t)) Filter.atTop (Set.Icc 0 T) := by
  obtain ⟨T, hT, u, v, hu, hv, h⟩ := exists_rotating_spinor_limit κ g₀ g₁ c a
  exact ⟨T, hT, u, v, hu, hv, spatialSpinor.uniformContinuous.comp_tendstoUniformlyOn h⟩

end ColdAtoms.DipolarRotatingGP
