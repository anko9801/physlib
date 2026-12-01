/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.Mathematics.Fourier.PhaseSpaceTranslation
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarCenterOfMass

/-!
# Magnetic translations at critical rotation

At critical rotation a horizontal displacement with a matched transverse momentum shift
preserves the rotating-frame kinetic form.

## i. Overview

A magnetic translation acts directly on spatial Schwartz states. All three covariant momentum
components transform isometrically, although the ordinary transverse momentum can become
arbitrarily large.

## ii. Key results

- `criticalEnergy_orbital` identifies the state functional with the GP trajectory's Jacobi energy.
- `unbounded_on_critical_energy_level` proves loss of kinetic coercivity on every occupied level.
- `exists_unbounded_fixed_moments` proves loss of coercivity even with fixed first moments.

## iii. Table of contents

- A. Covariant and laboratory momenta
- B. The full critical Jacobi energy
- C. Two packets with fixed first moments

## iv. References

None.
-/

public noncomputable section

namespace ColdAtoms.DipolarMagneticTranslation

open DipolarEuclidean DipolarKineticHeating DipolarMixedHeating ContactKineticHeating
open DipolarCircularHeating MeasureTheory SchwartzMap Matrix Filter
open scoped SchwartzMap InnerProductSpace FourierTransform

local notation "S" => 𝓢(Wave, ℂ)
private abbrev emb := SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure Wave)
private abbrev coord (j : Spin) := (innerSL ℝ).flip (axis j)

private lemma coord_apply (j : Spin) (x : Wave) : coord j x = x j := by
  change inner ℝ x (axis j) = x j
  simp [axis, EuclideanSpace.inner_single_right]

/-! ## A. Covariant and laboratory momenta -/

/-- A horizontal translation with the transverse boost induced by the angular velocity. -/
def magneticTranslate (Ω r : ℝ) : S →L[ℝ] S :=
  (phaseSpaceTranslate (r • axis 0) ((Ω * r) • coord 1)).restrictScalars ℝ

lemma magneticTranslate_apply (Ω r : ℝ) (f : S) (x : Wave) :
    magneticTranslate Ω r f x = Complex.exp (↑(Ω * r * x 1) * Complex.I) * f (x - r • axis 0) := by
  change phaseSpaceTranslate _ _ f x = _
  rw [phaseSpaceTranslate_apply]
  change Complex.exp (↑(Ω * r * coord 1 x) * Complex.I) * _ = _
  rw [coord_apply]

private lemma iso (Ω r : ℝ) (f : S) :
    ‖emb (magneticTranslate Ω r f)‖ = ‖emb f‖ :=
  norm_toLp_phaseSpaceTranslate _ _ _ _ _

private lemma P_shift (Ω r : ℝ) (j : Spin) (f : S) :
    momentum j (magneticTranslate Ω r f) =
      magneticTranslate Ω r (momentum j f + (Ω * r * axis j 1) • f) := by
  have h := momentum_phaseSpaceTranslate (r • axis 0) (axis j) ((Ω * r) • coord 1) f
  have he : ((Ω * r) • coord 1) (axis j) = Ω * r * axis j 1 :=
    congrArg (Ω * r * ·) (coord_apply 1 (axis j))
  rw [he] at h
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact h

private lemma X_shift (Ω r : ℝ) (j : Spin) (f : S) :
    position j (magneticTranslate Ω r f) =
      magneticTranslate Ω r (position j f + (r * axis 0 j) • f) := by
  have h := position_phaseSpaceTranslate (r • axis 0) ((Ω * r) • coord 1) (coord j) f
  have he : coord j (r • axis 0) = r * axis 0 j := by rw [map_smul, coord_apply]; rfl
  rw [he] at h
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact h

/-- Independently of the rotation speed, the completed magnetic square is invariant under a
matched position translation and momentum shift. -/
lemma magneticKinetic_translate (Ω r : ℝ) (f : Spin → S) :
    magneticKinetic Ω (fun i => magneticTranslate Ω r (f i)) = magneticKinetic Ω f := by
  have h₀ (g : S) : momentum 0 (magneticTranslate Ω r g) + Ω • position 1 (magneticTranslate Ω r g)
      = magneticTranslate Ω r (momentum 0 g + Ω • position 1 g) := by
    simp [P_shift, X_shift, axis]
  have h₁ (g : S) : momentum 1 (magneticTranslate Ω r g) - Ω • position 0 (magneticTranslate Ω r g)
      = magneticTranslate Ω r (momentum 1 g - Ω • position 0 g) := by
    rw [P_shift, X_shift, ← map_smul, ← map_sub]
    congr 1
    simp [axis, smul_add, smul_smul]
  have h₂ (g : S) : momentum 2 (magneticTranslate Ω r g) =
      magneticTranslate Ω r (momentum 2 g) := by
    simp [P_shift, axis]
  unfold magneticKinetic
  apply Finset.sum_congr rfl
  intro i _
  change (‖emb _ + Ω • emb _‖ ^ 2 + ‖emb _ - Ω • emb _‖ ^ 2 + ‖emb _‖ ^ 2) / 2 = _
  rw [← map_smul, ← map_add, ← map_smul, ← map_sub, h₀, h₁, h₂, iso, iso, iso]
  simp only [map_add, map_sub, map_smul]
  rfl

/-- Particle number of a spatial Schwartz spinor. -/
def particleNumber (f : Spin → S) : ℝ := ∑ i, ‖(f i).toLp 2 volume‖ ^ 2

lemma particleNumber_translate (Ω r : ℝ) (f : Spin → S) :
    particleNumber (fun i => magneticTranslate Ω r (f i)) = particleNumber f := by
  unfold particleNumber
  exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (iso Ω r (f i))

/-- Ordinary kinetic energy has the exact Galilean quadratic shift. The linear coefficient
is the original transverse total momentum. -/
lemma laboratoryKinetic_translate (Ω r : ℝ) (f : Spin → S) :
    magneticKinetic 0 (fun i => magneticTranslate Ω r (f i)) =
      magneticKinetic 0 f + Ω * r * DipolarCenterOfMass.totalMomentum 1 f +
        (Ω * r) ^ 2 / 2 * particleNumber f := by
  unfold magneticKinetic particleNumber DipolarCenterOfMass.totalMomentum pair
  simp only [zero_smul, add_zero, sub_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [P_shift, P_shift, P_shift]
  change (‖emb (magneticTranslate _ _ _)‖ ^ 2 + ‖emb (magneticTranslate _ _ _)‖ ^ 2 +
    ‖emb (magneticTranslate _ _ _)‖ ^ 2) / 2 = _
  rw [iso, iso, iso]
  simp only [map_add, map_smul]
  simp [axis, norm_add_sq_real, real_inner_smul_right, norm_smul, sq_abs, mul_pow,
    emb]
  rw [real_inner_comm ((momentum 1 (f i)).toLp 2 volume) ((f i).toLp 2 volume)]
  ring

/-! ## B. The full critical Jacobi energy -/

private abbrev asWave (f : Spin → S) := fun (x : Wave) (i : Spin) => f i x
private abbrev shifted (Ω r : ℝ) (f : Spin → S) := fun i => magneticTranslate Ω r (f i)

private def spinHat (f : Spin → S) (k : Wave) (b : Spin) : ℂ :=
  𝓕 (fun x => (spin (asWave f) x b : ℂ)) k

/-- The critical rotating-frame energy as a functional of the instantaneous Schwartz state. -/
def criticalEnergy (d : Drive) (Ω t : ℝ) (f : Spin → S) : ℝ :=
  magneticKinetic Ω f +
    (∫ x, stored (reference d) (fun y i => f i y) x -
      Ω ^ 2 * transverse 1 x * density (fun y i => f i y) x) +
    (∫ k, ∑ b, inner ℝ (spinHat f k b) (mode d.dipole k (spinHat f k) b)) / 2 +
    ∑ b, d.zeeman t b * (∫ x, spin (fun y i => f i y) x b) -
    Ω * (∫ x, spin (fun y i => f i y) x 2)

private lemma density_shift (Ω r : ℝ) (f : Spin → S) (x : Wave) :
    density (asWave (shifted Ω r f)) x = density (asWave f) (x - r • axis 0) := by
  simp [density, asWave, shifted, magneticTranslate_apply, Complex.norm_exp]

private lemma spin_shift (Ω r : ℝ) (f : Spin → S) (x : Wave) (b : Spin) :
    spin (asWave (shifted Ω r f)) x b = spin (asWave f) (x - r • axis 0) b := by
  let u := Complex.exp (↑(Ω * r * x 1) * Complex.I)
  let z := asWave f (x - r • axis 0)
  have h : asWave (shifted Ω r f) x = u • z := funext fun i => magneticTranslate_apply Ω r _ x
  change (star (asWave (shifted Ω r f) x) ⬝ᵥ
    (DipolarSpinor.spinOne b *ᵥ asWave (shifted Ω r f) x)).re =
    (star z ⬝ᵥ (DipolarSpinor.spinOne b *ᵥ z)).re
  rw [h, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul]
  simp [Complex.conj_mul', u, Complex.norm_exp]

private lemma singlet_shift (Ω r : ℝ) (f : Spin → S) (x : Wave) :
    ‖singlet (asWave (shifted Ω r f) x)‖ = ‖singlet (asWave f (x - r • axis 0))‖ := by
  simp only [singlet, asWave, shifted, magneticTranslate_apply, mul_pow, ← Finset.mul_sum,
    norm_mul, norm_pow, Complex.norm_exp]
  simp

private lemma translated_spinHat (Ω r : ℝ) (f : Spin → S) (k : Wave) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ b, spinHat (shifted Ω r f) k b = c * spinHat f k b := by
  let a := r • axis 0
  let e := Real.fourierChar (inner ℝ (-a) k)
  refine ⟨(e : ℂ), Circle.norm_coe _, fun b => ?_⟩
  let s := fun x => (spin (asWave f) x b : ℂ)
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    (volume : Measure Wave) (innerₗ Wave) s (-a)) k
  have hs : (fun x => (spin (asWave (shifted Ω r f)) x b : ℂ)) = s ∘ (· + -a) := by
    funext x
    simp only [spin_shift, s, Function.comp_apply, a, sub_eq_add_neg]
  unfold spinHat
  rw [hs]
  exact h

private lemma nonlocal_shift (Ω r : ℝ) (f : Spin → S) (c : ℝ) (k : Wave) :
    (∑ b, inner ℝ (spinHat (shifted Ω r f) k b) (mode c k (spinHat (shifted Ω r f) k) b)) =
      ∑ b, inner ℝ (spinHat f k b) (mode c k (spinHat f k) b) := by
  obtain ⟨z, hz, hs⟩ := translated_spinHat Ω r f k
  have hm b : mode c k (spinHat (shifted Ω r f) k) b = z * mode c k (spinHat f k) b := by
    simp only [mode, hs, Fin.sum_univ_three]
    ring
  apply Finset.sum_congr rfl
  intro b _
  rw [hs, hm, real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ]
  change (inner ℂ (z • spinHat f k b) (z • mode c k (spinHat f k) b)).re = _
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hz]
  simp

private lemma local_shift (d : Drive) (Ω r : ℝ) (hax : d.trap 1 = d.trap 0)
    (hcrit : |Ω| = d.trap 0) (f : Spin → S) (x : Wave) :
    stored (reference d) (asWave (shifted Ω r f)) x -
        Ω ^ 2 * transverse 1 x * density (asWave (shifted Ω r f)) x =
      stored (reference d) (asWave f) (x - r • axis 0) -
        Ω ^ 2 * transverse 1 (x - r • axis 0) * density (asWave f) (x - r • axis 0) := by
  simp only [stored, density_shift, singlet_shift, trap, reference, Fin.sum_univ_three,
    transverse, one_mul, hax, ← hcrit, mul_pow, sq_abs]
  have hx : (x - r • axis 0) 2 = x 2 := by simp [axis]
  rw [hx]
  ring

/-- A transverse magnetic translation preserves every term in the completed critical energy,
including the nonlocal spin interaction, for arbitrary Zeeman vectors and coupling constants. -/
lemma criticalEnergy_translate (d : Drive) (Ω r t : ℝ) (hax : d.trap 1 = d.trap 0)
    (hcrit : |Ω| = d.trap 0) (f : Spin → S) :
    criticalEnergy d Ω t (fun i => magneticTranslate Ω r (f i)) = criticalEnergy d Ω t f := by
  unfold criticalEnergy
  rw [magneticKinetic_translate]
  change _ + (∫ x, stored _ (asWave (shifted Ω r f)) x -
    Ω ^ 2 * transverse 1 x * density (asWave (shifted Ω r f)) x) + _ + _ - _ = _
  simp_rw [local_shift d Ω r hax hcrit f, nonlocal_shift Ω r f]
  have hs b : (∫ x, spin (asWave (shifted Ω r f)) x b) = ∫ x, spin (asWave f) x b := by
    simp_rw [spin_shift]
    exact integral_sub_right_eq_self (fun x => spin (asWave f) x b) _
  simp_rw [hs]
  rw [integral_sub_right_eq_self (fun x => stored (reference d) (asWave f) x -
    Ω ^ 2 * transverse 1 x * density (asWave f) x)]

/-- On every regular GP trajectory the spatial form agrees with the rotating-frame Jacobi
observable, with the same kinetic normalization and the full dipolar spin energy. -/
lemma criticalEnergy_orbital {d : Drive} (p : Trajectory d) (Ω : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    criticalEnergy d Ω t (p.orbital t) = jacobi p Ω t := by
  have hw : asWave (p.orbital t) = p.wave t := funext fun x => funext fun i => p.wave_eq t i x
  have hs b : (fun x => (spin (p.wave t) x b : ℂ)) = ⇑(p.s t b) := funext fun x =>
    (p.density_eq t b x).symm
  have hh k b : spinHat (p.orbital t) k b = 𝓕 (p.s t b) k := by
    simp only [spinHat, hw, hs, SchwartzMap.fourier_coe]
  have hm b : magnetization p t b = ∫ x, spin (p.wave t) x b := by
    change RCLike.re (∫ x, p.s t b x) = _
    rw [← integral_re (p.s t b).integrable]
    apply integral_congr_ae
    filter_upwards with x
    change (p.s t b x).re = spin (p.wave t) x b
    rw [p.density_eq, Complex.ofReal_re]
  have hq b : Integrable (fun x => transverse 1 x * ‖p.orbital t b x‖ ^ 2) :=
    transverse_integrable 1 _
  have hQ x : transverse 1 x * density (p.wave t) x =
      ∑ b, transverse 1 x * ‖p.orbital t b x‖ ^ 2 := by
    simp only [density, Finset.mul_sum, p.wave_eq]
  have hV : Integrable (fun x => Ω ^ 2 * transverse 1 x * density (p.wave t) x) := by
    simp_rw [mul_assoc, hQ]
    exact (integrable_finsetSum _ fun b _ => hq b).const_mul _
  have hN : (∫ k, ∑ b, inner ℝ (spinHat (p.orbital t) k b)
      (mode d.dipole k (spinHat (p.orbital t) k) b)) / 2 = nonlocalEnergy p t := by
    simp only [nonlocalEnergy, residual_pair_integral, funext (hh _)]
  unfold criticalEnergy jacobi energy
  rw [magneticKinetic_eq p ht, hN]
  change _ + (∫ x, stored _ (asWave _) x - Ω ^ 2 * transverse 1 x * density (asWave _) x) +
    _ + (∑ b, _ * ∫ x, spin (asWave _) x b) - _ * (∫ x, spin (asWave _) x 2) = _
  rw [hw, integral_sub (p.regular.integrable t) hV]
  simp_rw [mul_assoc (Ω ^ 2), hQ, integral_const_mul, integral_finsetSum _ fun b _ => hq b, hm]
  unfold transverseMoment
  ring

/-- Along a magnetic-translation family of fixed positive particle number the ordinary
kinetic energy tends to infinity in displacement. -/
lemma laboratoryKinetic_tendsto (Ω : ℝ) (hΩ : Ω ≠ 0) (f : Spin → S)
    (hN : 0 < particleNumber f) :
    Tendsto (fun r : ℝ => magneticKinetic 0 (fun i => magneticTranslate Ω r (f i)))
      atTop atTop := by
  let A := Ω ^ 2 / 2 * particleNumber f
  let B := Ω * DipolarCenterOfMass.totalMomentum 1 f
  have hA : 0 < A := mul_pos (div_pos (sq_pos_of_ne_zero hΩ) two_pos) hN
  have h : Tendsto (fun r : ℝ => A * r + B) atTop atTop :=
    tendsto_atTop_add_const_right _ B ((tendsto_const_mul_atTop_of_pos hA).2 tendsto_id)
  have h' := tendsto_atTop_add_const_right _ (magneticKinetic 0 f) (h.atTop_mul_atTop₀ tendsto_id)
  apply h'.congr fun r => ?_
  rw [laboratoryKinetic_translate]
  dsimp only [A, B, id_eq]
  ring

/-- Every occupied joint level of mass and critical Jacobi energy that contains a positive
particle-number Schwartz state contains states with arbitrarily large laboratory kinetic energy. -/
lemma unbounded_on_critical_energy_level (d : Drive) (Ω t : ℝ) (hΩ : Ω ≠ 0)
    (hax : d.trap 1 = d.trap 0) (hcrit : |Ω| = d.trap 0) (f : Spin → S)
    (hN : 0 < particleNumber f) (R : ℝ) :
    ∃ g : Spin → S, particleNumber g = particleNumber f ∧
      criticalEnergy d Ω t g = criticalEnergy d Ω t f ∧ R < magneticKinetic 0 g := by
  obtain ⟨r, hr⟩ :=
    ((laboratoryKinetic_tendsto Ω hΩ f hN).eventually (eventually_gt_atTop R)).exists
  exact ⟨_, particleNumber_translate Ω r f, criticalEnergy_translate d Ω r t hax hcrit f, hr⟩

/-! ## C. Two packets with fixed first moments -/

private def packets (g h : S) : Spin → S := ![g, h, 0]
private def displacedPair (Ω r : ℝ) (g h : S) := packets (magneticTranslate Ω r g)
  (magneticTranslate Ω (-r) h)

private lemma iso_inner (Ω r : ℝ) (f g : S) :
    inner ℝ (emb (magneticTranslate Ω r f)) (emb (magneticTranslate Ω r g)) =
      inner ℝ (emb f) (emb g) := by
  have h := congrArg (· ^ 2) (iso Ω r (f + g))
  simp only [map_add, norm_add_sq_real, iso] at h
  linarith only [h]

private lemma shift_pairing (Ω r c : ℝ) (f g : S) :
    inner ℝ (emb (magneticTranslate Ω r f)) (emb (magneticTranslate Ω r (g + c • f))) =
      inner ℝ (emb f) (emb g) + c * ‖emb f‖ ^ 2 := by
  rw [iso_inner, map_add, map_smul, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]

@[local simp] private lemma emb_zero : (0 : S).toLp 2 volume = 0 := emb.map_zero

private lemma origin_pair (A : S → S) (hA : A 0 = 0) (f g : S) :
    pair (packets f g) (fun i => A (packets f g i)) =
      inner ℝ (emb f) (emb (A f)) + inner ℝ (emb g) (emb (A g)) := by
  simp [pair, packets, Fin.sum_univ_three, hA, emb]

private lemma mirror_pair (A : S → S) (hA : A 0 = 0) (f g : S) (h : ∀ x, g x = f (-x))
    (ha : ∀ x, A g x = - A f (-x)) :
    pair (packets f g) (fun i => A (packets f g i)) = 0 := by
  rw [origin_pair _ hA]
  change inner ℝ (f.toLp 2 volume) ((A f).toLp 2 volume) +
    inner ℝ (g.toLp 2 volume) ((A g).toLp 2 volume) = 0
  rw [pair_lp, pair_lp]
  simp_rw [h, ha, inner_neg_right, integral_neg]
  rw [integral_neg_eq_self (fun x => inner ℝ (f x) (A f x))]
  exact add_neg_cancel _

private lemma mirror_first (g h : S) (he : ∀ x, h x = g (-x)) (j : Spin) :
    DipolarCenterOfMass.firstMoment j (packets g h) = 0 ∧
      DipolarCenterOfMass.totalMomentum j (packets g h) = 0 := by
  constructor
  · apply mirror_pair (position j) (by simp [position]) _ _ he
    intro x
    simp [position_apply, he]
  · apply mirror_pair (momentum j) (by simp [momentum]) _ _ he
    intro x
    have hd := (g.differentiable (-x)).hasFDerivAt.comp x (hasFDerivAt_id x).neg
    have hfun : (h : Wave → ℂ) = (g : Wave → ℂ) ∘ Neg.neg := funext he
    rw [← hfun] at hd
    simp [momentum, lineDerivOp_apply_eq_fderiv, hd.fderiv]

private lemma equal_first (Ω r : ℝ) (g h : S) (hm : ‖emb g‖ = ‖emb h‖) (j : Spin) :
    DipolarCenterOfMass.firstMoment j (displacedPair Ω r g h) =
      DipolarCenterOfMass.firstMoment j (packets g h) ∧
    DipolarCenterOfMass.totalMomentum j (displacedPair Ω r g h) =
      DipolarCenterOfMass.totalMomentum j (packets g h) := by
  have hx : position j 0 = 0 := by simp [position]
  have hp : momentum j 0 = 0 := by simp [momentum]
  constructor
  · simp only [DipolarCenterOfMass.firstMoment, displacedPair, origin_pair _ hx, X_shift,
      shift_pairing, hm]
    ring
  · simp only [DipolarCenterOfMass.totalMomentum, displacedPair, origin_pair _ hp, P_shift,
      shift_pairing, hm]
    ring

private lemma packet_mass (g h : S) : particleNumber (packets g h) = ‖emb g‖ ^ 2 + ‖emb h‖ ^ 2 := by
  simp [particleNumber, packets, Fin.sum_univ_three, emb]

private lemma kinetic_packets (ω : ℝ) (g h : S) :
    magneticKinetic ω (packets g h) =
      magneticKinetic ω (packets g 0) + magneticKinetic ω (packets 0 h) := by
  simp [magneticKinetic, packets, Fin.sum_univ_three, momentum, position]

private lemma kinetic_displaced (ω Ω r : ℝ) (g h : S) :
    magneticKinetic ω (displacedPair Ω r g h) =
      magneticKinetic ω (shifted Ω r (packets g 0)) +
      magneticKinetic ω (shifted Ω (-r) (packets 0 h)) := by
  have h₁ : shifted Ω r (packets g 0) = packets (magneticTranslate Ω r g) 0 := by
    funext i
    fin_cases i <;> simp [shifted, packets]
  have h₂ : shifted Ω (-r) (packets 0 h) = packets 0 (magneticTranslate Ω (-r) h) := by
    funext i
    fin_cases i <;> simp [shifted, packets]
  rw [h₁, h₂]
  exact kinetic_packets ..

private def localPacket (d : Drive) (g : S) (x : Wave) :=
  (d.trap 2 * x 2) ^ 2 / 2 * ‖g x‖ ^ 2 + d.densityContact / 2 * ‖g x‖ ^ 4

private lemma integrable_localPacket (d : Drive) (g : S) : Integrable (localPacket d g) := by
  have h₁ := (integrable_pair (position 2 g) (position 2 g)).const_mul (d.trap 2 ^ 2 / 2)
  have h₂ := ((g.memLp (4 : ℕ) volume).integrable_norm_pow (by decide)).const_mul
    (d.densityContact / 2)
  convert h₁.add h₂ using 1
  funext x
  simp [localPacket, position_apply, mul_pow, sq_abs]
  ring

private lemma packet_spin_zero (g h : S) (hd : ∀ x, g x = 0 ∨ h x = 0) (b : Spin) (x : Wave) :
    spin (asWave (packets g h)) x b = 0 := by
  rcases hd x with hx | hx <;> fin_cases b <;>
    simp [asWave, packets, spin, DipolarSpinor.spinDensity, DipolarSpinor.spinOne, dotProduct,
      Matrix.mulVec, Fin.sum_univ_three, hx]

private lemma packet_local (d : Drive) (Ω : ℝ) (hax : d.trap 1 = d.trap 0)
    (hcrit : |Ω| = d.trap 0) (g h : S) (hd : ∀ x, g x = 0 ∨ h x = 0) (x : Wave) :
    stored (reference d) (asWave (packets g h)) x -
      Ω ^ 2 * transverse 1 x * density (asWave (packets g h)) x =
      localPacket d g x + localPacket d h x := by
  rcases hd x with hx | hx <;>
    simp [stored, reference, trap, density, singlet, asWave, packets, Fin.sum_univ_three,
      hx, transverse, localPacket, hax, ← hcrit, mul_pow, sq_abs, norm_pow] <;> ring

private lemma criticalEnergy_packets (d : Drive) (Ω t : ℝ) (hax : d.trap 1 = d.trap 0)
    (hcrit : |Ω| = d.trap 0) (g h : S) (hd : ∀ x, g x = 0 ∨ h x = 0) :
    criticalEnergy d Ω t (packets g h) = magneticKinetic Ω (packets g h) +
      (∫ x, localPacket d g x) + ∫ x, localPacket d h x := by
  have hhat k b : spinHat (packets g h) k b = 0 := by
    simp only [spinHat, packet_spin_zero g h hd, Complex.ofReal_zero]
    rw [Real.fourier_eq]
    simp
  unfold criticalEnergy
  change _ + (∫ x, stored _ (asWave _) x - Ω ^ 2 * transverse 1 x * density (asWave _) x) +
    _ + (∑ b, _ * ∫ x, spin (asWave _) x b) - _ * (∫ x, spin (asWave _) x 2) = _
  simp_rw [packet_local d Ω hax hcrit g h hd, packet_spin_zero g h hd, hhat]
  rw [integral_add (integrable_localPacket d g) (integrable_localPacket d h)]
  simp [add_assoc]

private lemma integral_localPacket_shift (d : Drive) (Ω r : ℝ) (g : S) :
    (∫ x, localPacket d (magneticTranslate Ω r g) x) = ∫ x, localPacket d g x := by
  have he x : localPacket d (magneticTranslate Ω r g) x = localPacket d g (x - r • axis 0) := by
    simp [localPacket, magneticTranslate_apply, axis, Complex.norm_exp]
  simp_rw [he]
  exact integral_sub_right_eq_self _ _

/-- Opposite magnetic translations of disjoint axial packets retain the same first moments.
Their mass, critical energy and both components of their first-moment data stay fixed even as
the internal laboratory kinetic energy tends to infinity. -/
private lemma pair_family (d : Drive) (Ω t : ℝ) (hΩ : Ω ≠ 0) (hax : d.trap 1 = d.trap 0)
    (hcrit : |Ω| = d.trap 0) (g h : S) (hm : ‖emb g‖ = ‖emb h‖) (hg : 0 < ‖emb g‖)
    (hd : ∀ x y : Wave, x 2 = y 2 → g x = 0 ∨ h y = 0) :
    (∀ r, particleNumber (displacedPair Ω r g h) = particleNumber (packets g h) ∧
      criticalEnergy d Ω t (displacedPair Ω r g h) = criticalEnergy d Ω t (packets g h) ∧
      ∀ j, DipolarCenterOfMass.firstMoment j (displacedPair Ω r g h) =
          DipolarCenterOfMass.firstMoment j (packets g h) ∧
        DipolarCenterOfMass.totalMomentum j (displacedPair Ω r g h) =
          DipolarCenterOfMass.totalMomentum j (packets g h)) ∧
      Tendsto (fun r : ℝ => magneticKinetic 0 (displacedPair Ω r g h)) atTop atTop := by
  constructor
  · intro r
    refine ⟨?_, ?_, equal_first Ω r g h hm⟩
    · simp only [displacedPair, packet_mass, iso]
    · have hr x : magneticTranslate Ω r g x = 0 ∨ magneticTranslate Ω (-r) h x = 0 := by
        rcases hd (x - r • axis 0) (x - (-r) • axis 0) (by simp [axis]) with hg | hh
        · left; simp [magneticTranslate_apply, hg]
        · right; rw [magneticTranslate_apply, hh, mul_zero]
      simp only [displacedPair, criticalEnergy_packets d Ω t hax hcrit _ _ hr,
        criticalEnergy_packets d Ω t hax hcrit _ _ (fun x => hd x x rfl),
        integral_localPacket_shift]
      rw [show magneticKinetic Ω (packets (magneticTranslate Ω r g) (magneticTranslate Ω (-r) h)) =
        _ from kinetic_displaced Ω Ω r g h, magneticKinetic_translate, magneticKinetic_translate,
        ← kinetic_packets]
  · have hN : 0 < particleNumber (packets g 0) := by rw [packet_mass]; positivity
    apply tendsto_atTop_mono _ (laboratoryKinetic_tendsto Ω hΩ (packets g 0) hN)
    intro r
    rw [kinetic_displaced]
    exact le_add_of_nonneg_right (magneticKinetic_nonneg ..)

private lemma separated_packets (N : ℝ) (hN : 0 < N) : ∃ g h : S,
    particleNumber (packets g h) = N ∧ ‖emb g‖ = ‖emb h‖ ∧ 0 < ‖emb g‖ ∧
      (∀ x, h x = g (-x)) ∧ ∀ x y : Wave, x 2 = y 2 → g x = 0 ∨ h y = 0 := by
  let b : ContDiffBump (0 : Wave) := ⟨1, 2, one_pos, one_lt_two⟩
  let f : S := (b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hf (x : Wave) : f x = (b x : ℂ) := rfl
  have hp : 0 < ‖emb f‖ := by
    apply norm_pos_iff.mpr
    intro he
    have hz : f = 0 := SchwartzMap.injective_toLp 2 volume (he.trans emb_zero.symm)
    have h0 := congrArg (fun F : S => F (0 : Wave)) hz
    simp [hf, b.one_of_mem_closedBall (by simp [b] : (0 : Wave) ∈ Metric.closedBall 0 b.rIn)] at h0
  let c := Real.sqrt (N / 2) / ‖emb f‖
  have hc : 0 < c := div_pos (Real.sqrt_pos.mpr (by positivity)) hp
  let τ := fun a : ℝ => phaseSpaceTranslate (a • axis 2) (0 : Wave →L[ℝ] ℝ) (c • f)
  have hnorm (a : ℝ) : ‖emb (τ a)‖ = Real.sqrt (N / 2) := by
    change ‖(phaseSpaceTranslate _ _ _).toLp 2 volume‖ = _
    rw [norm_toLp_phaseSpaceTranslate]
    change ‖emb (c • f)‖ = _
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc, div_mul_cancel₀ _ hp.ne']
  refine ⟨τ 3, τ (-3), ?_, (hnorm _).trans (hnorm _).symm, (hnorm _).symm ▸
    Real.sqrt_pos.mpr (by positivity), ?_, ?_⟩
  · rw [packet_mass, hnorm, hnorm, Real.sq_sqrt (by positivity)]
    ring
  · intro x
    have he : -x - (3 : ℝ) • axis 2 = -(x - (-3 : ℝ) • axis 2) := by module
    simp only [τ, phaseSpaceTranslate_apply, zero_apply, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, one_mul, smul_apply, hf, he, b.neg]
  · intro x y hxy
    have hz (a : ℝ) (z : Wave) (hfar : 2 ≤ |z 2 - a|) : τ a z = 0 := by
      have hle := PiLp.norm_apply_le (z - a • axis 2) 2
      have hb : b (z - a • axis 2) = 0 := b.zero_of_le_dist (by
        rw [dist_zero_right]
        exact hfar.trans (by simpa [axis, Real.norm_eq_abs] using hle))
      simp [τ, phaseSpaceTranslate_apply, hf, hb]
    by_cases hx : x 2 ≤ 0
    · left; apply hz; exact le_trans (by linarith) (neg_le_abs _)
    · right; apply hz; exact le_trans (by linarith) (le_abs_self _)

/-- At every prescribed positive particle number there is a level of the exact critical Jacobi
energy with unbounded laboratory kinetic energy even at zero center of mass and total momentum. -/
lemma exists_unbounded_fixed_moments (d : Drive) (Ω t N : ℝ) (hN : 0 < N) (hΩ : Ω ≠ 0)
    (hax : d.trap 1 = d.trap 0) (hcrit : |Ω| = d.trap 0) :
    ∃ J : ℝ, ∀ R : ℝ, ∃ g : Spin → S, particleNumber g = N ∧ criticalEnergy d Ω t g = J ∧
      (∀ j, DipolarCenterOfMass.firstMoment j g = 0 ∧ DipolarCenterOfMass.totalMomentum j g = 0) ∧
      R < magneticKinetic 0 g := by
  obtain ⟨g, h, hn, hm, hg, he, hd⟩ := separated_packets N hN
  obtain ⟨hf, hlim⟩ := pair_family d Ω t hΩ hax hcrit g h hm hg hd
  refine ⟨criticalEnergy d Ω t (packets g h), fun R => ?_⟩
  obtain ⟨r, hr⟩ := (hlim.eventually (eventually_gt_atTop R)).exists
  exact ⟨_, (hf r).1.trans hn, (hf r).2.1, fun j =>
    ⟨((hf r).2.2 j).1.trans (mirror_first g h he j).1,
     ((hf r).2.2 j).2.trans (mirror_first g h he j).2⟩, hr⟩

end ColdAtoms.DipolarMagneticTranslation
