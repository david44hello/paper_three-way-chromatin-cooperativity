-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Proofs.ChiSq
public import ChromatinGCI.Proofs.Bridge
public import ChromatinGCI.Proofs.Thm6Algebra
public import ChromatinGCI.Main.Quantile
public import ChromatinGCI.Main.BlockMoments
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Theorem 6(2): Gaussian blocks and reweighted alternatives -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction

noncomputable section

set_option maxHeartbeats 800000

namespace ChromatinGCI

attribute [local instance] Classical.propDecidable

/-! ## The four-cell likelihood -/

private def blockW10 (p Δ : ℝ) : ℝ :=
  (p - (1 - Δ) * p ^ 2) / (p * (1 - p))

private def blockW00 (p Δ : ℝ) : ℝ :=
  (1 - 2 * p + (1 - Δ) * p ^ 2) / (1 - p) ^ 2

private def blockBound (p Δ : ℝ) : ℝ :=
  max (1 - Δ) (max (blockW10 p Δ) (blockW00 p Δ))

private def blockLikelihood {N d K : ℕ} (R p Δ : ℝ)
    (t : Fin K → Fin 3 → Fin N) (s : Fin K) (x : Config N d) : ℝ := by
  classical
  exact
    if x ∈ ballEvent (t s 0) (t s 1) R then
      if x ∈ ballEvent (t s 1) (t s 2) R then
        1 - Δ
      else
        blockW10 p Δ
    else
      if x ∈ ballEvent (t s 1) (t s 2) R then
        blockW10 p Δ
      else
        blockW00 p Δ

private theorem block_weights_pos {p Δ : ℝ}
    (hp : p ∈ Ioc (0 : ℝ) (1 / 4))
    (hΔ : Δ ∈ Ioc (0 : ℝ) (1 / 2)) :
    0 < 1 - Δ ∧ 0 < blockW10 p Δ ∧ 0 < blockW00 p Δ := by
  obtain ⟨h11, h10, h00, hrest⟩ :=
    thm6_2_weights_proof p Δ hp.1 hp.2 hΔ.1 hΔ.2
  have hq : 0 < 1 - p := by
    linarith [hp.2]
  refine ⟨by linarith [hΔ.2], ?_, ?_⟩
  · exact div_pos h10 (mul_pos hp.1 hq)
  · exact div_pos h00 (pow_pos hq 2)

private theorem block_measurableSet_ballEvent {N d : ℕ}
    (i j : Fin N) (R : ℝ) :
    MeasurableSet (ballEvent (d := d) i j R) := by
  change MeasurableSet {x : Config N d | ‖x i - x j‖ ≤ R}
  exact
    (isClosed_le
      (((continuous_apply i).sub (continuous_apply j)).norm)
      continuous_const).measurableSet

private theorem blockLikelihood_measurable {N d K : ℕ}
    (R p Δ : ℝ) (t : Fin K → Fin 3 → Fin N) (s : Fin K) :
    Measurable (blockLikelihood (d := d) R p Δ t s) := by
  classical
  unfold blockLikelihood
  apply Measurable.ite
    (block_measurableSet_ballEvent (d := d) (t s 0) (t s 1) R)
  · exact Measurable.ite
      (block_measurableSet_ballEvent (d := d) (t s 1) (t s 2) R)
      measurable_const measurable_const
  · exact Measurable.ite
      (block_measurableSet_ballEvent (d := d) (t s 1) (t s 2) R)
      measurable_const measurable_const

private theorem blockLikelihood_pos {N d K : ℕ}
    {R p Δ : ℝ}
    (hp : p ∈ Ioc (0 : ℝ) (1 / 4))
    (hΔ : Δ ∈ Ioc (0 : ℝ) (1 / 2))
    (t : Fin K → Fin 3 → Fin N) (s : Fin K) (x : Config N d) :
    0 < blockLikelihood R p Δ t s x := by
  classical
  have hw := block_weights_pos hp hΔ
  unfold blockLikelihood
  split_ifs
  · exact hw.1
  · exact hw.2.1
  · exact hw.2.1
  · exact hw.2.2

private theorem blockLikelihood_le {N d K : ℕ}
    (R p Δ : ℝ) (t : Fin K → Fin 3 → Fin N)
    (s : Fin K) (x : Config N d) :
    blockLikelihood R p Δ t s x ≤ blockBound p Δ := by
  classical
  unfold blockLikelihood blockBound
  split_ifs
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- The likelihood is a centered product perturbation of the constant one.
This form separates the two contact coordinates for independence arguments. -/
private theorem blockLikelihood_centered_formula {N d K : ℕ}
    {R p Δ : ℝ}
    (hp : p ∈ Ioc (0 : ℝ) (1 / 4))
    (t : Fin K → Fin 3 → Fin N) (s : Fin K) (x : Config N d) :
    blockLikelihood R p Δ t s x =
      1 - Δ / (1 - p) ^ 2 *
        (contactVec R x (t s 0) (t s 1) - p) *
        (contactVec R x (t s 1) (t s 2) - p) := by
  have hp0 : p ≠ 0 := ne_of_gt hp.1
  have hq0 : 1 - p ≠ 0 := by
    linarith [hp.2]
  by_cases hA : ‖x (t s 0) - x (t s 1)‖ ≤ R <;>
    by_cases hB : ‖x (t s 1) - x (t s 2)‖ ≤ R <;>
    simp [blockLikelihood, contactVec, ballEvent, hA, hB,
      blockW10, blockW00] <;>
    field_simp [hp0, hq0] <;>
    ring

private theorem blockLikelihood_integrable {N d K : ℕ}
    {R p Δ : ℝ}
    (hp : p ∈ Ioc (0 : ℝ) (1 / 4))
    (hΔ : Δ ∈ Ioc (0 : ℝ) (1 / 2))
    (t : Fin K → Fin 3 → Fin N) (s : Fin K)
    (μ : Measure (Config N d)) [IsFiniteMeasure μ] :
    Integrable (blockLikelihood R p Δ t s) μ := by
  refine (integrable_const (blockBound p Δ)).mono'
    (blockLikelihood_measurable R p Δ t s).aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_pos (blockLikelihood_pos hp hΔ t s x)]
  exact blockLikelihood_le R p Δ t s x

/-! ## Calibration of the Gaussian scale -/

private theorem block_scale_exists {d : ℕ} (hd : 1 ≤ d)
    {R p : ℝ} (hR : 0 < R) (hp : p ∈ Ioc (0 : ℝ) (1 / 4)) :
    ∃ σ : ℝ, 0 < σ ∧ chiSqCDF d (R ^ 2 / σ ^ 2) = p := by
  have hp' : p ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hp.1, ?_⟩
    linarith [hp.2]
  obtain ⟨hq, hF, huniq⟩ := chiSq_quantile_spec hd hp'
  have hcal :
      R ^ 2 / (R / Real.sqrt (chiSqInv d p)) ^ 2 = chiSqInv d p := by
    rw [div_pow, Real.sq_sqrt hq.le]
    field_simp [ne_of_gt hR, ne_of_gt hq] <;> ring
  refine ⟨R / Real.sqrt (chiSqInv d p),
    div_pos hR (Real.sqrt_pos.2 hq), ?_⟩
  rw [hcal]
  exact hF

/-- Calibration gives the desired probability for a scaled standard Gaussian
coordinate. This does not require any product-law or independence argument. -/
private theorem block_scaled_ball_probability {d : ℕ}
    {R p σ : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    (hcal : chiSqCDF d (R ^ 2 / σ ^ 2) = p) :
    (stdGaussian (Space d)).real {z : Space d | ‖σ • z‖ ≤ R} = p := by
  have hσsq : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hset :
      {z : Space d | ‖σ • z‖ ≤ R} =
        {z : Space d | ‖z‖ ^ 2 ≤ R ^ 2 / σ ^ 2} := by
    ext z
    change ‖σ • z‖ ≤ R ↔ ‖z‖ ^ 2 ≤ R ^ 2 / σ ^ 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
    constructor
    · intro hz
      apply (le_div_iff₀ hσsq).2
      calc
        ‖z‖ ^ 2 * σ ^ 2 = (σ * ‖z‖) ^ 2 := by ring
        _ ≤ R ^ 2 :=
          (sq_le_sq₀ (mul_nonneg hσ.le (norm_nonneg z)) hR.le).2 hz
    · intro hz
      apply (sq_le_sq₀ (mul_nonneg hσ.le (norm_nonneg z)) hR.le).1
      calc
        (σ * ‖z‖) ^ 2 = ‖z‖ ^ 2 * σ ^ 2 := by ring
        _ ≤ R ^ 2 := (le_div_iff₀ hσsq).1 hz
  rw [hset]
  exact hcal

/-! ## The block linear change of coordinates -/

/-- A locus is a flank if it is the first or third member of a block. -/
private def blockFlank {N K : ℕ}
    (t : Fin K → Fin 3 → Fin N) (m : Fin N) : Prop :=
  ∃ s : Fin K, m = t s 0 ∨ m = t s 2

/-- Hinges and unused loci are unchanged; a flank becomes its hinge plus
`σ` times its own independent coordinate. -/
private def blockForward {N d K : ℕ} (σ : ℝ)
    (t : Fin K → Fin 3 → Fin N) :
    Config N d →L[ℝ] Config N d := by
  classical
  exact ContinuousLinearMap.pi fun m =>
    if h : blockFlank t m then
      (ContinuousLinearMap.proj (t (Classical.choose h) 1) :
        Config N d →L[ℝ] Space d) +
        σ • (ContinuousLinearMap.proj m : Config N d →L[ℝ] Space d)
    else
      (ContinuousLinearMap.proj m : Config N d →L[ℝ] Space d)

private def blockBackward {N d K : ℕ} (σ : ℝ)
    (t : Fin K → Fin 3 → Fin N) :
    Config N d →L[ℝ] Config N d := by
  classical
  exact ContinuousLinearMap.pi fun m =>
    if h : blockFlank t m then
      σ⁻¹ •
        ((ContinuousLinearMap.proj m : Config N d →L[ℝ] Space d) -
          (ContinuousLinearMap.proj (t (Classical.choose h) 1) :
            Config N d →L[ℝ] Space d))
    else
      (ContinuousLinearMap.proj m : Config N d →L[ℝ] Space d)

private theorem blockForward_apply {N d K : ℕ} (σ : ℝ)
    (t : Fin K → Fin 3 → Fin N) (z : Config N d) (m : Fin N) :
    blockForward σ t z m =
      if h : blockFlank t m then
        z (t (Classical.choose h) 1) + σ • z m
      else
        z m := by
  classical
  by_cases h : blockFlank t m <;> simp [blockForward, h]

private theorem blockBackward_apply {N d K : ℕ} (σ : ℝ)
    (t : Fin K → Fin 3 → Fin N) (z : Config N d) (m : Fin N) :
    blockBackward σ t z m =
      if h : blockFlank t m then
        σ⁻¹ • (z m - z (t (Classical.choose h) 1))
      else
        z m := by
  classical
  by_cases h : blockFlank t m <;> simp [blockBackward, h]

private theorem block_hinge_not_flank {N K : ℕ}
    (t : Fin K → Fin 3 → Fin N)
    (ht : Function.Injective (Function.uncurry t)) (s : Fin K) :
    ¬ blockFlank t (t s 1) := by
  rintro ⟨r, h | h⟩
  · have hh : (s, (1 : Fin 3)) = (r, (0 : Fin 3)) := ht h
    have he : (1 : Fin 3) = 0 := congrArg Prod.snd hh
    exact (by decide : (1 : Fin 3) ≠ 0) he
  · have hh : (s, (1 : Fin 3)) = (r, (2 : Fin 3)) := ht h
    have he : (1 : Fin 3) = 2 := congrArg Prod.snd hh
    exact (by decide : (1 : Fin 3) ≠ 2) he

private theorem block_owner_eq {N K : ℕ}
    (t : Fin K → Fin 3 → Fin N)
    (ht : Function.Injective (Function.uncurry t))
    (s : Fin K) (a : Fin 3) (h : blockFlank t (t s a)) :
    Classical.choose h = s := by
  rcases Classical.choose_spec h with h0 | h2
  · have hh : (s, a) = (Classical.choose h, (0 : Fin 3)) := ht h0
    exact (congrArg Prod.fst hh).symm
  · have hh : (s, a) = (Classical.choose h, (2 : Fin 3)) := ht h2
    exact (congrArg Prod.fst hh).symm

private theorem blockForward_hinge {N d K : ℕ} (σ : ℝ)
    (t : Fin K → Fin 3 → Fin N)
    (ht : Function.Injective (Function.uncurry t))
    (s : Fin K) (z : Config N d) :
    blockForward σ t z (t s 1) = z (t s 1) := by
  rw [blockForward_apply, dif_neg (block_hinge_not_flank t ht s)]

private theorem blockBackward_hinge {N d K : ℕ} (σ : ℝ)
    (t : Fin K → Fin 3 → Fin N)
    (ht : Function.Injective (Function.uncurry t))
    (s : Fin K) (z : Config N d) :
    blockBackward σ t z (t s 1) = z (t s 1) := by
  rw [blockBackward_apply, dif_neg (block_hinge_not_flank t ht s)]

private theorem blockForward_flank {N d K : ℕ} (σ : ℝ)
    (t : Fin K → Fin 3 → Fin N)
    (ht : Function.Injective (Function.uncurry t))
    (s : Fin K) (a : Fin 3) (ha : a = 0 ∨ a = 2) (z : Config N d) :
    blockForward σ t z (t s a) = z (t s 1) + σ • z (t s a) := by
  have h : blockFlank t (t s a) := by
    refine ⟨s, ?_⟩
    rcases ha with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [blockForward_apply, dif_pos h, block_owner_eq t ht s a h]

private theorem blockBackward_forward {N d K : ℕ} (σ : ℝ)
    (t : Fin K → Fin 3 → Fin N) (hσ : 0 < σ)
    (ht : Function.Injective (Function.uncurry t)) (z : Config N d) :
    blockBackward σ t (blockForward σ t z) = z := by
  classical
  funext m
  rw [blockBackward_apply]
  by_cases h : blockFlank t m
  · rw [dif_pos h, blockForward_hinge σ t ht (Classical.choose h),
      blockForward_apply, dif_pos h]
    simp only [add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ (ne_of_gt hσ), one_smul]
  · rw [dif_neg h, blockForward_apply, dif_neg h]

private theorem blockForward_backward {N d K : ℕ} (σ : ℝ)
    (t : Fin K → Fin 3 → Fin N) (hσ : 0 < σ)
    (ht : Function.Injective (Function.uncurry t)) (z : Config N d) :
    blockForward σ t (blockBackward σ t z) = z := by
  classical
  funext m
  rw [blockForward_apply]
  by_cases h : blockFlank t m
  · rw [dif_pos h, blockBackward_hinge σ t ht (Classical.choose h),
      blockBackward_apply, dif_pos h]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hσ), one_smul]
    abel
  · rw [dif_neg h, blockBackward_apply, dif_neg h]

/-- The block change of coordinates is an invertible continuous linear map. -/
private def blockLinearEquiv {N d K : ℕ} (σ : ℝ)
    (t : Fin K → Fin 3 → Fin N) (hσ : 0 < σ)
    (ht : Function.Injective (Function.uncurry t)) :
    Config N d ≃L[ℝ] Config N d :=
  { toLinearEquiv :=
      { toLinearMap := (blockForward (d := d) σ t).toLinearMap
        invFun := blockBackward σ t
        left_inv := fun z => blockBackward_forward σ t hσ ht z
        right_inv := fun z => blockForward_backward σ t hσ ht z }
    continuous_toFun := (blockForward σ t).continuous
    continuous_invFun := (blockBackward σ t).continuous }

private theorem blockForward_sub_left {N d K : ℕ} (σ : ℝ)
    (t : Fin K → Fin 3 → Fin N)
    (ht : Function.Injective (Function.uncurry t))
    (s : Fin K) (z : Config N d) :
    blockForward σ t z (t s 0) - blockForward σ t z (t s 1) =
      σ • z (t s 0) := by
  rw [blockForward_flank σ t ht s 0 (Or.inl rfl),
    blockForward_hinge σ t ht s]
  exact add_sub_cancel_left _ _

private theorem blockForward_sub_right {N d K : ℕ} (σ : ℝ)
    (t : Fin K → Fin 3 → Fin N)
    (ht : Function.Injective (Function.uncurry t))
    (s : Fin K) (z : Config N d) :
    blockForward σ t z (t s 1) - blockForward σ t z (t s 2) =
      -(σ • z (t s 2)) := by
  rw [blockForward_hinge σ t ht s,
    blockForward_flank σ t ht s 2 (Or.inr rfl)]
  simp only [sub_add_eq_sub_sub, sub_self, zero_sub]

/-! ## The explicit law and its calibrated pair marginals -/

private def blockLaw {N d K : ℕ} (σ : ℝ)
    (t : Fin K → Fin 3 → Fin N) : Measure (Config N d) :=
  (Measure.pi fun _ : Fin N => stdGaussian (Space d)).map (blockForward σ t)

private theorem blockLaw_isProbabilityMeasure {N d K : ℕ} (σ : ℝ)
    (t : Fin K → Fin 3 → Fin N) :
    IsProbabilityMeasure (blockLaw (d := d) σ t) := by
  constructor
  change
    ((Measure.pi fun _ : Fin N => stdGaussian (Space d)).map
      (blockForward σ t)) univ = 1
  rw [Measure.map_apply (blockForward σ t).continuous.measurable
    MeasurableSet.univ]
  simp

/-- The contact indicator of one scaled vector. -/
private def blockI {d : ℕ} (R σ : ℝ) (x : Space d) : ℝ :=
  {x : Space d | ‖σ • x‖ ≤ R}.indicator 1 x

private theorem blockI_set_measurable {d : ℕ} (R σ : ℝ) :
    MeasurableSet {x : Space d | ‖σ • x‖ ≤ R} :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

private theorem blockI_measurable {d : ℕ} (R σ : ℝ) : Measurable (blockI (d := d) R σ) :=
  measurable_one.indicator (blockI_set_measurable R σ)

private theorem blockI_cases {d : ℕ} (R σ : ℝ) (x : Space d) :
    blockI R σ x = 0 ∨ blockI R σ x = 1 := by
  unfold blockI
  by_cases h : x ∈ {x : Space d | ‖σ • x‖ ≤ R}
  · exact Or.inr (by rw [indicator_of_mem h]; rfl)
  · exact Or.inl (indicator_of_notMem h _)

private theorem blockI_integral {d : ℕ} {R p σ : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    (hcal : chiSqCDF d (R ^ 2 / σ ^ 2) = p) :
    ∫ x, blockI R σ x ∂stdGaussian (Space d) = p := by
  unfold blockI
  rw [integral_indicator_one (blockI_set_measurable R σ)]
  exact block_scaled_ball_probability hR hσ hcal

private theorem blockI_integrable {d : ℕ} (R σ : ℝ) :
    Integrable (blockI (d := d) R σ) (stdGaussian (Space d)) :=
  Integrable.of_bound (blockI_measurable R σ).aestronglyMeasurable 1 (.of_forall fun x => by
    rcases blockI_cases R σ x with h | h <;> rw [h] <;> norm_num)

/-- Integrals of affine functions of the indicator. -/
private theorem blockI_affine {d : ℕ} {R p σ : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    (hcal : chiSqCDF d (R ^ 2 / σ ^ 2) = p) (u v : ℝ) :
    ∫ x, (u * blockI R σ x + v) ∂stdGaussian (Space d) = u * p + v := by
  rw [integral_add ((blockI_integrable R σ).const_mul u) (integrable_const v), integral_const_mul,
    blockI_integral hR hσ hcal, integral_const, probReal_univ, one_smul]

private theorem blockLaw_eq {N d K : ℕ} (σ : ℝ) (t : Fin K → Fin 3 → Fin N) :
    blockLaw (d := d) σ t = (gaussVectors N d).map (blockForward σ t) := rfl

private theorem contact_left {N d K : ℕ} (σ R : ℝ) (t : Fin K → Fin 3 → Fin N)
    (ht : Function.Injective (Function.uncurry t)) (s : Fin K) (z : Config N d) :
    contactVec R (blockForward σ t z) (t s 0) (t s 1) = blockI R σ (z (t s 0)) := by
  unfold contactVec blockI
  rw [blockForward_sub_left σ t ht s z, indicator_apply]
  rfl

private theorem contact_right {N d K : ℕ} (σ R : ℝ) (t : Fin K → Fin 3 → Fin N)
    (ht : Function.Injective (Function.uncurry t)) (s : Fin K) (z : Config N d) :
    contactVec R (blockForward σ t z) (t s 1) (t s 2) = blockI R σ (z (t s 2)) := by
  unfold contactVec blockI
  rw [blockForward_sub_right σ t ht s z, norm_neg, indicator_apply]
  rfl

/-- The likelihood in terms of the independent vectors. -/
private theorem blockLikelihood_forward {N d K : ℕ} {R p Δ σ : ℝ} (hp : p ∈ Ioc (0 : ℝ) (1 / 4))
    (t : Fin K → Fin 3 → Fin N) (ht : Function.Injective (Function.uncurry t)) (s : Fin K)
    (z : Config N d) :
    blockLikelihood R p Δ t s (blockForward σ t z) =
      1 - Δ / (1 - p) ^ 2 * (blockI R σ (z (t s 0)) - p) * (blockI R σ (z (t s 2)) - p) := by
  rw [blockLikelihood_centered_formula hp t s, contact_left σ R t ht s, contact_right σ R t ht s]

private theorem blockI_eval_measurable {N d : ℕ} (R σ : ℝ) (a : Fin N) :
    Measurable fun z : Config N d => blockI R σ (z a) :=
  (blockI_measurable R σ).comp (measurable_pi_apply a)

/-- Bounded measurable functions of the vectors are integrable. -/
private theorem gaussVectors_integrable {N d : ℕ} {F : Config N d → ℝ} (hF : Measurable F) (C : ℝ)
    (hC : ∀ z, |F z| ≤ C) : Integrable F (gaussVectors N d) :=
  Integrable.of_bound hF.aestronglyMeasurable C (.of_forall hC)

private theorem centered_abs_le {d : ℕ} {R p σ : ℝ} (hp : p ∈ Ioc (0 : ℝ) (1 / 4)) (x : Space d) :
    |blockI R σ x - p| ≤ 1 := by
  rcases blockI_cases R σ x with h | h <;> rw [h, abs_le] <;> constructor <;>
    linarith [hp.1, hp.2]

private theorem pair_centered_integrable {N d : ℕ} {R p σ : ℝ} (hp : p ∈ Ioc (0 : ℝ) (1 / 4))
    (a b : Fin N) : Integrable (fun z : Config N d =>
      (blockI R σ (z a) - p) * (blockI R σ (z b) - p)) (gaussVectors N d) := by
  refine gaussVectors_integrable (((blockI_eval_measurable R σ a).sub_const p).mul
    ((blockI_eval_measurable R σ b).sub_const p)) 1 fun z => ?_
  rw [abs_mul]
  exact mul_le_one₀ (centered_abs_le hp _) (abs_nonneg _) (centered_abs_le hp _)

private theorem centered_mean {d : ℕ} {R p σ : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    (hcal : chiSqCDF d (R ^ 2 / σ ^ 2) = p) :
    ∫ x, (blockI R σ x - p) ∂stdGaussian (Space d) = 0 := by
  have h := blockI_affine (d := d) hR hσ hcal 1 (-p)
  simp only [one_mul, ← sub_eq_add_neg, sub_self] at h
  exact h

private theorem centered_square {d : ℕ} {R p σ : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    (hcal : chiSqCDF d (R ^ 2 / σ ^ 2) = p) :
    ∫ x, (blockI R σ x - p) ^ 2 ∂stdGaussian (Space d) = p * (1 - p) := by
  have h1 : ∀ x : Space d, (blockI R σ x - p) ^ 2 = (1 - 2 * p) * blockI R σ x + p ^ 2 := by
    intro x
    rcases blockI_cases R σ x with h | h <;> rw [h] <;> ring
  simp only [h1]
  rw [blockI_affine hR hσ hcal]
  ring

section Linear
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {F G H : X → ℝ}

private theorem integral_two (hF : Integrable F μ) (hG : Integrable G μ) (c : ℝ) :
    ∫ z, (F z - c * G z) ∂μ = (∫ z, F z ∂μ) - c * ∫ z, G z ∂μ :=
  (integral_sub hF (hG.const_mul c)).trans (by rw [integral_const_mul])

private theorem integral_three (hF : Integrable F μ) (hG : Integrable G μ) (c e : ℝ) :
    ∫ z, (1 - c * F z + e * G z) ∂μ = 1 - c * (∫ z, F z ∂μ) + e * ∫ z, G z ∂μ := by
  have h := integral_add ((integrable_const (1 : ℝ)).sub (hF.const_mul c)) (hG.const_mul e)
  refine h.trans ?_
  have h2 := integral_two (integrable_const (1 : ℝ)) hF c
  rw [integral_const, probReal_univ, one_smul] at h2
  rw [integral_const_mul]
  exact congrArg (· + e * ∫ z, G z ∂μ) h2

private theorem integral_four (hF : Integrable F μ) (hG : Integrable G μ) (hH : Integrable H μ)
    (c e : ℝ) : ∫ z, (1 - c * F z - c * G z + e * H z) ∂μ =
      1 - c * (∫ z, F z ∂μ) - c * (∫ z, G z ∂μ) + e * ∫ z, H z ∂μ := by
  have h1 : Integrable (fun z => 1 - c * F z) μ := (integrable_const (1 : ℝ)).sub (hF.const_mul c)
  have h2 := integral_two (integrable_const (1 : ℝ)) hF c
  rw [integral_const, probReal_univ, one_smul] at h2
  have h3 := integral_two h1 hG c
  rw [h2] at h3
  have h4 := integral_add (h1.sub (hG.const_mul c)) (hH.const_mul e)
  refine h4.trans ?_
  rw [integral_const_mul]
  exact congrArg (· + e * ∫ z, H z ∂μ) h3

end Linear

section Moments
variable {N d K : ℕ} {R p Δ σ : ℝ} (hR : 0 < R) (hp : p ∈ Ioc (0 : ℝ) (1 / 4)) (hσ : 0 < σ)
  (hcal : chiSqCDF d (R ^ 2 / σ ^ 2) = p) (t : Fin K → Fin 3 → Fin N)
  (ht : Function.Injective (Function.uncurry t))
include hR hp hσ hcal ht

private theorem flanks_ne (s : Fin K) : t s 0 ≠ t s 2 := fun h => by
  have h1 : (s, (0 : Fin 3)) = (s, 2) := ht h
  have h2 : (0 : Fin 3) = 2 := congrArg Prod.snd h1
  exact absurd h2 (by decide)

private theorem pair_mean (s : Fin K) :
    ∫ z : Config N d, (blockI R σ (z (t s 0)) - p) * (blockI R σ (z (t s 2)) - p)
      ∂gaussVectors N d = 0 := by
  rw [gaussVectors_pair (flanks_ne hR hp hσ hcal t ht s) (fun x => blockI R σ x - p)
    (fun x => blockI R σ x - p), centered_mean hR hσ hcal, zero_mul]

private theorem forward_integral {F : Config N d → ℝ} (hF : Measurable F) :
    ∫ x, F x ∂blockLaw (d := d) σ t = ∫ z, F (blockForward σ t z) ∂gaussVectors N d := by
  rw [blockLaw_eq]
  exact integral_map (blockForward σ t).continuous.measurable.aemeasurable hF.aestronglyMeasurable

private theorem likelihood_mean (r : Fin K) :
    ∫ x, blockLikelihood R p Δ t r x ∂blockLaw (d := d) σ t = 1 := by
  rw [forward_integral hR hp hσ hcal t ht (blockLikelihood_measurable R p Δ t r)]
  simp only [blockLikelihood_forward hp t ht, mul_assoc]
  rw [integral_sub (integrable_const _) ((pair_centered_integrable hp _ _).const_mul _),
    integral_const_mul, pair_mean hR hp hσ hcal t ht, integral_const, probReal_univ, one_smul,
    mul_zero, sub_zero]

private theorem likelihood_square (r : Fin K) :
    ∫ x, blockLikelihood R p Δ t r x * blockLikelihood R p Δ t r x ∂blockLaw (d := d) σ t =
      1 + Δ ^ 2 * p ^ 2 / (1 - p) ^ 2 := by
  have hp1 : (1 - p) ≠ 0 := by linarith [hp.2]
  rw [forward_integral hR hp hσ hcal t ht
    (F := fun x => blockLikelihood R p Δ t r x * blockLikelihood R p Δ t r x)
    ((blockLikelihood_measurable R p Δ t r).mul (blockLikelihood_measurable R p Δ t r))]
  have h1 : ∀ z : Config N d, blockLikelihood R p Δ t r (blockForward σ t z) *
      blockLikelihood R p Δ t r (blockForward σ t z) =
      1 - 2 * (Δ / (1 - p) ^ 2) * ((blockI R σ (z (t r 0)) - p) * (blockI R σ (z (t r 2)) - p)) +
        (Δ / (1 - p) ^ 2) ^ 2 * ((blockI R σ (z (t r 0)) - p) ^ 2 *
          (blockI R σ (z (t r 2)) - p) ^ 2) := by
    intro z
    rw [blockLikelihood_forward hp t ht]
    ring
  have hi : Integrable (fun z : Config N d => (blockI R σ (z (t r 0)) - p) ^ 2 *
      (blockI R σ (z (t r 2)) - p) ^ 2) (gaussVectors N d) := by
    refine gaussVectors_integrable ((((blockI_eval_measurable R σ _).sub_const p).pow_const 2).mul
      (((blockI_eval_measurable R σ _).sub_const p).pow_const 2)) 1 fun z => ?_
    rw [abs_mul, abs_pow, abs_pow]
    exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (centered_abs_le hp _))
      (pow_nonneg (abs_nonneg _) 2) (pow_le_one₀ (abs_nonneg _) (centered_abs_le hp _))
  simp only [h1]
  refine (integral_three (pair_centered_integrable hp _ _) hi _ _).trans ?_
  rw [pair_mean hR hp hσ hcal t ht, gaussVectors_pair (flanks_ne hR hp hσ hcal t ht r)
      (fun x => (blockI R σ x - p) ^ 2) (fun x => (blockI R σ x - p) ^ 2),
    centered_square hR hσ hcal]
  field_simp
  ring

private theorem likelihood_cross {r s : Fin K} (hrs : r ≠ s) :
    ∫ x, blockLikelihood R p Δ t r x * blockLikelihood R p Δ t s x ∂blockLaw (d := d) σ t = 1 := by
  classical
  rw [forward_integral hR hp hσ hcal t ht
    (F := fun x => blockLikelihood R p Δ t r x * blockLikelihood R p Δ t s x)
    ((blockLikelihood_measurable R p Δ t r).mul (blockLikelihood_measurable R p Δ t s))]
  have hinj : ∀ {u v : Fin K × Fin 3}, u ≠ v → t u.1 u.2 ≠ t v.1 v.2 := fun h h' => h (ht h')
  have h02 : t r 0 ≠ t r 2 := hinj (u := (r, 0)) (v := (r, 2)) (by simp)
  have h13 : t s 0 ≠ t s 2 := hinj (u := (s, 0)) (v := (s, 2)) (by simp)
  have ha : t r 0 ≠ t s 0 := hinj (u := (r, 0)) (v := (s, 0)) (by simp [hrs])
  have hb : t r 0 ≠ t s 2 := hinj (u := (r, 0)) (v := (s, 2)) (by simp)
  have hc : t r 2 ≠ t s 0 := hinj (u := (r, 2)) (v := (s, 0)) (by simp)
  have hd : t r 2 ≠ t s 2 := hinj (u := (r, 2)) (v := (s, 2)) (by simp [hrs])
  set S : Finset (Fin N) := {t r 0, t r 2, t s 0, t s 2} with hS
  have hprod : ∀ z : Config N d, ∏ i ∈ S, (blockI R σ (z i) - p) =
      (blockI R σ (z (t r 0)) - p) * ((blockI R σ (z (t r 2)) - p) *
        ((blockI R σ (z (t s 0)) - p) * (blockI R σ (z (t s 2)) - p))) := by
    intro z
    rw [hS, Finset.prod_insert (by simp [h02, ha, hb]), Finset.prod_insert (by simp [hc, hd]),
      Finset.prod_insert (by simp [h13]), Finset.prod_singleton]
  have hquad : ∫ z : Config N d, ∏ i ∈ S, (blockI R σ (z i) - p) ∂gaussVectors N d = 0 :=
    gaussVectors_finset_zero S ⟨t r 0, by simp [hS]⟩ (fun x => blockI R σ x - p)
      (centered_mean hR hσ hcal)
  have hquadi : Integrable (fun z : Config N d => ∏ i ∈ S, (blockI R σ (z i) - p))
      (gaussVectors N d) := by
    refine gaussVectors_integrable (Finset.measurable_fun_prod _ fun i _ =>
      (blockI_eval_measurable R σ i).sub_const p) 1 fun z => ?_
    rw [Finset.abs_prod]
    refine Finset.prod_induction (fun i => |blockI R σ (z i) - p|) (fun y => |y| ≤ 1) ?_ ?_ ?_ |>.trans' (le_abs_self _)
    · intro u v hu hv
      rw [abs_mul]
      exact mul_le_one₀ hu (abs_nonneg _) hv
    · norm_num
    · intro i _
      rw [abs_abs]
      exact centered_abs_le hp _
  have h1 : ∀ z : Config N d, blockLikelihood R p Δ t r (blockForward σ t z) *
      blockLikelihood R p Δ t s (blockForward σ t z) =
      1 - Δ / (1 - p) ^ 2 * ((blockI R σ (z (t r 0)) - p) * (blockI R σ (z (t r 2)) - p)) -
        Δ / (1 - p) ^ 2 * ((blockI R σ (z (t s 0)) - p) * (blockI R σ (z (t s 2)) - p)) +
        (Δ / (1 - p) ^ 2) ^ 2 * ∏ i ∈ S, (blockI R σ (z i) - p) := by
    intro z
    rw [blockLikelihood_forward hp t ht, blockLikelihood_forward hp t ht, hprod]
    ring
  simp only [h1]
  refine (integral_four (pair_centered_integrable hp _ _) (pair_centered_integrable hp _ _)
    hquadi _ _).trans ?_
  rw [pair_mean hR hp hσ hcal t ht, pair_mean hR hp hσ hcal t ht, hquad]
  ring

private theorem blockLaw_null [NeZero N] : blockLaw (d := d) σ t ∈ nullLaws N d := by
  haveI := blockLaw_isProbabilityMeasure (d := d) σ t
  refine ⟨inferInstance, Or.inl ?_⟩
  let D : Config N d →L[ℝ] Config N d := ContinuousLinearMap.pi fun m =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Space d) m -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Space d) 0
  have hD : (diffVec : Config N d → Config N d) = D := by
    funext r m
    rfl
  have h1 : (blockLaw (d := d) σ t).map diffVec =
      (gaussVectors N d).map (D.comp (blockForward σ t)) := by
    rw [hD, blockLaw_eq, Measure.map_map D.continuous.measurable
      (blockForward σ t).continuous.measurable]
    rfl
  rw [h1]
  refine ⟨inferInstance, ?_⟩
  rw [integral_map (D.comp (blockForward σ t)).continuous.measurable.aemeasurable (by fun_prop),
    (D.comp (blockForward σ t)).integral_comp_id_comm IsGaussian.integrable_id, gaussVectors_mean,
    map_zero]

/-- Probabilities under the reweighted law. -/
private theorem alt_real {Δ : ℝ} (hΔ : Δ ∈ Ioc (0 : ℝ) (1 / 2)) (r : Fin K) {E : Set (Config N d)}
    (hE : MeasurableSet E) :
    ((blockLaw (d := d) σ t).withDensity fun x =>
      ENNReal.ofReal (blockLikelihood R p Δ t r x)).real E =
      ∫ x, E.indicator 1 x * blockLikelihood R p Δ t r x ∂blockLaw (d := d) σ t := by
  haveI := blockLaw_isProbabilityMeasure (d := d) σ t
  have hi := blockLikelihood_integrable (R := R) hp hΔ t r (blockLaw (d := d) σ t)
  rw [measureReal_def, withDensity_apply _ hE, ← ofReal_integral_eq_lintegral_ofReal hi.restrict
    (.of_forall fun x => (blockLikelihood_pos hp hΔ t r x).le), ENNReal.toReal_ofReal
      (integral_nonneg fun x => (blockLikelihood_pos hp hΔ t r x).le), ← integral_indicator hE]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ E <;> simp [hx]

private theorem indicator_ball (i j : Fin N) (x : Config N d) :
    (ballEvent i j R).indicator (1 : Config N d → ℝ) x = contactVec R x i j := by
  unfold contactVec
  rw [indicator_apply]
  rfl

private theorem blockLaw_alt {Δ : ℝ} (hΔ : Δ ∈ Ioc (0 : ℝ) (1 / 2)) (r : Fin K) :
    ((blockLaw (d := d) σ t).withDensity fun x =>
      ENNReal.ofReal (blockLikelihood R p Δ t r x)) ∈ altLaws R p Δ t := by
  haveI := blockLaw_isProbabilityMeasure (d := d) σ t
  have hp0 : p ≠ 0 := hp.1.ne'
  have hp1 : (1 - p) ≠ 0 := by linarith [hp.2]
  have hab := flanks_ne hR hp hσ hcal t ht r
  set c := Δ / (1 - p) ^ 2 with hc
  have hEl := block_measurableSet_ballEvent (d := d) (t r 0) (t r 1) R
  have hEr := block_measurableSet_ballEvent (d := d) (t r 1) (t r 2) R
  have hLm := blockLikelihood_measurable (d := d) R p Δ t r
  -- integrals of products of a function of each flank
  have hbd : ∀ {f : ℝ → ℝ} {C : ℝ}, (∀ y, y = 0 ∨ y = 1 → |f y| ≤ C) → ∀ x : Space d,
      |f (blockI R σ x)| ≤ C := fun h x => h _ (blockI_cases R σ x)
  have hprodi : ∀ {f g : ℝ → ℝ}, Measurable f → Measurable g → (∀ y, y = 0 ∨ y = 1 → |f y| ≤ 1) →
      (∀ y, y = 0 ∨ y = 1 → |g y| ≤ 1) → Integrable (fun z : Config N d =>
        f (blockI R σ (z (t r 0))) * g (blockI R σ (z (t r 2)))) (gaussVectors N d) := by
    intro f g hf hg hf1 hg1
    refine gaussVectors_integrable ((hf.comp (blockI_eval_measurable R σ _)).mul
      (hg.comp (blockI_eval_measurable R σ _))) 1 fun z => ?_
    rw [abs_mul]
    exact mul_le_one₀ (hbd hf1 _) (abs_nonneg _) (hbd hg1 _)
  have hmix : ∫ x, blockI R σ x * (blockI R σ x - p) ∂stdGaussian (Space d) = p * (1 - p) := by
    have h1 : ∀ x : Space d, blockI R σ x * (blockI R σ x - p) = (1 - p) * blockI R σ x + 0 := by
      intro x
      rcases blockI_cases R σ x with h | h <;> rw [h] <;> ring
    simp only [h1]
    rw [blockI_affine hR hσ hcal]
    ring
  have hI := blockI_integral (d := d) hR hσ hcal
  have hz := centered_mean (d := d) hR hσ hcal
  have hone : ∫ _ : Space d, (1 : ℝ) ∂stdGaussian (Space d) = 1 := by
    rw [integral_const, probReal_univ, one_smul]
  have b1 : ∀ y : ℝ, y = 0 ∨ y = 1 → |y| ≤ 1 := by rintro y (rfl | rfl) <;> norm_num
  have b2 : ∀ y : ℝ, y = 0 ∨ y = 1 → |y - p| ≤ 1 := by
    rintro y (rfl | rfl) <;> rw [abs_le] <;> constructor <;> linarith [hp.1, hp.2]
  have b3 : ∀ y : ℝ, y = 0 ∨ y = 1 → |y * (y - p)| ≤ 1 := by
    rintro y (rfl | rfl) <;> rw [abs_le] <;> constructor <;> linarith [hp.1, hp.2]
  have b4 : ∀ y : ℝ, y = 0 ∨ y = 1 → |(1 : ℝ)| ≤ 1 := fun _ _ => by norm_num
  -- the left pair probability
  have hleft : pairProb ((blockLaw (d := d) σ t).withDensity fun x =>
      ENNReal.ofReal (blockLikelihood R p Δ t r x)) (t r 0) (t r 1) R = p := by
    rw [pairProb, alt_real hR hp hσ hcal t ht hΔ r hEl, forward_integral hR hp hσ hcal t ht
      (F := fun x => (ballEvent (t r 0) (t r 1) R).indicator 1 x *
        blockLikelihood R p Δ t r x) ((measurable_one.indicator hEl).mul hLm)]
    have h1 : ∀ z : Config N d, (ballEvent (t r 0) (t r 1) R).indicator 1 (blockForward σ t z) *
        blockLikelihood R p Δ t r (blockForward σ t z) =
        blockI R σ (z (t r 0)) * 1 - c * (blockI R σ (z (t r 0)) *
          (blockI R σ (z (t r 0)) - p) * (blockI R σ (z (t r 2)) - p)) := by
      intro z
      rw [indicator_ball hR hp hσ hcal t ht, contact_left σ R t ht, blockLikelihood_forward hp t ht]
      ring
    simp only [h1]
    refine (integral_two (hprodi (f := fun y => y) (g := fun _ => 1) (by fun_prop) (by fun_prop)
      b1 b4) (hprodi (f := fun y => y * (y - p)) (g := fun y => y - p) (by fun_prop) (by fun_prop)
        b3 b2) c).trans ?_
    rw [gaussVectors_pair hab (fun x => blockI R σ x) (fun _ => 1),
      gaussVectors_pair hab (fun x => blockI R σ x * (blockI R σ x - p))
        (fun x => blockI R σ x - p), hI, hone, hz]
    ring
  have hright : pairProb ((blockLaw (d := d) σ t).withDensity fun x =>
      ENNReal.ofReal (blockLikelihood R p Δ t r x)) (t r 1) (t r 2) R = p := by
    rw [pairProb, alt_real hR hp hσ hcal t ht hΔ r hEr, forward_integral hR hp hσ hcal t ht
      (F := fun x => (ballEvent (t r 1) (t r 2) R).indicator 1 x *
        blockLikelihood R p Δ t r x) ((measurable_one.indicator hEr).mul hLm)]
    have h1 : ∀ z : Config N d, (ballEvent (t r 1) (t r 2) R).indicator 1 (blockForward σ t z) *
        blockLikelihood R p Δ t r (blockForward σ t z) =
        1 * blockI R σ (z (t r 2)) - c * ((blockI R σ (z (t r 0)) - p) *
          (blockI R σ (z (t r 2)) * (blockI R σ (z (t r 2)) - p))) := by
      intro z
      rw [indicator_ball hR hp hσ hcal t ht, contact_right σ R t ht,
        blockLikelihood_forward hp t ht]
      ring
    simp only [h1]
    refine (integral_two (hprodi (f := fun _ => 1) (g := fun y => y) (by fun_prop) (by fun_prop)
      b4 b1) (hprodi (f := fun y => y - p) (g := fun y => y * (y - p)) (by fun_prop) (by fun_prop)
        b2 b3) c).trans ?_
    rw [gaussVectors_pair hab (fun _ => 1) (fun x => blockI R σ x),
      gaussVectors_pair hab (fun x => blockI R σ x - p)
        (fun x => blockI R σ x * (blockI R σ x - p)), hI, hone, hz]
    ring
  have hwedge : wedgeProb ((blockLaw (d := d) σ t).withDensity fun x =>
      ENNReal.ofReal (blockLikelihood R p Δ t r x)) (t r 0) (t r 1) (t r 2) R R =
      (1 - Δ) * p ^ 2 := by
    rw [wedgeProb, alt_real hR hp hσ hcal t ht hΔ r (hEl.inter hEr),
      forward_integral hR hp hσ hcal t ht (F := fun x => (ballEvent (t r 0) (t r 1) R ∩ ballEvent (t r 1) (t r 2) R).indicator 1 x *
        blockLikelihood R p Δ t r x) ((measurable_one.indicator (hEl.inter hEr)).mul hLm)]
    have h1 : ∀ z : Config N d, (ballEvent (t r 0) (t r 1) R ∩ ballEvent (t r 1) (t r 2) R).indicator
        1 (blockForward σ t z) * blockLikelihood R p Δ t r (blockForward σ t z) =
        blockI R σ (z (t r 0)) * blockI R σ (z (t r 2)) - c * (blockI R σ (z (t r 0)) *
          (blockI R σ (z (t r 0)) - p) * (blockI R σ (z (t r 2)) *
            (blockI R σ (z (t r 2)) - p))) := by
      intro z
      rw [inter_indicator_one, Pi.mul_apply, indicator_ball hR hp hσ hcal t ht,
        indicator_ball hR hp hσ hcal t ht, contact_left σ R t ht, contact_right σ R t ht,
        blockLikelihood_forward hp t ht]
      ring
    simp only [h1]
    refine (integral_two (hprodi (f := fun y => y) (g := fun y => y) (by fun_prop) (by fun_prop)
      b1 b1) (hprodi (f := fun y => y * (y - p)) (g := fun y => y * (y - p)) (by fun_prop)
        (by fun_prop) b3 b3) c).trans ?_
    rw [gaussVectors_pair hab (fun x => blockI R σ x) (fun x => blockI R σ x),
      gaussVectors_pair hab (fun x => blockI R σ x * (blockI R σ x - p))
        (fun x => blockI R σ x * (blockI R σ x - p)), hI, hmix, hc]
    field_simp
  refine ⟨⟨?_⟩, r, ?_, ?_, ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (blockLikelihood_integrable hp hΔ t r (blockLaw (d := d) σ t))
        (.of_forall fun x => (blockLikelihood_pos hp hΔ t r x).le),
      likelihood_mean hR hp hσ hcal t ht, ENNReal.ofReal_one]
  · rw [hleft]
    exact ⟨le_rfl, by linarith [hp.2]⟩
  · rw [hright]
    exact ⟨le_rfl, by linarith [hp.2]⟩
  · rw [coop, hleft, hright, hwedge]
    refine le_of_eq ?_
    field_simp

end Moments

private theorem gaussian_block_realization {N d K : ℕ} [NeZero N]
    (hd : 1 ≤ d) {R p Δ σ : ℝ} (hR : 0 < R)
    (hp : p ∈ Ioc (0 : ℝ) (1 / 4))
    (hΔ : Δ ∈ Ioc (0 : ℝ) (1 / 2))
    (hσ : 0 < σ) (hcal : chiSqCDF d (R ^ 2 / σ ^ 2) = p)
    (t : Fin K → Fin 3 → Fin N)
    (ht : Function.Injective (Function.uncurry t)) :
    ∃ P₀ : Measure (Config N d),
      P₀ ∈ nullLaws N d ∧ P₀ ≪ volume ∧
      (∀ r, ∫ x, blockLikelihood R p Δ t r x ∂P₀ = 1) ∧
      (∀ r s,
        ∫ x, blockLikelihood R p Δ t r x * blockLikelihood R p Δ t s x ∂P₀ =
          if r = s then 1 + Δ ^ 2 * p ^ 2 / (1 - p) ^ 2 else 1) ∧
      ∀ r,
        (P₀.withDensity fun x => ENNReal.ofReal (blockLikelihood R p Δ t r x)) ∈
          altLaws R p Δ t := by
  refine ⟨blockLaw σ t, blockLaw_null hR hp hσ hcal t ht, ?_,
    likelihood_mean hR hp hσ hcal t ht, fun r s => ?_, blockLaw_alt hR hp hσ hcal t ht hΔ⟩
  · exact gaussVectors_map_absolutelyContinuous (blockLinearEquiv σ t hσ ht)
  · by_cases hrs : r = s
    · subst hrs
      rw [ite_eq_left rfl]
      exact likelihood_square hR hp hσ hcal t ht r
    · rw [ite_eq_right hrs]
      exact likelihood_cross hR hp hσ hcal t ht hrs

/-- For `p ∈ (0, 1/4]`, `Δ ∈ (0, 1/2]` and `K` locus-disjoint triplets there are a Gaussian null law
and `K` alternatives with a density on all coordinates, as in `ingster_bound`, with
`x₀ = Δ² p² / (1 - p)²`. -/
public theorem gaussian_block_model {N d K : ℕ} [NeZero N] (hd : 1 ≤ d) {R p Δ : ℝ} (hR : 0 < R)
    (hp : p ∈ Ioc (0 : ℝ) (1 / 4)) (hΔ : Δ ∈ Ioc (0 : ℝ) (1 / 2)) (t : Fin K → Fin 3 → Fin N)
    (ht : Function.Injective (Function.uncurry t)) :
    ∃ (P₀ : Measure (Config N d)) (L : Fin K → Config N d → ℝ) (B : ℝ), P₀ ∈ nullLaws N d ∧
      P₀ ≪ volume ∧ (∀ r, Measurable (L r)) ∧ (∀ r x, 0 ≤ L r x) ∧ (∀ r x, L r x ≤ B) ∧
      (∀ r, ∫ x, L r x ∂P₀ = 1) ∧
      (∀ r s, ∫ x, L r x * L s x ∂P₀ = if r = s then 1 + Δ ^ 2 * p ^ 2 / (1 - p) ^ 2 else 1) ∧
      ∀ r, (P₀.withDensity fun x => ENNReal.ofReal (L r x)) ∈ altLaws R p Δ t := by
  obtain ⟨σ, hσ, hcal⟩ := block_scale_exists hd hR hp
  obtain ⟨P₀, hnull, hac, hmean, hsecond, halt⟩ :=
    gaussian_block_realization hd hR hp hΔ hσ hcal t ht
  refine ⟨P₀, blockLikelihood R p Δ t, blockBound p Δ,
    hnull, hac, ?_, ?_, ?_, hmean, hsecond, halt⟩
  · intro r
    exact blockLikelihood_measurable R p Δ t r
  · intro r x
    exact (blockLikelihood_pos hp hΔ t r x).le
  · intro r x
    exact blockLikelihood_le R p Δ t r x

end ChromatinGCI
