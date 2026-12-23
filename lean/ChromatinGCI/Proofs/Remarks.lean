-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Proofs.Interior
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic.Ring

/-! # Interior means and the zero-dimensional case -/

open MeasureTheory ProbabilityTheory Set Real

noncomputable section
namespace ChromatinGCI

variable {X : Type*} [MeasurableSpace X] {m : ℕ}
  {μ : Measure X} [IsProbabilityMeasure μ] {C : X → Fin m → ℝ}
  (hC : Measurable C) (hb : ∀ x a, C x a ∈ Icc (0 : ℝ) 1)
include hC hb

private theorem mean_mix (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {a b : ℝ} (ha : 0 ≤ a) (hb' : 0 ≤ b) :
    meanVec (ENNReal.ofReal a • P + ENNReal.ofReal b • Q) C =
      a • meanVec P C + b • meanVec Q C := by
  funext i
  have hi (c : ℝ) (R : Measure X) [IsProbabilityMeasure R] :
      Integrable (fun x => C x i) (ENNReal.ofReal c • R) :=
    (kernel_integrable hC hb R i).smul_measure ENNReal.ofReal_ne_top
  simp only [meanVec, Pi.add_apply, Pi.smul_apply]
  rw [integral_add_measure (hi a P) (hi b Q), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb']

omit [IsProbabilityMeasure μ] in
public theorem realizable_convex (μ : Measure X) : Convex ℝ (realizable μ C) := by
  rintro _ ⟨P, hP, hp, rfl⟩ _ ⟨Q, hQ, hq, rfl⟩ a b ha hb' hab
  refine ⟨_, ⟨?_⟩, (hp.smul_left (ENNReal.ofReal a)).add_left
    (hq.smul_left (ENNReal.ofReal b)), mean_mix hC hb P Q ha hb'⟩
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add ha hb', hab,
    ENNReal.ofReal_one]

/-- A sufficiently small multiple of any member of the bounded exponential
family is dominated by the reference measure. -/
private theorem small_tilt (μ : Measure X) [IsProbabilityMeasure μ] (J : Fin m → ℝ) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ENNReal.ofReal a • pairFamily μ C J ≤ μ := by
  let Z := ∫ x, exp (∑ i, J i * C x i) ∂μ
  let B := exp (∑ i, |J i|) / Z
  have hZ : 0 < Z := integral_exp_pos (weight_integrable hC hb μ J)
  have hB : 0 < B := div_pos (exp_pos _) hZ
  obtain ⟨a, ha, ha'⟩ := exists_between (lt_min (show (0 : ℝ) < 1 from zero_lt_one)
    (inv_pos.mpr hB))
  refine ⟨a, ha, lt_of_lt_of_le ha' (min_le_left _ _), Measure.le_iff.mpr ?_⟩
  intro s hs
  have haB : a * B ≤ 1 := by
    rw [← le_div_iff₀ hB, one_div]
    exact ha'.le.trans (min_le_right _ _)
  have hcap : pairFamily μ C J s ≤ ENNReal.ofReal B * μ s := by
    rw [pairFamily, tilted_apply]
    calc
      _ ≤ ∫⁻ _ in s, ENNReal.ofReal B ∂μ := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        exact div_le_div_of_nonneg_right
          (exp_le_exp.mpr ((le_abs_self _).trans (score_bound hb J x))) hZ.le
      _ = _ := by simp
  rw [Measure.smul_apply, smul_eq_mul]
  apply (mul_le_mul_right hcap _).trans
  rw [← mul_assoc, ← ENNReal.ofReal_mul ha.le]
  exact mul_le_of_le_one_left (bot_le : 0 ≤ μ s) ((ENNReal.ofReal_le_ofReal haB).trans_eq ENNReal.ofReal_one)

omit hC hb in
private theorem split_law (P : Measure X) [IsProbabilityMeasure P] {a : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hle : ENNReal.ofReal a • P ≤ μ) :
    ∃ R : Measure X, IsProbabilityMeasure R ∧ R ≪ μ ∧
      ENNReal.ofReal a • P + ENNReal.ofReal (1 - a) • R = μ := by
  let D := μ - ENNReal.ofReal a • P
  have : IsFiniteMeasure (ENNReal.ofReal a • P) :=
    ⟨by simp [Measure.smul_apply]⟩
  have hD : D univ = ENNReal.ofReal (1 - a) := by
    unfold D
    rw [Measure.sub_apply MeasurableSet.univ hle, measure_univ, Measure.smul_apply,
      measure_univ, smul_eq_mul, mul_one, ENNReal.ofReal_sub _ ha.le, ENNReal.ofReal_one]
  have hp : D univ ≠ 0 := by rw [hD]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha')).ne'
  have ht : D univ ≠ ⊤ := by rw [hD]; exact ENNReal.ofReal_ne_top
  have hd : D ≤ μ := Measure.sub_le
  refine ⟨D[|univ], cond_isProbabilityMeasure_of_finite hp ht,
    cond_absolutelyContinuous.trans hd.absolutelyContinuous, ?_⟩
  rw [← hD, ProbabilityTheory.cond, Measure.restrict_univ, smul_smul, ENNReal.mul_inv_cancel hp ht,
    one_smul, add_comm]
  exact Measure.sub_add_cancel_of_le hle

omit [IsProbabilityMeasure μ] in
/-- An equivalent measure has its mean in the intrinsic interior. We first
work with that measure itself as reference, choose an interior target, and
express the reference as a mixture containing its matching tilt. -/
public theorem mutual_ac_interior {ν : Measure X} [IsProbabilityMeasure ν]
    (h1 : ν ≪ μ) (h2 : μ ≪ ν) :
    meanVec ν C ∈ intrinsicInterior ℝ (realizable μ C) := by
  have he : realizable μ C = realizable ν C := by
    ext P
    constructor
    · rintro ⟨R, hR, ha, hp⟩
      exact ⟨R, hR, ha.trans h2, hp⟩
    · rintro ⟨R, hR, ha, hp⟩
      exact ⟨R, hR, ha.trans h1, hp⟩
  rw [he]
  have hc := realizable_convex hC hb ν
  have hn : (realizable ν C).Nonempty := ⟨_, ν, inferInstance, .rfl, rfl⟩
  obtain ⟨P, hp⟩ := hn.intrinsicInterior hc
  obtain ⟨J, ⟨_, hj⟩, _⟩ := interior_matching hC hb hp
  have := pair_probability hC hb ν J
  obtain ⟨a, ha, ha', hle⟩ := small_tilt hC hb ν J
  obtain ⟨R, hR, hr, heq⟩ := split_law _ ha ha' hle
  have hrc : meanVec R C ∈ realizable ν C := ⟨R, hR, hr, rfl⟩
  refine hc.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hp
    (subset_intrinsicClosure hrc) ⟨a, 1 - a, ha, sub_pos.mpr ha', by ring, ?_⟩
  rw [← hj, ← mean_mix hC hb _ _ ha.le (sub_pos.mpr ha').le, heq]

/-- When the tangent space is trivial, testing the reference measure on
each measurable subset forces the contacts to be almost surely constant. -/
public theorem zero_tangent (hV : tangentSpace μ C = ⊥) :
    (∀ a, ∃ c : ℝ, ∀ᵐ x ∂μ, C x a = c) ∧
    ∀ P ∈ realizable μ C, meanVec (pairFamily μ C 0) C = P := by
  have hbase : meanVec μ C ∈ realizable μ C := ⟨μ, inferInstance, .rfl, rfl⟩
  have he (P) (hp : P ∈ realizable μ C) : meanVec μ C = P := by
    have hh : meanVec μ C - P ∈ tangentSpace μ C :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hbase) (subset_affineSpan ℝ _ hp)
    rwa [hV, Submodule.mem_bot, sub_eq_zero] at hh
  refine ⟨fun a => ⟨meanVec μ C a, ?_⟩, by rw [pair_zero]; exact he⟩
  refine Integrable.ae_eq_of_forall_setIntegral_eq (fun x => C x a) (fun _ => meanVec μ C a)
    (kernel_integrable hC hb μ a) (integrable_const _) ?_
  intro s hs hfin
  by_cases hz : μ s = 0
  · rw [setIntegral_measure_zero _ hz, setIntegral_measure_zero _ hz]
  have hp : meanVec μ[|s] C ∈ realizable μ C :=
    ⟨μ[|s], cond_isProbabilityMeasure hz, cond_absolutelyContinuous, rfl⟩
  rw [setIntegral_const, he _ hp]
  change _ = μ.real s • ∫ x, C x a ∂μ[|s]
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_smul, ENNReal.toReal_inv, measureReal_def,
    mul_inv_cancel₀ (ENNReal.toReal_pos hz hfin.ne).ne', one_smul]

end ChromatinGCI
