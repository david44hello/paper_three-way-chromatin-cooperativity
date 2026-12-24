-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Main.Defined
public import ChromatinGCI.Main.Resample
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.HasLaw
public import Mathlib.Tactic

/-! # Theorem 6(1): limit laws of the complete-case estimators -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction

noncomputable section
namespace ChromatinGCI

variable {N d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]

private lemma inference_count_eq_sum {S : Type*} {M : ℕ}
    (x : Fin M → S) (A : Set S) :
    count x A = ∑ m : Fin M, A.indicator (fun _ => (1 : ℕ)) (x m) := by
  classical
  simp only [count, Finset.card_eq_sum_ones, Finset.sum_filter, Set.indicator_apply]

private lemma inference_count_cast_eq_sum {S : Type*} {M : ℕ}
    (x : Fin M → S) (A : Set S) :
    (count x A : ℝ) = ∑ m : Fin M, A.indicator (fun _ => (1 : ℝ)) (x m) := by
  classical
  rw [inference_count_eq_sum]
  simp only [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : x m ∈ A <;> simp [Set.indicator_apply, hm]

private lemma inference_measurable_count_real {S : Type*} [MeasurableSpace S]
    {M : ℕ} {A : Set S} (hA : MeasurableSet A) :
    Measurable (fun x : Fin M → S => (count x A : ℝ)) := by
  classical
  simp_rw [inference_count_cast_eq_sum]
  exact Finset.measurable_sum _ fun m _ =>
    (measurable_const.indicator hA).comp (measurable_pi_apply m)

private lemma inference_measurableSet_ballEvent (i j : Fin N) (R : ℝ) :
    MeasurableSet (ballEvent (d := d) i j R) := by
  change MeasurableSet {r : Config N d | ‖r i - r j‖ ≤ R}
  exact
    (isClosed_le
      (((continuous_apply i).sub (continuous_apply j)).norm)
      continuous_const).measurableSet

private lemma inference_measurableSet_detected (t : Fin 3 → Fin N) :
    MeasurableSet (detected (d := d) t) := by
  classical
  have heq :
      detected (d := d) t =
        ⋂ s : Fin 3, (fun x : Trace N d => x.2 (t s)) ⁻¹' {true} := by
    ext x
    simp [detected]
  rw [heq]
  exact MeasurableSet.iInter fun s =>
    (measurableSet_singleton true).preimage
      ((measurable_pi_apply (t s)).comp measurable_snd)

private lemma inference_measurableSet_tripletEvent
    (R : ℝ) (t : Fin 3 → Fin N) (s : Fin 3) :
    MeasurableSet (tripletEvent (d := d) R t s) := by
  fin_cases s
  · simpa [tripletEvent] using
      inference_measurableSet_ballEvent (d := d) (t 0) (t 1) R
  · simpa [tripletEvent] using
      inference_measurableSet_ballEvent (d := d) (t 1) (t 2) R
  · simpa [tripletEvent] using
      inference_measurableSet_ballEvent (d := d) (t 0) (t 2) R

private lemma inference_measurable_caseFreq {M : ℕ}
    (t : Fin 3 → Fin N) {A : Set (Config N d)} (hA : MeasurableSet A) :
    Measurable (fun x : Fin M → Trace N d => caseFreq x t A) := by
  have hnum :
      Measurable (fun x : Fin M → Trace N d =>
        (count x (detected t ∩ Prod.fst ⁻¹' A) : ℝ)) :=
    inference_measurable_count_real
      ((inference_measurableSet_detected t).inter (hA.preimage measurable_fst))
  have hden :
      Measurable (fun x : Fin M → Trace N d =>
        (count x (detected t) : ℝ)) :=
    inference_measurable_count_real (inference_measurableSet_detected t)
  unfold caseFreq
  exact hnum.div hden

private lemma inference_measurable_logCoopHat {M : ℕ}
    (R : ℝ) (t : Fin 3 → Fin N) :
    Measurable (fun x : Fin M → Trace N d => logCoopHat R t x) := by
  have hA := inference_measurableSet_tripletEvent (d := d) R t 0
  have hB := inference_measurableSet_tripletEvent (d := d) R t 1
  unfold logCoopHat
  exact Real.measurable_log.comp
    ((inference_measurable_caseFreq (M := M) t (hA.inter hB)).div
      ((inference_measurable_caseFreq (M := M) t hA).mul
        (inference_measurable_caseFreq (M := M) t hB)))

private lemma inference_measurable_excessHat {M : ℕ}
    (R : ℝ) (t : Fin 3 → Fin N) :
    Measurable (fun x : Fin M → Trace N d => excessHat R t x) := by
  have hA := inference_measurableSet_tripletEvent (d := d) R t 0
  have hB := inference_measurableSet_tripletEvent (d := d) R t 1
  unfold excessHat
  exact (inference_measurable_caseFreq (M := M) t (hA.inter hB)).sub
    ((inference_measurable_caseFreq (M := M) t hA).mul
      (inference_measurable_caseFreq (M := M) t hB))

/-- The five conformation events used in the complete-case observation vector. -/
private def inference_configEvent (R : ℝ) (t : Fin 3 → Fin N) :
    Fin 5 → Set (Config N d) :=
  ![univ, tripletEvent R t 0, tripletEvent R t 1,
    tripletEvent R t 0 ∩ tripletEvent R t 1, tripletEvent R t 2]

private lemma inference_measurableSet_configEvent
    (R : ℝ) (t : Fin 3 → Fin N) (s : Fin 5) :
    MeasurableSet (inference_configEvent (d := d) R t s) := by
  fin_cases s
  · simpa [inference_configEvent] using
      (MeasurableSet.univ : MeasurableSet (univ : Set (Config N d)))
  · simpa [inference_configEvent] using
      inference_measurableSet_tripletEvent (d := d) R t 0
  · simpa [inference_configEvent] using
      inference_measurableSet_tripletEvent (d := d) R t 1
  · simpa [inference_configEvent] using
      (inference_measurableSet_tripletEvent (d := d) R t 0).inter
        (inference_measurableSet_tripletEvent (d := d) R t 1)
  · simpa [inference_configEvent] using
      inference_measurableSet_tripletEvent (d := d) R t 2

/-- Detection, the two contacts, their intersection, and the third contact. -/
private def inference_observation (R : ℝ) (t : Fin 3 → Fin N)
    (x : Trace N d) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun s =>
    (detected t ∩ Prod.fst ⁻¹' inference_configEvent R t s).indicator
      (fun _ => (1 : ℝ)) x

private lemma inference_measurable_observation
    (R : ℝ) (t : Fin 3 → Fin N) :
    Measurable (inference_observation (d := d) R t) := by
  unfold inference_observation
  exact (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun s =>
      measurable_const.indicator
        ((inference_measurableSet_detected t).inter
          ((inference_measurableSet_configEvent R t s).preimage measurable_fst)))

private lemma inference_observation_bound
    (R : ℝ) (t : Fin 3 → Fin N) (x : Trace N d) :
    ‖inference_observation R t x‖ ≤ 3 := by
  classical
  have hsq : ‖inference_observation R t x‖ ^ 2 ≤ (5 : ℝ) := by
    calc
      ‖inference_observation R t x‖ ^ 2 =
          ∑ s : Fin 5, ‖inference_observation R t x s‖ ^ 2 :=
        EuclideanSpace.norm_sq_eq _
      _ ≤ ∑ _s : Fin 5, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro s _
        change
          ‖(detected t ∩ Prod.fst ⁻¹' inference_configEvent R t s).indicator
            (fun _ => (1 : ℝ)) x‖ ^ 2 ≤ 1
        by_cases hx :
            x ∈ detected t ∩ Prod.fst ⁻¹' inference_configEvent R t s <;>
          simp [Set.indicator_apply, hx]
      _ = 5 := by norm_num
  nlinarith [norm_nonneg (inference_observation R t x)]

private lemma inference_indicator_inter_mul {S : Type*}
    (A B : Set S) (x : S) :
    (A ∩ B).indicator (fun _ => (1 : ℝ)) x =
      A.indicator (fun _ => (1 : ℝ)) x *
        B.indicator (fun _ => (1 : ℝ)) x := by
  classical
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;>
    simp [Set.indicator_apply, hA, hB]

/-- Separate the detection indicator from the conformation indicator. -/
private lemma inference_observation_coord
    (R : ℝ) (t : Fin 3 → Fin N) (x : Trace N d) (s : Fin 5) :
    inference_observation R t x s =
      (detected t).indicator (fun _ => (1 : ℝ)) x *
        (inference_configEvent R t s).indicator (fun _ => (1 : ℝ)) x.1 := by
  classical
  change
    (detected t ∩ Prod.fst ⁻¹' inference_configEvent R t s).indicator
        (fun _ => (1 : ℝ)) x = _
  rw [inference_indicator_inter_mul]
  rfl

/-- Independence of conformation and detection gives each complete-case mean. -/
private lemma inference_completeCase_indicator_mean
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin N → Bool)) [IsProbabilityMeasure ν]
    (x : Ω → Trace N d) (hx : Measurable x)
    (hlaw : Pr.map x = μ.prod ν)
    (t : Fin 3 → Fin N) {A : Set (Config N d)} (hA : MeasurableSet A) :
    (∫ ω, (detected t ∩ Prod.fst ⁻¹' A).indicator
      (fun _ => (1 : ℝ)) (x ω) ∂Pr) =
      ν.real {o | ∀ s, o (t s) = true} * μ.real A := by
  have hE : MeasurableSet (detected (d := d) t ∩ Prod.fst ⁻¹' A) :=
    (inference_measurableSet_detected t).inter (hA.preimage measurable_fst)
  have hF :
      Measurable ((detected t ∩ Prod.fst ⁻¹' A).indicator
        (fun _ => (1 : ℝ))) :=
    measurable_const.indicator hE
  calc
    (∫ ω, (detected t ∩ Prod.fst ⁻¹' A).indicator
        (fun _ => (1 : ℝ)) (x ω) ∂Pr) =
        ∫ z, (detected t ∩ Prod.fst ⁻¹' A).indicator
          (fun _ => (1 : ℝ)) z ∂Pr.map x :=
      (integral_map_of_stronglyMeasurable hx hF.stronglyMeasurable).symm
    _ = (μ.prod ν).real (detected t ∩ Prod.fst ⁻¹' A) := by
      rw [hlaw]
      simpa only [smul_eq_mul, mul_one] using
        (integral_indicator_const (μ := μ.prod ν) (1 : ℝ) hE)
    _ = ν.real {o | ∀ s, o (t s) = true} * μ.real A := by
      have hset :
          detected (d := d) t ∩ Prod.fst ⁻¹' A =
            A ×ˢ {o | ∀ s, o (t s) = true} := by
        ext z
        simp [detected, and_comm]
      change ((μ.prod ν) (detected t ∩ Prod.fst ⁻¹' A)).toReal =
        (ν {o | ∀ s, o (t s) = true}).toReal * (μ A).toReal
      rw [hset, Measure.prod_prod, ENNReal.toReal_mul]
      exact mul_comm _ _

private lemma inference_observation_mean_coord
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin N → Bool)) [IsProbabilityMeasure ν]
    (x : Ω → Trace N d) (hx : Measurable x)
    (hlaw : Pr.map x = μ.prod ν)
    (R : ℝ) (t : Fin 3 → Fin N) (s : Fin 5) :
    (∫ ω, inference_observation R t (x ω) s ∂Pr) =
      ν.real {o | ∀ u, o (t u) = true} *
        μ.real (inference_configEvent R t s) := by
  exact inference_completeCase_indicator_mean μ ν x hx hlaw t
    (inference_measurableSet_configEvent R t s)

/-- Every coordinate of the sample mean is its complete-case count divided by `M`. -/
private lemma inference_observation_sampleMean {M : ℕ}
    (x : Fin M → Trace N d) (R : ℝ) (t : Fin 3 → Fin N) (s : Fin 5) :
    sampleMean (fun m : Fin M => inference_observation R t (x m)) s =
      (count x (detected t ∩ Prod.fst ⁻¹' inference_configEvent R t s) : ℝ) /
        (M : ℝ) := by
  have hsum :
      (∑ m : Fin M, inference_observation R t (x m)) s =
        ∑ m : Fin M, inference_observation R t (x m) s := by
    exact map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 => ℝ) s) _ _
  change
    (M : ℝ)⁻¹ * (∑ m : Fin M, inference_observation R t (x m)) s =
      (count x (detected t ∩ Prod.fst ⁻¹' inference_configEvent R t s) : ℝ) /
        (M : ℝ)
  rw [hsum, inference_count_cast_eq_sum]
  change
    (M : ℝ)⁻¹ *
        (∑ m : Fin M,
          (detected t ∩ Prod.fst ⁻¹' inference_configEvent R t s).indicator
            (fun _ => (1 : ℝ)) (x m)) =
      (∑ m : Fin M,
        (detected t ∩ Prod.fst ⁻¹' inference_configEvent R t s).indicator
          (fun _ => (1 : ℝ)) (x m)) / (M : ℝ)
  rw [div_eq_mul_inv]
  exact mul_comm _ _

private lemma inference_measurable_sampleMean
    {κ : Type*} [Fintype κ]
    (Y : ℕ → Ω → EuclideanSpace ℝ κ)
    (hYm : ∀ m, Measurable (Y m)) (M : ℕ) :
    Measurable (fun ω => sampleMean fun m : Fin M => Y m ω) := by
  unfold sampleMean
  exact
    (measurable_const : Measurable (fun _ : Ω => (M : ℝ)⁻¹)).smul
      (Finset.measurable_sum _ fun m _ => hYm m)

private lemma inference_ratio_cancel (a b c : ℝ) (hc : c ≠ 0) :
    (a / c) / (b / c) = a / b := by
  by_cases hb : b = 0
  · simp [hb]
  · field_simp [hb, hc] <;> ring

private lemma inference_sqrt_normalization (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b) :
    √(a / b) * √b = √a := by
  apply
    (sq_eq_sq₀
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt (div_nonneg ha hb.le),
    Real.sq_sqrt hb.le, Real.sq_sqrt ha]
  exact div_mul_cancel₀ a (ne_of_gt hb)

/-- Ratios of observation means recover the complete-case frequencies. -/
private lemma inference_caseFreq_sampleMean {M : ℕ}
    (x : Fin M → Trace N d) (R : ℝ) (t : Fin 3 → Fin N)
    (hM : 0 < M) (s : Fin 5) :
    sampleMean (fun m : Fin M => inference_observation R t (x m)) s /
        sampleMean (fun m : Fin M => inference_observation R t (x m)) 0 =
      caseFreq x t (inference_configEvent R t s) := by
  simp only [inference_observation_sampleMean]
  have he0 :
      detected (d := d) t ∩
          Prod.fst ⁻¹' inference_configEvent R t (0 : Fin 5) =
        detected t := by
    simp [inference_configEvent]
  rw [he0]
  unfold caseFreq
  apply inference_ratio_cancel
  exact_mod_cast (Nat.ne_of_gt hM)

/-- The scalar log-cooperativity transform of the five observation means. -/
private def inference_logTransform (y : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  Real.log ((y 3 / y 0) / ((y 1 / y 0) * (y 2 / y 0)))

/-- The scalar excess-contact transform of the five observation means. -/
private def inference_excessTransform (y : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  y 3 / y 0 - (y 1 / y 0) * (y 2 / y 0)

private lemma inference_measurable_logTransform :
    Measurable inference_logTransform := by
  have hp (s : Fin 5) :
      Measurable (fun y : EuclideanSpace ℝ (Fin 5) => y s) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 => ℝ) s).continuous.measurable
  unfold inference_logTransform
  exact Real.measurable_log.comp
    (((hp 3).div (hp 0)).div
      (((hp 1).div (hp 0)).mul ((hp 2).div (hp 0))))

private lemma inference_measurable_excessTransform :
    Measurable inference_excessTransform := by
  have hp (s : Fin 5) :
      Measurable (fun y : EuclideanSpace ℝ (Fin 5) => y s) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 => ℝ) s).continuous.measurable
  unfold inference_excessTransform
  exact ((hp 3).div (hp 0)).sub
    (((hp 1).div (hp 0)).mul ((hp 2).div (hp 0)))

/-- Candidate differential at the complete-case population mean for log-cooperativity. -/
private def inference_logDerivative (π p q w : ℝ) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
  π⁻¹ •
    (w⁻¹ • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 => ℝ) 3 -
      p⁻¹ • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 => ℝ) 1 -
      q⁻¹ • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 => ℝ) 2 +
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 => ℝ) 0)

/-- Candidate differential at the complete-case population mean for excess contact. -/
private def inference_excessDerivative (π p q w : ℝ) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
  π⁻¹ •
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 => ℝ) 3 -
      q • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 => ℝ) 1 -
      p • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 => ℝ) 2 +
      (2 * p * q - w) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 => ℝ) 0)

private lemma inference_logDerivative_apply
    (π p q w : ℝ) (z : EuclideanSpace ℝ (Fin 5)) :
    inference_logDerivative π p q w z =
      π⁻¹ * (w⁻¹ * z 3 - p⁻¹ * z 1 - q⁻¹ * z 2 + z 0) := by
  rfl

private lemma inference_excessDerivative_apply
    (π p q w : ℝ) (z : EuclideanSpace ℝ (Fin 5)) :
    inference_excessDerivative π p q w z =
      π⁻¹ * (z 3 - q * z 1 - p * z 2 + (2 * p * q - w) * z 0) := by
  rfl

/-- The strict quotient rule for a coordinate divided by the detection coordinate. -/
private lemma inference_hasStrictFDerivAt_ratio
    (m : EuclideanSpace ℝ (Fin 5)) (hm0 : m 0 ≠ 0) (s : Fin 5) :
    HasStrictFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 5) => y s / y 0)
      ((m 0)⁻¹ • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 => ℝ) s -
        (m s / (m 0) ^ 2) •
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 => ℝ) 0) m := by
  have hs :
      HasStrictFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 5) => y s)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 => ℝ) s) m :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 => ℝ) s).hasStrictFDerivAt
  have h0 :
      HasStrictFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 5) => y 0)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 => ℝ) 0) m :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 => ℝ) 0).hasStrictFDerivAt
  have hinv := (hasStrictDerivAt_inv hm0).comp_hasStrictFDerivAt m h0
  convert hs.mul hinv using 1 <;>
    ext z <;>
    simp [div_eq_mul_inv, smul_eq_mul] <;>
    ring

private lemma inference_hasStrictFDerivAt_logTransform
    (π p q w : ℝ)
    (hπ : π ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hw : w ≠ 0)
    (m : EuclideanSpace ℝ (Fin 5))
    (hm0 : m 0 = π) (hm1 : m 1 = π * p)
    (hm2 : m 2 = π * q) (hm3 : m 3 = π * w) :
    HasStrictFDerivAt inference_logTransform
      (inference_logDerivative π p q w) m := by
  have hm0_ne : m 0 ≠ 0 := by
    rw [hm0]
    exact hπ
  have h1 := inference_hasStrictFDerivAt_ratio m hm0_ne 1
  have h2 := inference_hasStrictFDerivAt_ratio m hm0_ne 2
  have h3 := inference_hasStrictFDerivAt_ratio m hm0_ne 3
  have hprod := h1.mul h2
  have hprod_ne : (m 1 / m 0) * (m 2 / m 0) ≠ 0 := by
    rw [hm0, hm1, hm2]
    exact mul_ne_zero
      (div_ne_zero (mul_ne_zero hπ hp) hπ)
      (div_ne_zero (mul_ne_zero hπ hq) hπ)
  have hinv := (hasStrictDerivAt_inv hprod_ne).comp_hasStrictFDerivAt m hprod
  have hquot := h3.mul hinv
  have hquot_ne :
      (m 3 / m 0) * ((m 1 / m 0) * (m 2 / m 0))⁻¹ ≠ 0 := by
    apply mul_ne_zero
    · rw [hm0, hm3]
      exact div_ne_zero (mul_ne_zero hπ hw) hπ
    · exact inv_ne_zero hprod_ne
  have hlog := hquot.log hquot_ne
  convert hlog using 1 <;>
    ext z <;>
    simp [inference_logTransform, inference_logDerivative,
      hm0, hm1, hm2, hm3, div_eq_mul_inv, smul_eq_mul] <;>
    field_simp [hπ, hp, hq, hw] <;>
    ring

private lemma inference_hasStrictFDerivAt_excessTransform
    (π p q w : ℝ) (hπ : π ≠ 0)
    (m : EuclideanSpace ℝ (Fin 5))
    (hm0 : m 0 = π) (hm1 : m 1 = π * p)
    (hm2 : m 2 = π * q) (hm3 : m 3 = π * w) :
    HasStrictFDerivAt inference_excessTransform
      (inference_excessDerivative π p q w) m := by
  have hm0_ne : m 0 ≠ 0 := by
    rw [hm0]
    exact hπ
  have h1 := inference_hasStrictFDerivAt_ratio m hm0_ne 1
  have h2 := inference_hasStrictFDerivAt_ratio m hm0_ne 2
  have h3 := inference_hasStrictFDerivAt_ratio m hm0_ne 3
  convert h3.sub (h1.mul h2) using 1 <;>
    ext z <;>
    simp [inference_excessTransform, inference_excessDerivative,
      hm0, hm1, hm2, hm3, div_eq_mul_inv, smul_eq_mul] <;>
    field_simp [hπ] <;>
    ring

private lemma inference_logDerivative_algebra
    (π p q w δ a b : ℝ)
    (hπ : π ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hw : w ≠ 0) :
    π⁻¹ *
        (w⁻¹ * (δ * (a * b) - π * w) -
          p⁻¹ * (δ * a - π * p) -
          q⁻¹ * (δ * b - π * q) + (δ - π)) =
      δ / π * (a * b / w - a / p - b / q + 1) := by
  field_simp [hπ, hp, hq, hw] <;> ring

private lemma inference_excessDerivative_algebra
    (π p q w δ a b : ℝ) :
    π⁻¹ *
        ((δ * (a * b) - π * w) -
          q * (δ * a - π * p) -
          p * (δ * b - π * q) + (2 * p * q - w) * (δ - π)) =
      δ / π * (a * b - q * a - p * b + (2 * p * q - w)) := by
  simp only [div_eq_mul_inv]
  ring

/-- The log-cooperativity differential applied to a centered complete-case observation. -/
private lemma inference_logDerivative_observation
    (R : ℝ) (t : Fin 3 → Fin N)
    (π p q w : ℝ)
    (hπ : π ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hw : w ≠ 0)
    (m : EuclideanSpace ℝ (Fin 5))
    (hm0 : m 0 = π) (hm1 : m 1 = π * p)
    (hm2 : m 2 = π * q) (hm3 : m 3 = π * w)
    (x : Trace N d) :
    inference_logDerivative π p q w (inference_observation R t x - m) =
      (detected t).indicator (fun _ => (1 : ℝ)) x / π *
        ((ballEvent (t 0) (t 1) R).indicator (fun _ => (1 : ℝ)) x.1 *
            (ballEvent (t 1) (t 2) R).indicator (fun _ => (1 : ℝ)) x.1 / w -
          (ballEvent (t 0) (t 1) R).indicator (fun _ => (1 : ℝ)) x.1 / p -
          (ballEvent (t 1) (t 2) R).indicator (fun _ => (1 : ℝ)) x.1 / q + 1) := by
  rw [inference_logDerivative_apply]
  change
    π⁻¹ *
        (w⁻¹ * (inference_observation R t x 3 - m 3) -
          p⁻¹ * (inference_observation R t x 1 - m 1) -
          q⁻¹ * (inference_observation R t x 2 - m 2) +
          (inference_observation R t x 0 - m 0)) = _
  rw [hm0, hm1, hm2, hm3]
  simp only [inference_observation_coord]
  simpa [inference_configEvent, tripletEvent, inference_indicator_inter_mul] using
    inference_logDerivative_algebra π p q w
      ((detected t).indicator (fun _ => (1 : ℝ)) x)
      ((ballEvent (t 0) (t 1) R).indicator (fun _ => (1 : ℝ)) x.1)
      ((ballEvent (t 1) (t 2) R).indicator (fun _ => (1 : ℝ)) x.1)
      hπ hp hq hw

/-- The excess-contact differential applied to a centered complete-case observation. -/
private lemma inference_excessDerivative_observation
    (R : ℝ) (t : Fin 3 → Fin N)
    (π p q w : ℝ) (m : EuclideanSpace ℝ (Fin 5))
    (hm0 : m 0 = π) (hm1 : m 1 = π * p)
    (hm2 : m 2 = π * q) (hm3 : m 3 = π * w)
    (x : Trace N d) :
    inference_excessDerivative π p q w (inference_observation R t x - m) =
      (detected t).indicator (fun _ => (1 : ℝ)) x / π *
        ((ballEvent (t 0) (t 1) R).indicator (fun _ => (1 : ℝ)) x.1 *
            (ballEvent (t 1) (t 2) R).indicator (fun _ => (1 : ℝ)) x.1 -
          q * (ballEvent (t 0) (t 1) R).indicator (fun _ => (1 : ℝ)) x.1 -
          p * (ballEvent (t 1) (t 2) R).indicator (fun _ => (1 : ℝ)) x.1 +
          (2 * p * q - w)) := by
  rw [inference_excessDerivative_apply]
  change
    π⁻¹ *
        ((inference_observation R t x 3 - m 3) -
          q * (inference_observation R t x 1 - m 1) -
          p * (inference_observation R t x 2 - m 2) +
          (2 * p * q - w) * (inference_observation R t x 0 - m 0)) = _
  rw [hm0, hm1, hm2, hm3]
  simp only [inference_observation_coord]
  simpa [inference_configEvent, tripletEvent, inference_indicator_inter_mul] using
    inference_excessDerivative_algebra π p q w
      ((detected t).indicator (fun _ => (1 : ℝ)) x)
      ((ballEvent (t 0) (t 1) R).indicator (fun _ => (1 : ℝ)) x.1)
      ((ballEvent (t 1) (t 2) R).indicator (fun _ => (1 : ℝ)) x.1)

private lemma inference_logTransform_sampleMean {M : ℕ}
    (x : Fin M → Trace N d) (R : ℝ) (t : Fin 3 → Fin N)
    (hM : 0 < M) :
    inference_logTransform
        (sampleMean fun m : Fin M => inference_observation R t (x m)) =
      logCoopHat R t x := by
  unfold inference_logTransform
  rw [inference_caseFreq_sampleMean x R t hM 3,
    inference_caseFreq_sampleMean x R t hM 1,
    inference_caseFreq_sampleMean x R t hM 2]
  rfl

private lemma inference_excessTransform_sampleMean {M : ℕ}
    (x : Fin M → Trace N d) (R : ℝ) (t : Fin 3 → Fin N)
    (hM : 0 < M) :
    inference_excessTransform
        (sampleMean fun m : Fin M => inference_observation R t (x m)) =
      excessHat R t x := by
  unfold inference_excessTransform
  rw [inference_caseFreq_sampleMean x R t hM 3,
    inference_caseFreq_sampleMean x R t hM 1,
    inference_caseFreq_sampleMean x R t hM 2]
  rfl

/-- A positive limiting frequency forces the underlying integer counts to diverge. -/
private lemma inference_count_tendsto_atTop (f : ℕ → ℕ) {p : ℝ}
    (hp : 0 < p)
    (hf : Tendsto (fun M : ℕ => (f M : ℝ) / (M : ℝ)) atTop (𝓝 p)) :
    Tendsto f atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hhalf : 0 < p / 2 := by linarith
  have hsmall :
      ∀ᶠ M : ℕ in atTop, p / 2 < (f M : ℝ) / (M : ℝ) :=
    hf.eventually (Ioi_mem_nhds (by linarith : p / 2 < p))
  obtain ⟨K, hK⟩ := exists_nat_gt ((b : ℝ) / (p / 2))
  filter_upwards [hsmall, eventually_ge_atTop (max K 1)] with M hratio hM
  have hKMnat : K ≤ M := le_trans (le_max_left K 1) hM
  have hKM : (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast hKMnat
  have h1M : 1 ≤ M := le_trans (le_max_right K 1) hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one h1M)
  have hbound : (b : ℝ) < (p / 2) * (M : ℝ) := by
    calc
      (b : ℝ) < (K : ℝ) * (p / 2) := (div_lt_iff₀ hhalf).mp hK
      _ ≤ (M : ℝ) * (p / 2) :=
        mul_le_mul_of_nonneg_right hKM hhalf.le
      _ = (p / 2) * (M : ℝ) := mul_comm _ _
  have hratio' : (p / 2) * (M : ℝ) < (f M : ℝ) :=
    (lt_div_iff₀ hMpos).mp hratio
  have hbf : (b : ℝ) < (f M : ℝ) := hbound.trans hratio'
  have hbfNat : b < f M := by exact_mod_cast hbf
  exact hbfNat.le

/-- The strong-law step for the detection indicator. -/
private lemma inference_detected_frequency
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin N → Bool)) [IsProbabilityMeasure ν]
    (X : ℕ → Ω → Trace N d)
    (hXm : ∀ m, Measurable (X m))
    (hind : iIndepFun X Pr)
    (hlaw : ∀ m, Pr.map (X m) = μ.prod ν)
    (t : Fin 3 → Fin N) :
    ∀ᵐ ω ∂Pr,
      Tendsto
        (fun M : ℕ =>
          (count (fun m : Fin M => X m ω) (detected t) : ℝ) / (M : ℝ))
        atTop (𝓝 (ν.real {o | ∀ s, o (t s) = true})) := by
  classical
  let Z : ℕ → Ω → ℝ :=
    fun m ω => (detected t).indicator (fun _ => (1 : ℝ)) (X m ω)
  have hD :
      Measurable ((detected (d := d) t).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator (inference_measurableSet_detected t)
  have hZm : ∀ m, Measurable (Z m) := by
    intro m
    exact hD.comp (hXm m)
  have hZbound : ∀ m ω, ‖Z m ω‖ ≤ 1 := by
    intro m ω
    by_cases h : X m ω ∈ detected t <;>
      simp [Z, Set.indicator_apply, h]
  have hZint : Integrable (Z 0) Pr :=
    (integrable_const (1 : ℝ)).mono' (hZm 0).aestronglyMeasurable
      (Filter.Eventually.of_forall (hZbound 0))
  have hcounts (M : ℕ) (ω : Ω) :
      (count (fun m : Fin M => X m ω) (detected t) : ℝ) / (M : ℝ) =
        (∑ m : Fin M, Z m ω) / (M : ℝ) := by
    rw [inference_count_cast_eq_sum]
  have hZind : iIndepFun Z Pr := by
    exact hind.comp
      (fun _ => (detected (d := d) t).indicator (fun _ => (1 : ℝ)))
      (fun _ => hD)
  have hZident (m : ℕ) : IdentDistrib (Z m) (Z 0) Pr Pr := by
    have hXident : IdentDistrib (X m) (X 0) Pr Pr :=
      ⟨(hXm m).aemeasurable, (hXm 0).aemeasurable,
        (hlaw m).trans (hlaw 0).symm⟩
    exact hXident.comp hD
  have hmean :
      (∫ ω, Z 0 ω ∂Pr) = ν.real {o | ∀ s, o (t s) = true} := by
    calc
      (∫ ω, Z 0 ω ∂Pr) =
          ∫ x, (detected t).indicator (fun _ => (1 : ℝ)) x
            ∂Pr.map (X 0) :=
        (integral_map_of_stronglyMeasurable
          (hXm 0) hD.stronglyMeasurable).symm
      _ = (μ.prod ν).real (detected t) := by
        rw [hlaw 0]
        simpa only [smul_eq_mul, mul_one] using
          (integral_indicator_const (μ := μ.prod ν) (1 : ℝ)
            (inference_measurableSet_detected (d := d) t))
      _ = ν.real {o | ∀ s, o (t s) = true} := by
        have hset :
            detected (d := d) t =
              (univ : Set (Config N d)) ×ˢ {o | ∀ s, o (t s) = true} := by
          ext x
          simp [detected]
        change ((μ.prod ν) (detected t)).toReal =
          (ν {o | ∀ s, o (t s) = true}).toReal
        rw [hset, Measure.prod_prod, measure_univ, one_mul]
  have hslln := strong_law_ae_real Z hZint
    (fun i j hij => hZind.indepFun hij) hZident
  rw [hmean] at hslln
  filter_upwards [hslln] with ω hω
  have hsum (M : ℕ) :
      (∑ m : Fin M, Z m ω) = ∑ m ∈ Finset.range M, Z m ω := by
    refine Finset.sum_bij (fun (m : Fin M) _ => (m : ℕ)) ?_ ?_ ?_ ?_
    · intro m _
      exact Finset.mem_range.mpr m.isLt
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro b hb
      exact ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩
    · intro m _
      rfl
  have hconvert :
      (fun M : ℕ =>
        (count (fun m : Fin M => X m ω) (detected t) : ℝ) / (M : ℝ)) =
      (fun M : ℕ => (∑ m ∈ Finset.range M, Z m ω) / (M : ℝ)) := by
    funext M
    rw [hcounts M ω, hsum M]
  rw [hconvert]
  exact hω

private lemma inference_measurable_sqrt_detected_frequency
    (X : ℕ → Ω → Trace N d)
    (hXm : ∀ m, Measurable (X m))
    (t : Fin 3 → Fin N) (M : ℕ) :
    Measurable (fun ω =>
      √((count (fun m : Fin M => X m ω) (detected t) : ℝ) / (M : ℝ))) := by
  have hc :
      Measurable (fun ω =>
        (count (fun m : Fin M => X m ω) (detected t) : ℝ)) :=
    (inference_measurable_count_real (M := M)
      (inference_measurableSet_detected (d := d) t)).comp
        (measurable_pi_iff.mpr fun m : Fin M => hXm m)
  exact Real.continuous_sqrt.measurable.comp (hc.div measurable_const)

/-- The square-root detection frequency converges in measure, as needed for Slutsky. -/
private lemma inference_sqrt_detected_frequency
    (X : ℕ → Ω → Trace N d)
    (hXm : ∀ m, Measurable (X m))
    (t : Fin 3 → Fin N) {p : ℝ}
    (hfreq :
      ∀ᵐ ω ∂Pr,
        Tendsto
          (fun M : ℕ =>
            (count (fun m : Fin M => X m ω) (detected t) : ℝ) / (M : ℝ))
          atTop (𝓝 p)) :
    TendstoInMeasure Pr
      (fun (M : ℕ) ω =>
        √((count (fun m : Fin M => X m ω) (detected t) : ℝ) / (M : ℝ)))
      atTop (fun _ => √p) := by
  apply tendstoInMeasure_of_tendsto_ae
    (fun M =>
      (inference_measurable_sqrt_detected_frequency X hXm t M).aestronglyMeasurable)
  filter_upwards [hfreq] with ω hω
  exact Real.continuous_sqrt.continuousAt.tendsto.comp hω

/-- The image of a one-dimensional Gaussian vector under a multiple of its coordinate. -/
private lemma inference_gaussian_projection {Sig : Matrix Unit Unit ℝ} (hSig : Sig.PosSemidef)
    (c : ℝ) :
    (multivariateGaussian 0 Sig).map (fun z : EuclideanSpace ℝ Unit => c * z ()) =
      gaussianReal 0 (c ^ 2 * Sig () ()).toNNReal := by
  have h1 := (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ Unit))
    hSig (i := ())).map_eq
  rw [PiLp.zero_apply] at h1
  have h2 : (fun z : EuclideanSpace ℝ Unit => c * z ()) =
      (fun y : ℝ => c * y) ∘ fun z : EuclideanSpace ℝ Unit => z () := rfl
  rw [h2, ← Measure.map_map (by fun_prop) (by fun_prop), h1, gaussianReal_map_const_mul, mul_zero]
  congr 1
  rw [Real.toNNReal_mul (sq_nonneg c), Real.toNNReal_of_nonneg (sq_nonneg c)]

/-- Convergence in distribution depends on the limit variable only through its law. -/
private lemma inference_limit_law {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
    [IsProbabilityMeasure P] {Z : Ω' → ℝ} {f : ℕ → Ω → ℝ} {v : NNReal}
    (h : TendstoInDistribution f atTop Z (fun _ => Pr) P) (hZ : P.map Z = gaussianReal 0 v) :
    TendstoInDistribution f atTop id (fun _ => Pr) (gaussianReal 0 v) := by
  refine ⟨h.forall_aemeasurable, aemeasurable_id, ?_⟩
  have h1 := h.tendsto
  have h2 : (⟨P.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 v).map id, inferInstance⟩ := Subtype.ext (by
    change P.map Z = (gaussianReal 0 v).map id
    rw [hZ, Measure.map_id])
  rw [h2] at h1
  exact h1

/-- The influence of one trace: its second moment is the second moment over conformations, divided by
the detection probability. -/
private lemma inference_second_moment
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin N → Bool)) [IsProbabilityMeasure ν]
    (x : Ω → Trace N d) (hx : Measurable x) (hlaw : Pr.map x = μ.prod ν)
    (t : Fin 3 → Fin N) (hdet : 0 < ν.real {o | ∀ s, o (t s) = true})
    {H : Config N d → ℝ} (hH : Measurable H) :
    ν.real {o | ∀ s, o (t s) = true} *
      ∫ ω, ((detected t).indicator (fun _ => (1 : ℝ)) (x ω) /
        ν.real {o | ∀ s, o (t s) = true} * H (x ω).1) ^ 2 ∂Pr = ∫ r, H r ^ 2 ∂μ := by
  set π := ν.real {o | ∀ s, o (t s) = true} with hπ
  let e : (Fin N → Bool) → ℝ := {o | ∀ s, o (t s) = true}.indicator fun _ => (1 : ℝ)
  have hem : MeasurableSet {o : Fin N → Bool | ∀ s, o (t s) = true} := Set.Finite.measurableSet
    (Set.toFinite _)
  have hF : Measurable fun z : Trace N d =>
      ((detected t).indicator (fun _ => (1 : ℝ)) z / π * H z.1) ^ 2 :=
    (((measurable_const.indicator (inference_measurableSet_detected t)).div_const π).mul
      (hH.comp measurable_fst)).pow_const 2
  have h1 : (∫ ω, ((detected t).indicator (fun _ => (1 : ℝ)) (x ω) / π * H (x ω).1) ^ 2 ∂Pr) =
      ∫ z, ((detected t).indicator (fun _ => (1 : ℝ)) z / π * H z.1) ^ 2 ∂μ.prod ν := by
    rw [← hlaw]
    exact (integral_map hx.aemeasurable hF.aestronglyMeasurable).symm
  have h2 : ∀ z : Trace N d, ((detected t).indicator (fun _ => (1 : ℝ)) z / π * H z.1) ^ 2 =
      H z.1 ^ 2 * (e z.2 * (π ^ 2)⁻¹) := by
    intro z
    have h3 : (detected t).indicator (fun _ => (1 : ℝ)) z = e z.2 := rfl
    have h4 : e z.2 ^ 2 = e z.2 := by
      by_cases h : z.2 ∈ {o : Fin N → Bool | ∀ s, o (t s) = true}
      · simp [e, indicator_of_mem h]
      · simp [e, indicator_of_notMem h]
    rw [h3, mul_pow, div_pow, h4]
    ring
  have h5 : (∫ o, e o * (π ^ 2)⁻¹ ∂ν) = π * (π ^ 2)⁻¹ := by
    rw [integral_mul_const]
    congr 1
    simpa only [smul_eq_mul, mul_one] using integral_indicator_const (μ := ν) (1 : ℝ) hem
  have h6 := integral_prod_mul (μ := μ) (ν := ν) (fun r => H r ^ 2) fun o => e o * (π ^ 2)⁻¹
  rw [h1]
  simp only [h2]
  rw [h6, h5]
  have hπ0 : π ≠ 0 := hdet.ne'
  field_simp

/-- A linear combination of the two indicators and their product: its mean. -/
private lemma inference_combination_mean {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {E F : Set S} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (a b c : ℝ) :
    (∫ r, (a * (E.indicator (fun _ => (1 : ℝ)) r * F.indicator (fun _ => (1 : ℝ)) r) -
      b * E.indicator (fun _ => (1 : ℝ)) r - c * F.indicator (fun _ => (1 : ℝ)) r) ∂μ) =
      a * μ.real (E ∩ F) - b * μ.real E - c * μ.real F := by
  have hEF : ∀ r, E.indicator (fun _ => (1 : ℝ)) r * F.indicator (fun _ => (1 : ℝ)) r =
      (E ∩ F).indicator (fun _ => (1 : ℝ)) r := fun r => by
    by_cases h1 : r ∈ E <;> by_cases h2 : r ∈ F <;> simp [h1, h2]
  have hi : ∀ G : Set S, MeasurableSet G → Integrable (G.indicator fun _ => (1 : ℝ)) μ :=
    fun G hG => (integrable_const (1 : ℝ)).indicator hG
  have hm : ∀ G : Set S, MeasurableSet G → (∫ r, G.indicator (fun _ => (1 : ℝ)) r ∂μ) = μ.real G :=
    fun G hG => by
      simpa only [smul_eq_mul, mul_one] using integral_indicator_const (μ := μ) (1 : ℝ) hG
  simp only [hEF]
  have h1 := (hi _ (hE.inter hF)).const_mul a
  have h2 := (hi _ hE).const_mul b
  have h3 := (hi _ hF).const_mul c
  have h4 : Integrable (fun r => a * (E ∩ F).indicator (fun _ => (1 : ℝ)) r -
      b * E.indicator (fun _ => (1 : ℝ)) r) μ := h1.sub h2
  rw [integral_sub h4 h3, integral_sub h1 h2, integral_const_mul, integral_const_mul,
    integral_const_mul, hm _ (hE.inter hF), hm _ hE, hm _ hF]

/-- The variance of such a combination as a second moment. -/
private lemma inference_combination_variance {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {E F : Set S} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (a b c : ℝ) :
    Var[fun r => a * (E.indicator (fun _ => (1 : ℝ)) r * F.indicator (fun _ => (1 : ℝ)) r) -
      b * E.indicator (fun _ => (1 : ℝ)) r - c * F.indicator (fun _ => (1 : ℝ)) r; μ] =
      ∫ r, (a * (E.indicator (fun _ => (1 : ℝ)) r * F.indicator (fun _ => (1 : ℝ)) r) -
        b * E.indicator (fun _ => (1 : ℝ)) r - c * F.indicator (fun _ => (1 : ℝ)) r -
          (a * μ.real (E ∩ F) - b * μ.real E - c * μ.real F)) ^ 2 ∂μ := by
  have hEm : Measurable (E.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hE
  have hFm : Measurable (F.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hF
  have hm : Measurable fun r =>
      a * (E.indicator (fun _ => (1 : ℝ)) r * F.indicator (fun _ => (1 : ℝ)) r) -
        b * E.indicator (fun _ => (1 : ℝ)) r - c * F.indicator (fun _ => (1 : ℝ)) r :=
    (((hEm.mul hFm).const_mul a).sub (hEm.const_mul b)).sub (hFm.const_mul c)
  rw [variance_eq_integral hm.aemeasurable, inference_combination_mean μ hE hF a b c]

/-- Both limit laws: the delta method, the random normalization, and the two variances. -/
private lemma inference_gaussian_limits
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin N → Bool)) [IsProbabilityMeasure ν]
    (X : ℕ → Ω → Trace N d)
    (hXm : ∀ m, Measurable (X m))
    (hind : iIndepFun X Pr)
    (hlaw : ∀ m, Pr.map (X m) = μ.prod ν)
    (R : ℝ) (t : Fin 3 → Fin N)
    (hdet : 0 < ν.real {o | ∀ s, o (t s) = true})
    (hPij : 0 < pairProb μ (t 0) (t 1) R)
    (hPjk : 0 < pairProb μ (t 1) (t 2) R)
    (hPw : 0 < wedgeProb μ (t 0) (t 1) (t 2) R R)
    (hfreq :
      ∀ᵐ ω ∂Pr,
        Tendsto
          (fun M : ℕ =>
            (count (fun m : Fin M => X m ω) (detected t) : ℝ) / (M : ℝ))
          atTop (𝓝 (ν.real {o | ∀ s, o (t s) = true})))
    (hlog :
      ∀ M : ℕ, Measurable
        (fun ω => logCoopHat R t (fun m : Fin M => X m ω)))
    (hexcess :
      ∀ M : ℕ, Measurable
        (fun ω => excessHat R t (fun m : Fin M => X m ω))) :
    let Pij := pairProb μ (t 0) (t 1) R
    let Pjk := pairProb μ (t 1) (t 2) R
    let Pw := wedgeProb μ (t 0) (t 1) (t 2) R R
    let Cij := (ballEvent (N := N) (d := d) (t 0) (t 1) R).indicator fun _ => (1 : ℝ)
    let Cjk := (ballEvent (N := N) (d := d) (t 1) (t 2) R).indicator fun _ => (1 : ℝ)
    let Mt := fun (M : ℕ) ω => count (fun m : Fin M => X m ω) (detected t)
    TendstoInDistribution (fun (M : ℕ) ω => √(Mt M ω : ℝ) *
        (logCoopHat R t (fun m : Fin M => X m ω) - Real.log (Pw / (Pij * Pjk)))) atTop id
      (fun _ => Pr) (gaussianReal 0
        (Var[fun r => Cij r * Cjk r / Pw - Cij r / Pij - Cjk r / Pjk; μ]).toNNReal) ∧
    TendstoInDistribution (fun (M : ℕ) ω => √(Mt M ω : ℝ) *
        (excessHat R t (fun m : Fin M => X m ω) - (Pw - Pij * Pjk))) atTop id
      (fun _ => Pr) (gaussianReal 0
        (Var[fun r => Cij r * Cjk r - Pjk * Cij r - Pij * Cjk r; μ]).toNNReal) := by
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin 5) :=
    fun m ω => inference_observation R t (X m ω)
  have hYm : ∀ m, Measurable (Y m) := by
    intro m
    exact (inference_measurable_observation R t).comp (hXm m)
  have hYind : iIndepFun Y Pr := by
    exact hind.comp (fun _ => inference_observation R t)
      (fun _ => inference_measurable_observation R t)
  have hYident : ∀ m, IdentDistrib (Y m) (Y 0) Pr Pr := by
    intro m
    have hXident : IdentDistrib (X m) (X 0) Pr Pr :=
      ⟨(hXm m).aemeasurable, (hXm 0).aemeasurable,
        (hlaw m).trans (hlaw 0).symm⟩
    exact hXident.comp (inference_measurable_observation R t)
  have hYbound : ∀ m ω, ‖Y m ω‖ ≤ 3 := by
    intro m ω
    exact inference_observation_bound R t (X m ω)
  have hYint : Integrable (Y 0) Pr :=
    (integrable_const (3 : ℝ)).mono' (hYm 0).aestronglyMeasurable
      (Filter.Eventually.of_forall (hYbound 0))
  have hYmean (s : Fin 5) :
      (∫ ω, Y 0 ω s ∂Pr) =
        ν.real {o | ∀ u, o (t u) = true} *
          μ.real (inference_configEvent R t s) := by
    exact inference_observation_mean_coord μ ν (X 0) (hXm 0) (hlaw 0) R t s
  have hYmean_vector (s : Fin 5) :
      (∫ ω, Y 0 ω ∂Pr) s =
        ν.real {o | ∀ u, o (t u) = true} *
          μ.real (inference_configEvent R t s) := by
    rw [eval_integral_piLp (fun i => hYint.eval_piLp i) s]
    exact hYmean s
  have hYmean0 :
      (∫ ω, Y 0 ω ∂Pr) 0 =
        ν.real {o | ∀ u, o (t u) = true} := by
    simpa [inference_configEvent] using hYmean_vector 0
  have hYmean1 :
      (∫ ω, Y 0 ω ∂Pr) 1 =
        ν.real {o | ∀ u, o (t u) = true} *
          pairProb μ (t 0) (t 1) R := by
    simpa [inference_configEvent, tripletEvent, pairProb] using hYmean_vector 1
  have hYmean2 :
      (∫ ω, Y 0 ω ∂Pr) 2 =
        ν.real {o | ∀ u, o (t u) = true} *
          pairProb μ (t 1) (t 2) R := by
    simpa [inference_configEvent, tripletEvent, pairProb] using hYmean_vector 2
  have hYmean3 :
      (∫ ω, Y 0 ω ∂Pr) 3 =
        ν.real {o | ∀ u, o (t u) = true} *
          wedgeProb μ (t 0) (t 1) (t 2) R R := by
    simpa [inference_configEvent, tripletEvent, wedgeProb] using hYmean_vector 3
  have hYmean0_pos : 0 < (∫ ω, Y 0 ω ∂Pr) 0 := by
    rw [hYmean0]
    exact hdet
  have hYmean1_pos : 0 < (∫ ω, Y 0 ω ∂Pr) 1 := by
    rw [hYmean1]
    exact mul_pos hdet hPij
  have hYmean2_pos : 0 < (∫ ω, Y 0 ω ∂Pr) 2 := by
    rw [hYmean2]
    exact mul_pos hdet hPjk
  have hYmean3_pos : 0 < (∫ ω, Y 0 ω ∂Pr) 3 := by
    rw [hYmean3]
    exact mul_pos hdet hPw
  have hcenter_log :
      inference_logTransform (∫ ω, Y 0 ω ∂Pr) =
        Real.log
          (wedgeProb μ (t 0) (t 1) (t 2) R R /
            (pairProb μ (t 0) (t 1) R * pairProb μ (t 1) (t 2) R)) := by
    unfold inference_logTransform
    rw [hYmean3, hYmean0, hYmean1, hYmean2]
    congr 1
    field_simp [ne_of_gt hdet, ne_of_gt hPij, ne_of_gt hPjk] <;> ring
  have hcenter_excess :
      inference_excessTransform (∫ ω, Y 0 ω ∂Pr) =
        wedgeProb μ (t 0) (t 1) (t 2) R R -
          pairProb μ (t 0) (t 1) R * pairProb μ (t 1) (t 2) R := by
    unfold inference_excessTransform
    rw [hYmean3, hYmean0, hYmean1, hYmean2]
    field_simp [ne_of_gt hdet] <;> ring
  have hYsample (M : ℕ) (ω : Ω) (s : Fin 5) :
      sampleMean (fun m : Fin M => Y m ω) s =
        (count (fun m : Fin M => X m ω)
          (detected t ∩ Prod.fst ⁻¹' inference_configEvent R t s) : ℝ) /
            (M : ℝ) := by
    exact inference_observation_sampleMean (fun m : Fin M => X m ω) R t s
  have hnormalizer := inference_sqrt_detected_frequency X hXm t hfreq
  have hnormalizer_meas (M : ℕ) :
      AEMeasurable (fun ω =>
        √((count (fun m : Fin M => X m ω) (detected t) : ℝ) / (M : ℝ))) Pr :=
    (inference_measurable_sqrt_detected_frequency X hXm t M).aemeasurable
  let π : ℝ := ν.real {o | ∀ s, o (t s) = true}
  let p : ℝ := pairProb μ (t 0) (t 1) R
  let q : ℝ := pairProb μ (t 1) (t 2) R
  let w : ℝ := wedgeProb μ (t 0) (t 1) (t 2) R R
  let A : Config N d → ℝ :=
    (ballEvent (t 0) (t 1) R).indicator (fun _ => (1 : ℝ))
  let B : Config N d → ℝ :=
    (ballEvent (t 1) (t 2) R).indicator (fun _ => (1 : ℝ))
  let D : Ω → ℝ :=
    fun ω => (detected t).indicator (fun _ => (1 : ℝ)) (X 0 ω)
  let Llog := inference_logDerivative π p q w
  let Lexcess := inference_excessDerivative π p q w
  have hlog_influence (ω : Ω) :
      Llog (Y 0 ω - ∫ ω', Y 0 ω' ∂Pr) =
        D ω / π *
          (A (X 0 ω).1 * B (X 0 ω).1 / w -
            A (X 0 ω).1 / p - B (X 0 ω).1 / q + 1) := by
    exact inference_logDerivative_observation R t π p q w
      (ne_of_gt hdet) (ne_of_gt hPij) (ne_of_gt hPjk) (ne_of_gt hPw)
      (∫ ω', Y 0 ω' ∂Pr) hYmean0 hYmean1 hYmean2 hYmean3 (X 0 ω)
  have hexcess_influence (ω : Ω) :
      Lexcess (Y 0 ω - ∫ ω', Y 0 ω' ∂Pr) =
        D ω / π *
          (A (X 0 ω).1 * B (X 0 ω).1 -
            q * A (X 0 ω).1 - p * B (X 0 ω).1 + (2 * p * q - w)) := by
    exact inference_excessDerivative_observation R t π p q w
      (∫ ω', Y 0 ω' ∂Pr) hYmean0 hYmean1 hYmean2 hYmean3 (X 0 ω)
  have hlog_strict :
      HasStrictFDerivAt inference_logTransform Llog (∫ ω, Y 0 ω ∂Pr) := by
    exact inference_hasStrictFDerivAt_logTransform π p q w
      (ne_of_gt hdet) (ne_of_gt hPij) (ne_of_gt hPjk) (ne_of_gt hPw)
      (∫ ω, Y 0 ω ∂Pr) hYmean0 hYmean1 hYmean2 hYmean3
  have hexcess_strict :
      HasStrictFDerivAt inference_excessTransform Lexcess (∫ ω, Y 0 ω ∂Pr) := by
    exact inference_hasStrictFDerivAt_excessTransform π p q w
      (ne_of_gt hdet)
      (∫ ω, Y 0 ω ∂Pr) hYmean0 hYmean1 hYmean2 hYmean3
  let lift : ℝ →L[ℝ] EuclideanSpace ℝ Unit :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight
      (WithLp.toLp 2 (fun _ : Unit => (1 : ℝ)))
  have hlog_lift :
      HasStrictFDerivAt
        (fun y => lift (inference_logTransform y))
        (lift.comp Llog) (∫ ω, Y 0 ω ∂Pr) :=
    lift.hasStrictFDerivAt.comp _ hlog_strict
  have hexcess_lift :
      HasStrictFDerivAt
        (fun y => lift (inference_excessTransform y))
        (lift.comp Lexcess) (∫ ω, Y 0 ω ∂Pr) :=
    lift.hasStrictFDerivAt.comp _ hexcess_strict
  have hlog_lift_meas (M : ℕ) :
      AEMeasurable
        (fun ω => lift (inference_logTransform
          (sampleMean fun m : Fin M => Y m ω))) Pr :=
    (lift.continuous.measurable.comp
      (inference_measurable_logTransform.comp
        (inference_measurable_sampleMean Y hYm M))).aemeasurable
  have hexcess_lift_meas (M : ℕ) :
      AEMeasurable
        (fun ω => lift (inference_excessTransform
          (sampleMean fun m : Fin M => Y m ω))) Pr :=
    (lift.continuous.measurable.comp
      (inference_measurable_excessTransform.comp
        (inference_measurable_sampleMean Y hYm M))).aemeasurable
  obtain ⟨SigLog, hSigLog, hSigLog_eq, hdelta_log, hboot_log⟩ :=
    delta_and_bootstrap Y hYm hYind hYident hYbound
      (fun y => lift (inference_logTransform y))
      (lift.comp Llog) hlog_lift hlog_lift_meas
  obtain ⟨SigExcess, hSigExcess, hSigExcess_eq, hdelta_excess, hboot_excess⟩ :=
    delta_and_bootstrap Y hYm hYind hYident hYbound
      (fun y => lift (inference_excessTransform y))
      (lift.comp Lexcess) hexcess_lift hexcess_lift_meas
  have hlift_apply (a : ℝ) : lift a () = a := by
    change a * 1 = a
    exact mul_one a
  have hscaled_lift (a b c : ℝ) :
      (c • (lift a - lift b)) () = c * (a - b) := by
    change c * (lift a () - lift b ()) = c * (a - b)
    rw [hlift_apply, hlift_apply]
  have hSigLog_square :
      SigLog () () =
        ∫ ω, (D ω / π *
          (A (X 0 ω).1 * B (X 0 ω).1 / w -
            A (X 0 ω).1 / p - B (X 0 ω).1 / q + 1)) ^ 2 ∂Pr := by
    rw [hSigLog_eq () ()]
    change
      (∫ ω, lift (Llog (Y 0 ω - ∫ ω', Y 0 ω' ∂Pr)) () *
        lift (Llog (Y 0 ω - ∫ ω', Y 0 ω' ∂Pr)) () ∂Pr) = _
    simp only [hlift_apply, hlog_influence, pow_two]
  have hSigExcess_square :
      SigExcess () () =
        ∫ ω, (D ω / π *
          (A (X 0 ω).1 * B (X 0 ω).1 -
            q * A (X 0 ω).1 - p * B (X 0 ω).1 +
              (2 * p * q - w))) ^ 2 ∂Pr := by
    rw [hSigExcess_eq () ()]
    change
      (∫ ω, lift (Lexcess (Y 0 ω - ∫ ω', Y 0 ω' ∂Pr)) () *
        lift (Lexcess (Y 0 ω - ∫ ω', Y 0 ω' ∂Pr)) () ∂Pr) = _
    simp only [hlift_apply, hexcess_influence, pow_two]
  have hslutsky_log :
      TendstoInDistribution
        (fun (M : ℕ) ω =>
          √((count (fun m : Fin M => X m ω) (detected t) : ℝ) / (M : ℝ)) *
            (√(M : ℝ) *
              (inference_logTransform (sampleMean fun m : Fin M => Y m ω) -
                inference_logTransform (∫ ω', Y 0 ω' ∂Pr))))
        atTop (fun z : EuclideanSpace ℝ Unit => √π * z ())
        (fun _ => Pr) (multivariateGaussian 0 SigLog) := by
    have hs :=
      hdelta_log.continuous_comp_prodMk_of_tendstoInMeasure_const
        (g := fun z : EuclideanSpace ℝ Unit × ℝ => z.2 * z.1 ())
        (by fun_prop) hnormalizer hnormalizer_meas
    simp only [hscaled_lift, id_eq] at hs
    exact hs
  have hslutsky_excess :
      TendstoInDistribution
        (fun (M : ℕ) ω =>
          √((count (fun m : Fin M => X m ω) (detected t) : ℝ) / (M : ℝ)) *
            (√(M : ℝ) *
              (inference_excessTransform (sampleMean fun m : Fin M => Y m ω) -
                inference_excessTransform (∫ ω', Y 0 ω' ∂Pr))))
        atTop (fun z : EuclideanSpace ℝ Unit => √π * z ())
        (fun _ => Pr) (multivariateGaussian 0 SigExcess) := by
    have hs :=
      hdelta_excess.continuous_comp_prodMk_of_tendstoInMeasure_const
        (g := fun z : EuclideanSpace ℝ Unit × ℝ => z.2 * z.1 ())
        (by fun_prop) hnormalizer hnormalizer_meas
    simp only [hscaled_lift, id_eq] at hs
    exact hs
  have hlog_normalization (M : ℕ) (ω : Ω) :
      √((count (fun m : Fin M => X m ω) (detected t) : ℝ) / (M : ℝ)) *
          (√(M : ℝ) *
            (inference_logTransform (sampleMean fun m : Fin M => Y m ω) -
              inference_logTransform (∫ ω', Y 0 ω' ∂Pr))) =
        √(count (fun m : Fin M => X m ω) (detected t) : ℝ) *
          (logCoopHat R t (fun m : Fin M => X m ω) -
            Real.log (w / (p * q))) := by
    by_cases hM : 0 < M
    · have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hsamp :
          inference_logTransform (sampleMean fun m : Fin M => Y m ω) =
            logCoopHat R t (fun m : Fin M => X m ω) :=
        inference_logTransform_sampleMean (fun m : Fin M => X m ω) R t hM
      rw [← mul_assoc,
        inference_sqrt_normalization
          (count (fun m : Fin M => X m ω) (detected t) : ℝ)
          (M : ℝ) (by positivity) hMr,
        hsamp, hcenter_log]
    · have hM0 : M = 0 := Nat.eq_zero_of_not_pos hM
      subst M
      simp [count]
  have hexcess_normalization (M : ℕ) (ω : Ω) :
      √((count (fun m : Fin M => X m ω) (detected t) : ℝ) / (M : ℝ)) *
          (√(M : ℝ) *
            (inference_excessTransform (sampleMean fun m : Fin M => Y m ω) -
              inference_excessTransform (∫ ω', Y 0 ω' ∂Pr))) =
        √(count (fun m : Fin M => X m ω) (detected t) : ℝ) *
          (excessHat R t (fun m : Fin M => X m ω) - (w - p * q)) := by
    by_cases hM : 0 < M
    · have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hsamp :
          inference_excessTransform (sampleMean fun m : Fin M => Y m ω) =
            excessHat R t (fun m : Fin M => X m ω) :=
        inference_excessTransform_sampleMean (fun m : Fin M => X m ω) R t hM
      rw [← mul_assoc,
        inference_sqrt_normalization
          (count (fun m : Fin M => X m ω) (detected t) : ℝ)
          (M : ℝ) (by positivity) hMr,
        hsamp, hcenter_excess]
    · have hM0 : M = 0 := Nat.eq_zero_of_not_pos hM
      subst M
      simp [count]
  have hlog_normalized := hslutsky_log
  simp_rw [hlog_normalization] at hlog_normalized
  have hexcess_normalized := hslutsky_excess
  simp_rw [hexcess_normalization] at hexcess_normalized
  have hE := inference_measurableSet_ballEvent (d := d) (t 0) (t 1) R
  have hF := inference_measurableSet_ballEvent (d := d) (t 1) (t 2) R
  have hAm : Measurable A := measurable_const.indicator hE
  have hBm : Measurable B := measurable_const.indicator hF
  have hπ0 : (0 : ℝ) < π := hdet
  have hw0 : w ≠ 0 := hPw.ne'
  have hp0 : p ≠ 0 := hPij.ne'
  have hq0 : q ≠ 0 := hPjk.ne'
  have hlog_var : π * SigLog () () = Var[fun r => A r * B r / w - A r / p - B r / q; μ] := by
    rw [hSigLog_square]
    refine (inference_second_moment μ ν (X 0) (hXm 0) (hlaw 0) t hdet
      (H := fun r => A r * B r / w - A r / p - B r / q + 1)
      (((((hAm.mul hBm).div_const w).sub (hAm.div_const p)).sub (hBm.div_const q)).add_const 1)
      ).trans ?_
    have h1 := inference_combination_variance μ hE hF w⁻¹ p⁻¹ q⁻¹
    have h2 : (fun r => A r * B r / w - A r / p - B r / q) =
        fun r => w⁻¹ * (A r * B r) - p⁻¹ * A r - q⁻¹ * B r := by
      funext r; ring
    have h3 : w⁻¹ * w - p⁻¹ * p - q⁻¹ * q = -1 := by
      rw [inv_mul_cancel₀ hw0, inv_mul_cancel₀ hp0, inv_mul_cancel₀ hq0]; norm_num
    rw [h2]
    refine Eq.trans ?_ h1.symm
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    change (A r * B r / w - A r / p - B r / q + 1) ^ 2 =
      (w⁻¹ * (A r * B r) - p⁻¹ * A r - q⁻¹ * B r - (w⁻¹ * w - p⁻¹ * p - q⁻¹ * q)) ^ 2
    rw [h3]
    ring
  have hexcess_var : π * SigExcess () () = Var[fun r => A r * B r - q * A r - p * B r; μ] := by
    rw [hSigExcess_square]
    refine (inference_second_moment μ ν (X 0) (hXm 0) (hlaw 0) t hdet
      (H := fun r => A r * B r - q * A r - p * B r + (2 * p * q - w))
      ((((hAm.mul hBm).sub (hAm.const_mul q)).sub (hBm.const_mul p)).add_const _)).trans ?_
    have h1 := inference_combination_variance μ hE hF 1 q p
    have h2 : (fun r => A r * B r - q * A r - p * B r) =
        fun r => 1 * (A r * B r) - q * A r - p * B r := by
      funext r; ring
    rw [h2]
    refine Eq.trans ?_ h1.symm
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    change (A r * B r - q * A r - p * B r + (2 * p * q - w)) ^ 2 =
      (1 * (A r * B r) - q * A r - p * B r - (1 * w - q * p - p * q)) ^ 2
    ring
  refine ⟨inference_limit_law hlog_normalized ?_, inference_limit_law hexcess_normalized ?_⟩
  · rw [inference_gaussian_projection hSigLog, Real.sq_sqrt hπ0.le, hlog_var]
  · rw [inference_gaussian_projection hSigExcess, Real.sq_sqrt hπ0.le, hexcess_var]

/-- **Theorem 6(1).** Independent traces with law `μ ⊗ ν`: conformations with law `μ`, and detection
flags with law `ν`, independent of them. If a triplet `t = (i, j, k)` is detected with positive
probability and `P_ij, P_jk, P_{j;ik} > 0`, then almost surely `M_ijk → ∞`, and
`√M_ijk (log 𝒬̂ - log 𝒬)` and `√M_ijk (D̂ - D)` have centered Gaussian limits with the variances of
`C_ij C_jk / P_{j;ik} - C_ij / P_ij - C_jk / P_jk` and `C_ij C_jk - Pjk C_ij - Pij C_jk`. -/
public theorem triplet_clt_proof (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin N → Bool)) [IsProbabilityMeasure ν] (X : ℕ → Ω → Trace N d)
    (hXm : ∀ m, Measurable (X m)) (hind : iIndepFun X Pr) (hlaw : ∀ m, Pr.map (X m) = μ.prod ν)
    (R : ℝ) (t : Fin 3 → Fin N) (hdet : 0 < ν.real {o | ∀ s, o (t s) = true})
    (hPij : 0 < pairProb μ (t 0) (t 1) R) (hPjk : 0 < pairProb μ (t 1) (t 2) R)
    (hPw : 0 < wedgeProb μ (t 0) (t 1) (t 2) R R) :
    let Pij := pairProb μ (t 0) (t 1) R
    let Pjk := pairProb μ (t 1) (t 2) R
    let Pw := wedgeProb μ (t 0) (t 1) (t 2) R R
    let Cij := (ballEvent (N := N) (d := d) (t 0) (t 1) R).indicator fun _ => (1 : ℝ)
    let Cjk := (ballEvent (N := N) (d := d) (t 1) (t 2) R).indicator fun _ => (1 : ℝ)
    let Mt := fun (M : ℕ) ω => count (fun m : Fin M => X m ω) (detected t)
    (∀ᵐ ω ∂Pr, Tendsto (fun M => Mt M ω) atTop atTop) ∧
      (∀ᵐ ω ∂Pr, ∀ᶠ M : ℕ in atTop, 0 < caseFreq (fun m : Fin M => X m ω) t
        (tripletEvent R t 0 ∩ tripletEvent R t 1)) ∧
      TendstoInDistribution (fun (M : ℕ) ω => √(Mt M ω : ℝ) *
          (logCoopHat R t (fun m : Fin M => X m ω) - Real.log (Pw / (Pij * Pjk)))) atTop id
        (fun _ => Pr) (gaussianReal 0
          (Var[fun r => Cij r * Cjk r / Pw - Cij r / Pij - Cjk r / Pjk; μ]).toNNReal) ∧
      TendstoInDistribution (fun (M : ℕ) ω => √(Mt M ω : ℝ) *
          (excessHat R t (fun m : Fin M => X m ω) - (Pw - Pij * Pjk))) atTop id
        (fun _ => Pr) (gaussianReal 0
          (Var[fun r => Cij r * Cjk r - Pjk * Cij r - Pij * Cjk r; μ]).toNNReal) := by
  have hfreq := inference_detected_frequency μ ν X hXm hind hlaw t
  have hlog :
      ∀ M : ℕ, Measurable
        (fun ω => logCoopHat R t (fun m : Fin M => X m ω)) := by
    intro M
    exact (inference_measurable_logCoopHat (M := M) R t).comp
      (measurable_pi_iff.mpr fun m : Fin M => hXm m)
  have hexcess :
      ∀ M : ℕ, Measurable
        (fun ω => excessHat R t (fun m : Fin M => X m ω)) := by
    intro M
    exact (inference_measurable_excessHat (M := M) R t).comp
      (measurable_pi_iff.mpr fun m : Fin M => hXm m)
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · have hlim := caseFreq_tendsto μ ν X hXm hind hlaw t hdet
      ((inference_measurableSet_tripletEvent (d := d) R t 0).inter
        (inference_measurableSet_tripletEvent (d := d) R t 1))
    filter_upwards [hlim] with ω hω
    exact hω.eventually (isOpen_Ioi.mem_nhds hPw)
  rotate_left
  · filter_upwards [hfreq] with ω hω
    exact inference_count_tendsto_atTop
      (fun M => count (fun m : Fin M => X m ω) (detected t)) hdet hω
  · exact inference_gaussian_limits μ ν X hXm hind hlaw R t
      hdet hPij hPjk hPw hfreq hlog hexcess

end ChromatinGCI
