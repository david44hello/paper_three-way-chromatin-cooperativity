-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance

/-! # Frequencies of an event in independent samples -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction

noncomputable section
namespace ChromatinGCI

variable {X : Type*} [MeasurableSpace X]

public theorem count_measurable {A : Set X} (hA : MeasurableSet A) (M : ℕ) :
    Measurable fun x : Fin M → X => count x A := by
  classical
  have hsum :
      Measurable (fun x : Fin M → X =>
        ∑ i : Fin M, A.indicator (fun _ : X => (1 : ℕ)) (x i)) := by
    exact Finset.measurable_sum _ fun i _ =>
      (measurable_const.indicator hA).comp (measurable_pi_apply i)
  simpa only [count, Finset.card_eq_sum_ones, Finset.sum_filter,
    Set.indicator_apply] using hsum

private theorem count_real_eq_sum {M : ℕ} (x : Fin M → X) (A : Set X) :
    (count x A : ℝ) =
      ∑ i : Fin M, A.indicator (fun _ : X => (1 : ℝ)) (x i) := by
  classical
  rw [count, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp [Finset.sum_filter, Set.indicator_apply]

private theorem count_indicator_integrable
    (μ : Measure X) [IsProbabilityMeasure μ] {A : Set X}
    (hA : MeasurableSet A) (M : ℕ) (i : Fin M) :
    Integrable
      (fun x : Fin M → X => A.indicator (fun _ : X => (1 : ℝ)) (x i))
      (Measure.pi fun _ => μ) := by
  classical
  exact (integrable_const (1 : ℝ)).indicator
    (hA.preimage (measurable_pi_apply i))

private theorem count_real_integrable
    (μ : Measure X) [IsProbabilityMeasure μ] {A : Set X}
    (hA : MeasurableSet A) (M : ℕ) :
    Integrable (fun x : Fin M → X => (count x A : ℝ))
      (Measure.pi fun _ => μ) := by
  classical
  have hsum :
      Integrable
        (fun x : Fin M → X =>
          ∑ i : Fin M, A.indicator (fun _ : X => (1 : ℝ)) (x i))
        (Measure.pi fun _ => μ) :=
    integrable_finset_sum _ fun i _ => count_indicator_integrable μ hA M i
  simpa only [count_real_eq_sum] using hsum

private theorem integral_count_real
    (μ : Measure X) [IsProbabilityMeasure μ] {A : Set X}
    (hA : MeasurableSet A) (M : ℕ) :
    (∫ x : Fin M → X, (count x A : ℝ) ∂Measure.pi fun _ => μ) =
      (M : ℝ) * μ.real A := by
  classical
  have hind : Integrable (A.indicator (fun _ : X => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  have hmean (i : Fin M) :
      (∫ x : Fin M → X,
        A.indicator (fun _ : X => (1 : ℝ)) (x i) ∂Measure.pi fun _ => μ) =
        μ.real A := by
    calc
      _ = ∫ y : X, A.indicator (fun _ : X => (1 : ℝ)) y ∂μ := by
        exact integral_comp_eval (μ := fun _ : Fin M => μ) (i := i)
          hind.aestronglyMeasurable
      _ = μ.real A := by
        simpa using (integral_indicator_const (μ := μ) (1 : ℝ) hA)
  calc
    _ = ∑ i : Fin M,
        ∫ x : Fin M → X,
          A.indicator (fun _ : X => (1 : ℝ)) (x i) ∂Measure.pi fun _ => μ := by
      simp_rw [count_real_eq_sum]
      exact integral_finset_sum _ fun i _ => count_indicator_integrable μ hA M i
    _ = (M : ℝ) * μ.real A := by
      simp [hmean]

private theorem count_centered_second_moment_le
    (μ : Measure X) [IsProbabilityMeasure μ] {A : Set X}
    (hA : MeasurableSet A) {M : ℕ} (hM : 1 ≤ M) :
    (∫ x : Fin M → X, ((count x A : ℝ) / M - μ.real A) ^ 2
      ∂Measure.pi fun _ => μ) ≤ 1 / (4 * M) := by
  classical
  have hMreal : (0 : ℝ) < M := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hM0 : (M : ℝ) ≠ 0 := ne_of_gt hMreal
  let b : X → ℝ := A.indicator (fun _ : X => (1 : ℝ))
  let ν : Measure (Fin M → X) := Measure.pi fun _ => μ
  have hbmeas : Measurable b := measurable_const.indicator hA
  have hbound (x : X) : b x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ A <;> simp [b, Set.indicator_apply, hx]
  have hblp : MemLp b 2 μ :=
    memLp_of_bounded (ae_of_all μ hbound) hbmeas.aestronglyMeasurable 2
  have hbvar : variance b μ ≤ (1 / 4 : ℝ) := by
    convert
      (variance_le_sq_of_bounded (ae_of_all μ hbound) hbmeas.aemeasurable)
      using 1 <;> norm_num
  have hvarcount :
      variance (fun x : Fin M → X => (count x A : ℝ)) ν =
        (M : ℝ) * variance b μ := by
    calc
      _ = variance (fun x : Fin M → X => ∑ i : Fin M, b (x i)) ν := by
        congr 1
        funext x
        exact count_real_eq_sum x A
      _ = ∑ _i : Fin M, variance b μ := by
        have hfun :
            (fun x : Fin M → X => ∑ i : Fin M, b (x i)) =
              ∑ i : Fin M, (fun x : Fin M → X => b (x i)) := by
          funext x
          simp only [Finset.sum_apply]
        rw [hfun]
        exact variance_sum_pi (μ := fun _ : Fin M => μ)
          (X := fun _ : Fin M => b) (fun _ => hblp)
      _ = (M : ℝ) * variance b μ := by
        simp [nsmul_eq_mul]
  let q : (Fin M → X) → ℝ := fun x => (count x A : ℝ) / M
  have hqmeas : Measurable q := by
    have hcount :
        Measurable (fun x : Fin M → X => (count x A : ℝ)) := by
      simp_rw [count_real_eq_sum]
      exact Finset.measurable_sum _ fun i _ =>
        (measurable_const.indicator hA).comp (measurable_pi_apply i)
    exact hcount.div_const (M : ℝ)
  have hqmean : (∫ x, q x ∂ν) = μ.real A := by
    change
      (∫ x : Fin M → X, (count x A : ℝ) / M
        ∂Measure.pi fun _ => μ) = μ.real A
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_count_real μ hA M]
    field_simp [hM0]
  have hsecond :
      (∫ x : Fin M → X, ((count x A : ℝ) / M - μ.real A) ^ 2 ∂ν) =
        variance (fun x : Fin M → X => (count x A : ℝ)) ν *
          ((M : ℝ)⁻¹) ^ 2 := by
    calc
      _ = variance q ν := by
        have hv := variance_eq_integral (μ := ν) hqmeas.aemeasurable
        rw [hqmean] at hv
        exact hv.symm
      _ = _ := by
        dsimp only [q]
        simp_rw [div_eq_mul_inv]
        exact variance_mul_const _ _ _
  change
    (∫ x : Fin M → X, ((count x A : ℝ) / M - μ.real A) ^ 2 ∂ν) ≤
      1 / (4 * M)
  rw [hsecond, hvarcount]
  calc
    (M : ℝ) * variance b μ * ((M : ℝ)⁻¹) ^ 2 ≤
        (M : ℝ) * (1 / 4 : ℝ) * ((M : ℝ)⁻¹) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbvar hMreal.le) (sq_nonneg _)
    _ = 1 / (4 * (M : ℝ)) := by
      field_simp [hM0] <;> ring

/-- The frequency of `A` has mean `μ(A)` and variance at most `1/(4M)`. -/
public theorem count_moments (μ : Measure X) [IsProbabilityMeasure μ] {A : Set X}
    (hA : MeasurableSet A) {M : ℕ} (hM : 1 ≤ M) :
    (∫ x : Fin M → X, ((count x A : ℝ) / M - μ.real A) ∂Measure.pi fun _ => μ) = 0 ∧
      (∫ x : Fin M → X, ((count x A : ℝ) / M - μ.real A) ^ 2 ∂Measure.pi fun _ => μ) ≤
        1 / (4 * M) := by
  constructor
  · have hM0 : (M : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hM))
    rw [integral_sub
      ((count_real_integrable μ hA M).div_const (M : ℝ))
      (integrable_const (μ.real A))]
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_count_real μ hA M]
    have hquot : (M : ℝ) * μ.real A * (M : ℝ)⁻¹ = μ.real A := by
      field_simp [hM0]
    rw [hquot]
    simp
  · exact count_centered_second_moment_le μ hA hM

/-- One-sided Hoeffding for independent evaluations of a centered function
whose values lie in an interval of length one. -/
private theorem count_bounded_sum_hoeffding
    (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf : Measurable f) (a : ℝ)
    (hbound : ∀ x, f x ∈ Icc a (a + 1))
    (hmean : (∫ x, f x ∂μ) = 0)
    {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin M => μ).real
        {x | (M : ℝ) * δ ≤ ∑ i : Fin M, f (x i)} ≤
      Real.exp (-2 * (M : ℝ) * δ ^ 2) := by
  classical
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hM
  have hsingle : HasSubgaussianMGF f (1 / 4 : NNReal) μ := by
    have hs := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      hf.aemeasurable (Filter.Eventually.of_forall hbound) hmean
    convert hs using 1 <;>
      norm_num [show a + 1 - a = (1 : ℝ) by ring]
  have hsub (i : Fin M) :
      HasSubgaussianMGF (fun x : Fin M → X => f (x i))
        (1 / 4 : NNReal) (Measure.pi fun _ : Fin M => μ) := by
    have hmap :
        HasSubgaussianMGF f (1 / 4 : NNReal)
          ((Measure.pi fun _ : Fin M => μ).map (fun x => x i)) := by
      rw [(measurePreserving_eval (fun _ : Fin M => μ) i).map_eq]
      exact hsingle
    exact HasSubgaussianMGF.of_map
      (measurable_pi_apply i).aemeasurable hmap
  have hind :
      iIndepFun (fun (i : Fin M) (x : Fin M → X) => f (x i))
        (Measure.pi fun _ : Fin M => μ) :=
    iIndepFun_pi (fun _ : Fin M => hf.aemeasurable)
  have hthreshold : 0 ≤ (M : ℝ) * δ :=
    mul_nonneg hMreal.le hδ.le
  have ht :
      (Measure.pi fun _ : Fin M => μ).real
          {x | (M : ℝ) * δ ≤ ∑ i : Fin M, f (x i)} ≤
        Real.exp (-((M : ℝ) * δ) ^ 2 /
          (2 * ∑ _i : Fin M, ((1 / 4 : NNReal) : ℝ))) := by
    simpa only [NNReal.coe_sum] using
      (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
        (c := fun _ : Fin M => (1 / 4 : NNReal))
        (s := Finset.univ) hind (fun i _ => hsub i) hthreshold)
  have hdenom :
      (2 : ℝ) * (∑ _i : Fin M, ((1 / 4 : NNReal) : ℝ)) =
        (M : ℝ) / 2 := by
    norm_num [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] <;> ring
  have hexponent :
      -((M : ℝ) * δ) ^ 2 /
          (2 * ∑ _i : Fin M, ((1 / 4 : NNReal) : ℝ)) =
        -2 * (M : ℝ) * δ ^ 2 := by
    rw [hdenom]
    field_simp [ne_of_gt hMreal] <;> ring
  simpa only [hexponent] using ht

/-- Hoeffding's inequality for the frequency of `A`. -/
public theorem count_hoeffding (μ : Measure X) [IsProbabilityMeasure μ] {A : Set X}
    (hA : MeasurableSet A) {M : ℕ} (hM : 1 ≤ M) {γ : ℝ} (hγ : 0 < γ) :
    (Measure.pi fun _ : Fin M => μ).real {x | γ ≤ |(count x A : ℝ) / M - μ.real A|} ≤
      2 * Real.exp (-2 * M * γ ^ 2) := by
  classical
  have hMpos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one hM
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hMpos
  let f : X → ℝ := fun x =>
    A.indicator (fun _ : X => (1 : ℝ)) x - μ.real A
  let g : X → ℝ := fun x => -f x
  have hf : Measurable f :=
    (measurable_const.indicator hA).sub measurable_const
  have hg : Measurable g := hf.neg
  have hfbound (x : X) :
      f x ∈ Icc (-μ.real A) (-μ.real A + 1) := by
    have h01 :
        A.indicator (fun _ : X => (1 : ℝ)) x ∈ Icc (0 : ℝ) 1 := by
      by_cases hx : x ∈ A <;> simp [Set.indicator_apply, hx]
    constructor <;> dsimp only [f] <;> linarith [h01.1, h01.2]
  have hgbound (x : X) :
      g x ∈ Icc (μ.real A - 1) ((μ.real A - 1) + 1) := by
    have hx := hfbound x
    change μ.real A - 1 ≤ -f x ∧ -f x ≤ (μ.real A - 1) + 1
    constructor <;> linarith [hx.1, hx.2]
  have hI :
      (∫ x : X, A.indicator (fun _ : X => (1 : ℝ)) x ∂μ) = μ.real A := by
    simpa using (integral_indicator_const (μ := μ) (1 : ℝ) hA)
  have hfmean : (∫ x, f x ∂μ) = 0 := by
    dsimp only [f]
    rw [integral_sub ((integrable_const (1 : ℝ)).indicator hA)
      (integrable_const (μ.real A))]
    rw [hI]
    simp
  have hgmean : (∫ x, g x ∂μ) = 0 := by
    simpa only [g, integral_neg, hfmean, neg_zero]
  have hsum (x : Fin M → X) :
      (∑ i : Fin M, f (x i)) =
        (count x A : ℝ) - (M : ℝ) * μ.real A := by
    dsimp only [f]
    rw [Finset.sum_sub_distrib, ← count_real_eq_sum]
    simp [nsmul_eq_mul]
  have hscaled (x : Fin M → X) :
      (∑ i : Fin M, f (x i)) =
        (M : ℝ) * ((count x A : ℝ) / M - μ.real A) := by
    rw [hsum]
    field_simp [ne_of_gt hMreal] <;> ring
  have hscaledg (x : Fin M → X) :
      (∑ i : Fin M, g (x i)) =
        (M : ℝ) * (-((count x A : ℝ) / M - μ.real A)) := by
    calc
      _ = -(∑ i : Fin M, f (x i)) := by
        simp only [g, Finset.sum_neg_distrib]
      _ = _ := by
        rw [hscaled]
        ring
  let ν : Measure (Fin M → X) := Measure.pi fun _ => μ
  let B : Set (Fin M → X) :=
    {x | (M : ℝ) * γ ≤ ∑ i : Fin M, f (x i)}
  let C : Set (Fin M → X) :=
    {x | (M : ℝ) * γ ≤ ∑ i : Fin M, g (x i)}
  have hplus :
      ν.real B ≤ Real.exp (-2 * (M : ℝ) * γ ^ 2) :=
    count_bounded_sum_hoeffding μ f hf (-μ.real A)
      hfbound hfmean hMpos hγ
  have hminus :
      ν.real C ≤ Real.exp (-2 * (M : ℝ) * γ ^ 2) :=
    count_bounded_sum_hoeffding μ g hg (μ.real A - 1)
      hgbound hgmean hMpos hγ
  have hevent :
      {x : Fin M → X | γ ≤ |(count x A : ℝ) / M - μ.real A|} =
        B ∪ C := by
    ext x
    change (γ ≤ |(count x A : ℝ) / M - μ.real A|) ↔
      ((M : ℝ) * γ ≤ ∑ i : Fin M, f (x i)) ∨
        ((M : ℝ) * γ ≤ ∑ i : Fin M, g (x i))
    rw [hscaled x, hscaledg x]
    have hcancel (u v : ℝ) :
        (M : ℝ) * u ≤ (M : ℝ) * v ↔ u ≤ v := by
      constructor
      · intro huv
        by_contra h
        have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge h) hMreal
        exact (not_lt_of_ge huv) hlt
      · intro huv
        exact mul_le_mul_of_nonneg_left huv hMreal.le
    simp only [hcancel]
    exact le_abs
  have hunion : ν.real (B ∪ C) ≤ ν.real B + ν.real C := by
    change (ν (B ∪ C)).toReal ≤ (ν B).toReal + (ν C).toReal
    calc
      (ν (B ∪ C)).toReal ≤ (ν B + ν C).toReal :=
        ENNReal.toReal_mono (by finiteness) (measure_union_le B C)
      _ = (ν B).toReal + (ν C).toReal :=
        ENNReal.toReal_add (by finiteness) (by finiteness)
  change ν.real {x | γ ≤ |(count x A : ℝ) / M - μ.real A|} ≤ _
  rw [hevent]
  calc
    ν.real (B ∪ C) ≤ ν.real B + ν.real C := hunion
    _ ≤ Real.exp (-2 * (M : ℝ) * γ ^ 2) +
        Real.exp (-2 * (M : ℝ) * γ ^ 2) :=
      add_le_add hplus hminus
    _ = 2 * Real.exp (-2 * (M : ℝ) * γ ^ 2) := by ring

end ChromatinGCI
