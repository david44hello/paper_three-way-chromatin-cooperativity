-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Proofs.ChiSq
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # A standard Gaussian vector split into its first two coordinates and the rest -/

open MeasureTheory ProbabilityTheory Set Filter Topology

noncomputable section
namespace ChromatinGCI

/-- The vector with first coordinates `z` and last coordinates `w`. -/
@[expose] public def glue {n : ℕ} (p : Space 2 × Space n) : Space (2 + n) :=
  WithLp.toLp 2 (Fin.append (fun i => p.1 i) fun i => p.2 i)

public theorem glue_left {n : ℕ} (p : Space 2 × Space n) (i : Fin 2) :
    glue p (Fin.castAdd n i) = p.1 i := Fin.append_left _ _ i

public theorem glue_right {n : ℕ} (p : Space 2 × Space n) (i : Fin n) :
    glue p (Fin.natAdd 2 i) = p.2 i := Fin.append_right _ _ i

public theorem glue_measurable {n : ℕ} : Measurable (glue (n := n)) := by
  have h : Measurable fun p : Space 2 × Space n =>
      (Fin.append (fun i => p.1 i) fun i => p.2 i : Fin (2 + n) → ℝ) := by
    refine measurable_pi_iff.2 fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      exact (by fun_prop : Continuous fun p : Space 2 × Space n => p.1 i).measurable
    · simp only [Fin.append_right]
      exact (by fun_prop : Continuous fun p : Space 2 × Space n => p.2 i).measurable
  exact (WithLp.measurable_toLp 2 _).comp h

public theorem glue_norm_sq {n : ℕ} (p : Space 2 × Space n) :
    ‖glue p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  simp only [glue_left, glue_right]

/-- Gluing two independent standard Gaussian vectors gives a standard Gaussian vector. -/
public theorem glue_law (n : ℕ) :
    ((stdGaussian (Space 2)).prod (stdGaussian (Space n))).map glue =
      stdGaussian (Space (2 + n)) := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  set t₁ : Space 2 := WithLp.toLp 2 fun i => t (Fin.castAdd n i) with ht₁
  set t₂ : Space n := WithLp.toLp 2 fun i => t (Fin.natAdd 2 i) with ht₂
  have hinner : ∀ p : Space 2 × Space n,
      inner ℝ (glue p) t = inner ℝ p.1 t₁ + inner ℝ p.2 t₂ := by
    intro p
    rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add]
    simp only [glue_left, glue_right, ht₁, ht₂]
  have hnorm : ‖t‖ ^ 2 = ‖t₁‖ ^ 2 + ‖t₂‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  have h1 : charFun (((stdGaussian (Space 2)).prod (stdGaussian (Space n))).map glue) t =
      charFun (stdGaussian (Space 2)) t₁ * charFun (stdGaussian (Space n)) t₂ := by
    rw [charFun_apply, charFun_apply, charFun_apply, integral_map glue_measurable.aemeasurable
      (by fun_prop), ← integral_prod_mul]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [hinner]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h1, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have h2 : ((‖t‖ : ℝ) : ℂ) ^ 2 = (‖t₁‖ : ℂ) ^ 2 + (‖t₂‖ : ℂ) ^ 2 := by exact_mod_cast hnorm
  rw [h2]
  ring

public theorem real_prod_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {T : Set (X × Y)} (hT : MeasurableSet T) :
    (μ.prod ν).real T = ∫ x, ν.real (Prod.mk x ⁻¹' T) ∂μ := by
  rw [measureReal_def, Measure.prod_apply hT, ← integral_toReal
    (measurable_measure_prodMk_left hT).aemeasurable (.of_forall fun x => measure_lt_top _ _)]
  rfl

theorem ball_section {n : ℕ} (s : ℝ) (z : Space 2) :
    (stdGaussian (Space n)).real {w | ‖z‖ ^ 2 + ‖w‖ ^ 2 ≤ s} = chiSqCDF n (s - ‖z‖ ^ 2) := by
  unfold chiSqCDF
  congr 1
  ext w
  simp only [mem_ofPred_eq]
  constructor <;> intro h <;> linarith

theorem split_measurableSet {n : ℕ} (s : ℝ) :
    MeasurableSet {p : Space 2 × Space n | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ s} :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

/-- The `χ²_{2+n}` distribution function, conditioned on the first two coordinates. -/
public theorem chiSqCDF_split (n : ℕ) (s : ℝ) :
    chiSqCDF (2 + n) s = ∫ z : Space 2, chiSqCDF n (s - ‖z‖ ^ 2) ∂stdGaussian (Space 2) := by
  have hball : MeasurableSet {u : Space (2 + n) | ‖u‖ ^ 2 ≤ s} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have h1 : glue ⁻¹' {u : Space (2 + n) | ‖u‖ ^ 2 ≤ s} =
      {p : Space 2 × Space n | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ s} := by
    ext p
    simp only [mem_preimage, mem_ofPred_eq, glue_norm_sq]
  rw [chiSqCDF, ← glue_law, map_measureReal_apply glue_measurable hball, h1,
    real_prod_apply _ _ (split_measurableSet s)]
  exact integral_congr_ae (.of_forall fun z => ball_section s z)

/-- Two vectors that share their first two coordinates: `u` and `v` are independent, the first event
is about `u`, the second one about the first two coordinates of `u` and the rest of `v`. -/
public theorem shared_split (n : ℕ) (s : ℝ) (head tail : Space (2 + n) → ℝ)
    (hhead : Measurable head) (htail : Measurable tail)
    (h1 : ∀ p : Space 2 × Space n, head (glue p) = ‖p.1‖ ^ 2)
    (h2 : ∀ p : Space 2 × Space n, tail (glue p) = ‖p.2‖ ^ 2) :
    ((stdGaussian (Space (2 + n))).prod (stdGaussian (Space (2 + n)))).real
        {q | head q.1 + tail q.1 ≤ s ∧ head q.1 + tail q.2 ≤ s} =
      ∫ z : Space 2, chiSqCDF n (s - ‖z‖ ^ 2) * chiSqCDF n (s - ‖z‖ ^ 2)
        ∂stdGaussian (Space 2) := by
  have hT : MeasurableSet {q : Space (2 + n) × Space (2 + n) |
      head q.1 + tail q.1 ≤ s ∧ head q.1 + tail q.2 ≤ s} := by
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_le ((hhead.comp measurable_fst).add (htail.comp measurable_fst))
        measurable_const
    · exact measurableSet_le ((hhead.comp measurable_fst).add (htail.comp measurable_snd))
        measurable_const
  -- the law of the tail of `v`
  have htaillaw : ∀ r : ℝ, (stdGaussian (Space (2 + n))).real {v | tail v ≤ r} = chiSqCDF n r := by
    intro r
    rw [← glue_law, map_measureReal_apply glue_measurable (measurableSet_le htail measurable_const)]
    have h3 : glue ⁻¹' {v : Space (2 + n) | tail v ≤ r} =
        (univ : Set (Space 2)) ×ˢ {w : Space n | ‖w‖ ^ 2 ≤ r} := by
      ext p
      simp only [mem_preimage, mem_ofPred_eq, h2, mem_prod, mem_univ, true_and]
    rw [h3, measureReal_def, Measure.prod_prod, measure_univ, one_mul]
    rfl
  have hcdf : Measurable fun r : ℝ => chiSqCDF n r := (chiSqCDF_monotone (d := n)).measurable
  have hsec : ∀ u : Space (2 + n), (stdGaussian (Space (2 + n))).real
      (Prod.mk u ⁻¹' {q | head q.1 + tail q.1 ≤ s ∧ head q.1 + tail q.2 ≤ s}) =
      {u : Space (2 + n) | head u + tail u ≤ s}.indicator (fun u => chiSqCDF n (s - head u)) u := by
    intro u
    by_cases hu : head u + tail u ≤ s
    · rw [indicator_of_mem (show u ∈ {u : Space (2 + n) | head u + tail u ≤ s} from hu),
        ← htaillaw]
      congr 1
      ext v
      simp only [mem_preimage, mem_ofPred_eq, hu, true_and]
      constructor <;> intro h <;> linarith
    · rw [indicator_of_notMem (show u ∉ {u : Space (2 + n) | head u + tail u ≤ s} from hu)]
      have h3 : Prod.mk u ⁻¹' {q : Space (2 + n) × Space (2 + n) |
          head q.1 + tail q.1 ≤ s ∧ head q.1 + tail q.2 ≤ s} = ∅ := by
        ext v
        simp only [mem_preimage, mem_ofPred_eq, hu, false_and, mem_empty_iff_false]
      rw [h3, measureReal_empty]
  have hset : MeasurableSet {u : Space (2 + n) | head u + tail u ≤ s} :=
    measurableSet_le (hhead.add htail) measurable_const
  have hf : Measurable ({u : Space (2 + n) | head u + tail u ≤ s}.indicator
      fun u => chiSqCDF n (s - head u)) :=
    (hcdf.comp (measurable_const.sub hhead)).indicator hset
  have hg : Measurable fun p : Space 2 × Space n =>
      {p : Space 2 × Space n | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ s}.indicator
        (fun p => chiSqCDF n (s - ‖p.1‖ ^ 2)) p :=
    (hcdf.comp (by fun_prop : Continuous fun p : Space 2 × Space n =>
      s - ‖p.1‖ ^ 2).measurable).indicator (split_measurableSet s)
  rw [real_prod_apply _ _ hT, integral_congr_ae (.of_forall hsec)]
  rw [← glue_law, integral_map glue_measurable.aemeasurable (by
    exact hf.aestronglyMeasurable)]
  have h4 : ∀ p : Space 2 × Space n, {u : Space (2 + n) | head u + tail u ≤ s}.indicator
      (fun u => chiSqCDF n (s - head u)) (glue p) =
      {p : Space 2 × Space n | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ s}.indicator
        (fun p => chiSqCDF n (s - ‖p.1‖ ^ 2)) p := by
    intro p
    simp only [indicator, mem_ofPred_eq, h1, h2]
  rw [integral_congr_ae (.of_forall h4), integral_prod _ (by
    refine Integrable.of_bound hg.aestronglyMeasurable 1 (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_le]
    by_cases hp : p ∈ {p : Space 2 × Space n | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ s}
    · rw [indicator_of_mem hp]
      exact ⟨by linarith [chiSqCDF_nonneg (d := n) (s - ‖p.1‖ ^ 2)], chiSqCDF_le_one _⟩
    · rw [indicator_of_notMem hp]
      norm_num)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have h5 : (fun w : Space n => {p : Space 2 × Space n | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ s}.indicator
      (fun p => chiSqCDF n (s - ‖p.1‖ ^ 2)) (z, w)) =
      {w : Space n | ‖z‖ ^ 2 + ‖w‖ ^ 2 ≤ s}.indicator fun _ => chiSqCDF n (s - ‖z‖ ^ 2) := by
    ext w
    simp only [indicator, mem_ofPred_eq]
  have hw : MeasurableSet {w : Space n | ‖z‖ ^ 2 + ‖w‖ ^ 2 ≤ s} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  simp only [h5]
  rw [integral_indicator_const _ hw, ball_section, smul_eq_mul]

end ChromatinGCI
