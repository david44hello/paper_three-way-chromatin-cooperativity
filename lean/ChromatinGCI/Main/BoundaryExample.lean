-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Probability.ConditionalProbability

/-! # The remark after Theorem 1: a contact map on the relative boundary -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace ChromatinGCI

/-- Outer regularity gives an open cover of the rationals of arbitrarily small measure. -/
private lemma boundary_small_open_cover :
    ∃ U : Set ℝ, IsOpen U ∧
      (∀ q : ℚ, (q : ℝ) ∈ U) ∧ volume U < (1 / 2 : ℝ≥0∞) := by
  let A : Set ℝ := Set.range (fun q : ℚ => (q : ℝ))
  have hnull : volume A = 0 := by
    exact (Set.countable_range (fun q : ℚ => (q : ℝ))).measure_zero volume
  obtain ⟨U, hAU, hUopen, hUsmall⟩ :=
    A.exists_isOpen_lt_of_lt (μ := volume) (1 / 2 : ℝ≥0∞)
      (by rw [hnull]; norm_num)
  refine ⟨U, hUopen, ?_, hUsmall⟩
  intro q
  exact hAU ⟨q, rfl⟩

private lemma boundary_open_meets_cover {U V : Set ℝ}
    (hrat : ∀ q : ℚ, (q : ℝ) ∈ U)
    (hV : IsOpen V) (hne : V.Nonempty) :
    (V ∩ U).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV x hx
  obtain ⟨q, hqlo, hqhi⟩ :=
    exists_rat_btwn (show x - r < x + r by linarith)
  refine ⟨(q : ℝ), hball ?_, hrat q⟩
  rw [Metric.mem_ball, Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma boundary_open_volume_pos {V : Set ℝ}
    (hV : IsOpen V) (hne : V.Nonempty) :
    0 < volume V := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV x hx
  have hsub : Ioo (x - r) (x + r) ⊆ V := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hpos : 0 < volume (Ioo (x - r) (x + r)) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  exact lt_of_lt_of_le hpos (measure_mono hsub)

/-- The closed contact set has positive measure, while its complement has positive measure
inside every open set meeting the interior of the unit interval. -/
private lemma boundary_contact_set :
    ∃ K : Set ℝ, IsClosed K ∧ interior K = ∅ ∧
      0 < (volume.restrict (Icc (0 : ℝ) 1)) K ∧
      ∀ V : Set ℝ, IsOpen V → (V ∩ Ioo 0 1).Nonempty →
        0 < (volume.restrict (Icc (0 : ℝ) 1)) (V ∩ Kᶜ) := by
  obtain ⟨U, hopen, hrat, hsmall⟩ := boundary_small_open_cover
  let K : Set ℝ := Icc 0 1 \ U
  have hclosed : IsClosed K := by
    change IsClosed (Icc (0 : ℝ) 1 ∩ Uᶜ)
    exact isClosed_Icc.inter hopen.isClosed_compl
  have hsubset : K ⊆ Icc (0 : ℝ) 1 := fun _ hx => hx.1
  have hempty : interior K = ∅ := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hyU⟩ :=
        boundary_open_meets_cover hrat isOpen_interior ⟨x, hx⟩
      exact (interior_subset hy).2 hyU
    · intro hx
      exact False.elim hx
  have hKpos : 0 < volume K := by
    by_contra h
    have hz : volume K = 0 :=
      le_antisymm (le_of_not_gt h) bot_le
    have hcover : Icc (0 : ℝ) 1 ⊆ K ∪ U := by
      intro x hx
      by_cases hxU : x ∈ U
      · exact Or.inr hxU
      · exact Or.inl ⟨hx, hxU⟩
    have hle : (1 : ℝ≥0∞) ≤ volume U := by
      calc
        1 = volume (Icc (0 : ℝ) 1) := by simp [Real.volume_Icc]
        _ ≤ volume (K ∪ U) := measure_mono hcover
        _ ≤ volume K + volume U := measure_union_le K U
        _ = volume U := by rw [hz, zero_add]
    have hsmallone : volume U < 1 :=
      lt_trans hsmall (by norm_num)
    exact (not_le_of_gt hsmallone) hle
  have hbaseK : 0 < (volume.restrict (Icc (0 : ℝ) 1)) K := by
    rw [Measure.restrict_apply hclosed.measurableSet,
      Set.inter_eq_left.mpr hsubset]
    exact hKpos
  refine ⟨K, hclosed, hempty, hbaseK, ?_⟩
  intro V hV hmeet
  have hWne : ((V ∩ Ioo (0 : ℝ) 1) ∩ U).Nonempty :=
    boundary_open_meets_cover hrat (hV.inter isOpen_Ioo) hmeet
  have hWpos : 0 < volume ((V ∩ Ioo (0 : ℝ) 1) ∩ U) :=
    boundary_open_volume_pos ((hV.inter isOpen_Ioo).inter hopen) hWne
  rw [Measure.restrict_apply (hV.measurableSet.inter hclosed.measurableSet.compl)]
  apply lt_of_lt_of_le hWpos
  apply measure_mono
  rintro x ⟨⟨hxV, hxI⟩, hxU⟩
  exact ⟨⟨hxV, fun hxK => hxK.2 hxU⟩, ⟨hxI.1.le, hxI.2.le⟩⟩

private lemma boundary_uniform_probability :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := by
  constructor
  simp [Real.volume_Icc]

/-- Conditioning on the complement removes all mass from the contact set and preserves
positivity whenever the corresponding intersection has positive original measure. -/
private lemma boundary_conditional_properties
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {K : Set ℝ}
    (hclosed : IsClosed K) (hc : 0 < ν Kᶜ) :
    IsProbabilityMeasure (ν[|Kᶜ]) ∧
      ν[|Kᶜ] ≪ ν ∧
      (ν[|Kᶜ]) K = 0 ∧
      ∀ V : Set ℝ, IsOpen V → 0 < ν (V ∩ Kᶜ) →
        0 < (ν[|Kᶜ]) V := by
  have hformula : ν[|Kᶜ] = (ν Kᶜ)⁻¹ • ν.restrict Kᶜ := rfl
  have hprob : IsProbabilityMeasure (ν[|Kᶜ]) := by
    refine ⟨?_⟩
    rw [hformula, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ]
    change (ν Kᶜ)⁻¹ * ν (univ ∩ Kᶜ) = 1
    rw [Set.univ_inter]
    exact ENNReal.inv_mul_cancel (ne_of_gt hc) (measure_ne_top ν Kᶜ)
  have hac : ν[|Kᶜ] ≪ ν := by
    intro A hA
    have hz : (ν.restrict Kᶜ) A = 0 := by
      rw [Measure.restrict_apply' hclosed.measurableSet.compl]
      exact measure_mono_null Set.inter_subset_left hA
    rw [hformula, Measure.smul_apply, hz]
    simp
  have hzero : (ν[|Kᶜ]) K = 0 := by
    rw [hformula, Measure.smul_apply, Measure.restrict_apply hclosed.measurableSet]
    simp
  refine ⟨hprob, hac, hzero, ?_⟩
  intro V hV hpos
  rw [hformula, Measure.smul_apply, Measure.restrict_apply hV.measurableSet]
  change 0 < (ν Kᶜ)⁻¹ * ν (V ∩ Kᶜ)
  have hinv : 0 < (ν Kᶜ)⁻¹ := by
    simpa only [pos_iff_ne_zero, ne_eq, ENNReal.inv_eq_zero] using
      (measure_ne_top ν Kᶜ)
  exact pos_iff_ne_zero.mpr
    (mul_ne_zero (ne_of_gt hinv) (ne_of_gt hpos))

private lemma boundary_mean_zero {ν : Measure ℝ} {K : Set ℝ}
    (hzero : ν K = 0) :
    meanVec ν (fun x (_ : Fin 1) => K.indicator (1 : ℝ → ℝ) x) = 0 := by
  funext a
  change (∫ x : ℝ, K.indicator (1 : ℝ → ℝ) x ∂ν) = 0
  have hae : ∀ᵐ x ∂ν, x ∉ K := by
    rw [ae_iff]
    simpa using hzero
  apply integral_eq_zero_of_ae
  filter_upwards [hae] with x hx
  simp [hx]

private lemma boundary_mean_nonnegative (ν : Measure ℝ) (K : Set ℝ)
    (a : Fin 1) :
    0 ≤ meanVec ν (fun x (_ : Fin 1) => K.indicator (1 : ℝ → ℝ) x) a := by
  change 0 ≤ ∫ x : ℝ, K.indicator (1 : ℝ → ℝ) x ∂ν
  apply integral_nonneg
  intro x
  by_cases hx : x ∈ K <;> simp [hx]

private lemma boundary_mean_positive
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {K : Set ℝ}
    (hclosed : IsClosed K) (hpos : 0 < ν K) :
    0 < meanVec ν (fun x (_ : Fin 1) => K.indicator (1 : ℝ → ℝ) x) 0 := by
  have hvalue :
      meanVec ν (fun x (_ : Fin 1) => K.indicator (1 : ℝ → ℝ) x) 0 =
        (ν K).toReal := by
    change (∫ x : ℝ, K.indicator (1 : ℝ → ℝ) x ∂ν) = (ν K).toReal
    rw [integral_indicator hclosed.measurableSet]
    change (∫ _ : ℝ, (1 : ℝ) ∂ν.restrict K) = (ν K).toReal
    rw [integral_const]
    change ((ν.restrict K) univ).toReal * (1 : ℝ) = (ν K).toReal
    rw [mul_one, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  rw [hvalue]
  exact ENNReal.toReal_pos (ne_of_gt hpos) (measure_ne_top ν K)

/-- A subset of the nonnegative half-line containing zero and a positive point cannot
have zero in its intrinsic interior. -/
private lemma boundary_zero_not_intrinsicInterior
    {S : Set (Fin 1 → ℝ)}
    (hzero : (0 : Fin 1 → ℝ) ∈ S)
    (hnonnegative : ∀ P ∈ S, 0 ≤ P 0)
    (hpositive : ∃ P ∈ S, 0 < P 0) :
    (0 : Fin 1 → ℝ) ∉ intrinsicInterior ℝ S := by
  intro hintr
  change (0 : Fin 1 → ℝ) ∈
    ((Subtype.val : affineSpan ℝ S → (Fin 1 → ℝ)) ''
      interior ((Subtype.val : affineSpan ℝ S → (Fin 1 → ℝ)) ⁻¹' S)) at hintr
  obtain ⟨z, hz, hz0⟩ := hintr
  obtain ⟨P, hP, hPpos⟩ := hpositive
  have h0A : (0 : Fin 1 → ℝ) ∈ affineSpan ℝ S :=
    mem_affineSpan ℝ hzero
  have hPA : P ∈ affineSpan ℝ S :=
    mem_affineSpan ℝ hP
  have hsmul (t : ℝ) : t • P ∈ affineSpan ℝ S := by
    have hmem :
        t • (P -ᵥ (0 : Fin 1 → ℝ)) +ᵥ (0 : Fin 1 → ℝ) ∈
          affineSpan ℝ S := by
      apply AffineSubspace.smul_vsub_vadd_mem <;> assumption
    simpa only [vsub_eq_sub, vadd_eq_add, sub_zero, add_zero] using hmem
  let f : ℝ → affineSpan ℝ S := fun t => ⟨t • P, hsmul t⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact continuous_id.smul continuous_const
  have hf0 : f 0 = z := by
    apply Subtype.ext
    change (0 : ℝ) • P = (z : Fin 1 → ℝ)
    simpa only [zero_smul] using hz0.symm
  let W : Set ℝ :=
    f ⁻¹' interior ((Subtype.val : affineSpan ℝ S → (Fin 1 → ℝ)) ⁻¹' S)
  have hW : IsOpen W :=
    isOpen_interior.preimage hf
  have hW0 : (0 : ℝ) ∈ W := by
    change f 0 ∈
      interior ((Subtype.val : affineSpan ℝ S → (Fin 1 → ℝ)) ⁻¹' S)
    rw [hf0]
    exact hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW 0 hW0
  have ht : -(r / 2) ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_neg (by linarith : -(r / 2) < 0)]
    linarith
  have hinside : f (-(r / 2)) ∈
      (Subtype.val : affineSpan ℝ S → (Fin 1 → ℝ)) ⁻¹' S :=
    interior_subset (hball ht)
  have hnonneg := hnonnegative ((-(r / 2)) • P) hinside
  change 0 ≤ (-(r / 2)) * P 0 at hnonneg
  exact (not_le_of_gt
    (mul_neg_of_neg_of_pos (by linarith : -(r / 2) < 0) hPpos)) hnonneg

/-- Condition the uniform law `μ₀` on `[0, 1]` on the complement of a closed contact set `K` of
positive measure without inner points (a fat Cantor set). The conditioned law `μ` charges every open
set that meets `(0, 1)`, but its contact map is `0`, on the relative boundary of `𝒫(μ₀)`. -/
public theorem boundary_example_proof :
    ∃ K : Set ℝ, IsClosed K ∧ interior K = ∅ ∧
      let μ₀ : Measure ℝ := volume.restrict (Icc 0 1)
      let μ : Measure ℝ := μ₀[|Kᶜ]
      let C : ℝ → Fin 1 → ℝ := fun x _ => K.indicator 1 x
      IsProbabilityMeasure μ₀ ∧ IsProbabilityMeasure μ ∧ 0 < μ₀ K ∧ μ ≪ μ₀ ∧
        (∀ U : Set ℝ, IsOpen U → (U ∩ Ioo 0 1).Nonempty → 0 < μ U) ∧
        meanVec μ C = 0 ∧ meanVec μ C ∈ realizable μ₀ C ∧
        meanVec μ C ∉ intrinsicInterior ℝ (realizable μ₀ C) := by
  obtain ⟨K, hclosed, hempty, hKpos, hpatch⟩ := boundary_contact_set
  let μ₀ : Measure ℝ := volume.restrict (Icc 0 1)
  let μ : Measure ℝ := μ₀[|Kᶜ]
  let C : ℝ → Fin 1 → ℝ := fun x _ => K.indicator 1 x
  have hμ₀prob : IsProbabilityMeasure μ₀ := boundary_uniform_probability
  letI : IsProbabilityMeasure μ₀ := hμ₀prob
  have hc : 0 < μ₀ Kᶜ := by
    have hi : (univ ∩ Ioo (0 : ℝ) 1).Nonempty := by
      refine ⟨1 / 2, Set.mem_univ _, ?_, ?_⟩ <;> norm_num
    have hp := hpatch univ isOpen_univ hi
    simpa only [Set.univ_inter] using hp
  obtain ⟨hμprob, hac, hzero, hpositive⟩ :=
    boundary_conditional_properties (ν := μ₀) hclosed hc
  have hmean : meanVec μ C = 0 := boundary_mean_zero hzero
  have hmem : meanVec μ C ∈ realizable μ₀ C :=
    ⟨μ, hμprob, hac, rfl⟩
  have hboundary :
      meanVec μ C ∉ intrinsicInterior ℝ (realizable μ₀ C) := by
    rw [hmean]
    apply boundary_zero_not_intrinsicInterior
    · simpa only [hmean] using hmem
    · intro P hP
      obtain ⟨ν, hνprob, hνac, hνmean⟩ := hP
      rw [← hνmean]
      exact boundary_mean_nonnegative ν K 0
    · refine ⟨meanVec μ₀ C, ?_, ?_⟩
      · exact ⟨μ₀, hμ₀prob, (fun _ h => h), rfl⟩
      · exact boundary_mean_positive (ν := μ₀) hclosed hKpos
  refine ⟨K, hclosed, hempty, hμ₀prob, hμprob, hKpos, hac, ?_,
    hmean, hmem, hboundary⟩
  intro V hV hmeet
  exact hpositive V hV (hpatch V hV hmeet)

end ChromatinGCI
