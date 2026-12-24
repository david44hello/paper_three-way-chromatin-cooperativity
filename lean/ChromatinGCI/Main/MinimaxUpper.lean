-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Proofs.PolymerGCI
public import ChromatinGCI.Proofs.Royen
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-! # Theorem 6(2): enough observations for a test -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction

noncomputable section
namespace ChromatinGCI

/-- Polymers in the null class satisfy `P_ij P_jk ≤ P_{j;ik}`. -/
public theorem nullLaws_excess {N d : ℕ} [NeZero N] {μ : Measure (Config N d)}
    (hμ : μ ∈ nullLaws N d) (i j k : Fin N) {R : ℝ} (hR : 0 < R) :
    pairProb μ i j R * pairProb μ j k R ≤ wedgeProb μ i j k R R := by
  rcases hμ with ⟨hprob, hnull⟩
  letI : IsProbabilityMeasure μ := hprob
  have hc : Correlated (μ.map diffVec) := by
    rcases hnull with hg | ⟨ν, γ, hν, hγ, heq⟩
    · exact hg.correlated royenGCI_proof
    · letI : IsProbabilityMeasure ν := hν
      exact diff_scale_correlated royenGCI_proof ν γ hγ heq
  by_cases hi : 0 < pairProb μ i j R
  · by_cases hj : 0 < pairProb μ j k R
    · have hratio :
          (1 : ℝ) ≤ wedgeProb μ i j k R R /
            (pairProb μ i j R * pairProb μ j k R) :=
        (diff_triplet hc i j k R R R hR hR hR).1 hi hj
      simpa only [one_mul] using
        (le_div_iff₀ (mul_pos hi hj)).mp hratio
    · have hj0 : pairProb μ j k R = 0 :=
        le_antisymm (le_of_not_gt hj) ENNReal.toReal_nonneg
      rw [hj0, mul_zero]
      exact ENNReal.toReal_nonneg
  · have hi0 : pairProb μ i j R = 0 :=
      le_antisymm (le_of_not_gt hi) ENNReal.toReal_nonneg
    rw [hi0, zero_mul]
    exact ENNReal.toReal_nonneg

private lemma minimax_ball_measurable {N d : ℕ} (i j : Fin N) (R : ℝ) :
    MeasurableSet (ballEvent (d := d) i j R) := by
  change MeasurableSet {r : Config N d | ‖r i - r j‖ ≤ R}
  exact
    (isClosed_le ((continuous_apply i).sub (continuous_apply j)).norm
      continuous_const).measurableSet

private lemma plugin_product_error {a b ap bp : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hbp : bp ∈ Icc (0 : ℝ) 1) :
    |ap * bp - a * b| ≤ |ap - a| + |bp - b| := by
  have ha_abs : |a| ≤ 1 := by
    rw [abs_of_nonneg ha.1]
    exact ha.2
  have hbp_abs : |bp| ≤ 1 := by
    rw [abs_of_nonneg hbp.1]
    exact hbp.2
  calc
    |ap * bp - a * b| = |(ap - a) * bp + a * (bp - b)| := by
      congr 1 <;> ring
    _ ≤ |(ap - a) * bp| + |a * (bp - b)| := abs_add_le _ _
    _ = |ap - a| * |bp| + |a| * |bp - b| := by
      simp only [abs_mul]
    _ ≤ |ap - a| * 1 + 1 * |bp - b| :=
      add_le_add
        (mul_le_mul_of_nonneg_left hbp_abs (abs_nonneg _))
        (mul_le_mul_of_nonneg_right ha_abs (abs_nonneg _))
    _ = |ap - a| + |bp - b| := by ring

private lemma plugin_excess_error {a b w ap bp wp : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hbp : bp ∈ Icc (0 : ℝ) 1) :
    |(wp - ap * bp) - (w - a * b)| ≤
      |wp - w| + |ap - a| + |bp - b| := by
  calc
    |(wp - ap * bp) - (w - a * b)| =
        |(wp - w) - (ap * bp - a * b)| := by
      congr 1 <;> ring
    _ ≤ |wp - w| + |ap * bp - a * b| := abs_sub _ _
    _ ≤ |wp - w| + (|ap - a| + |bp - b|) :=
      add_le_add (le_refl _)
        (plugin_product_error (a := a) (b := b) (ap := ap) (bp := bp) ha hbp)
    _ = |wp - w| + |ap - a| + |bp - b| := by ring

private lemma altLaws_negative_excess {N d K : ℕ} {R p₀ Δ : ℝ}
    (hp : 0 < p₀) (hΔ : 0 < Δ) (t : Fin K → Fin 3 → Fin N)
    {μ : Measure (Config N d)} (hμ : μ ∈ altLaws R p₀ Δ t) :
    ∃ s, wedgeProb μ (t s 0) (t s 1) (t s 2) R R -
      pairProb μ (t s 0) (t s 1) R * pairProb μ (t s 1) (t s 2) R ≤
        -(Δ * p₀ ^ 2) := by
  rcases hμ with ⟨_, s, ha, hb, hcoop⟩
  have ha_pos : 0 < pairProb μ (t s 0) (t s 1) R :=
    lt_of_lt_of_le hp ha.1
  have hb_pos : 0 < pairProb μ (t s 1) (t s 2) R :=
    lt_of_lt_of_le hp hb.1
  change wedgeProb μ (t s 0) (t s 1) (t s 2) R R /
    (pairProb μ (t s 0) (t s 1) R * pairProb μ (t s 1) (t s 2) R) ≤
      1 - Δ at hcoop
  have hw := (div_le_iff₀ (mul_pos ha_pos hb_pos)).mp hcoop
  have hab :
      p₀ ^ 2 ≤ pairProb μ (t s 0) (t s 1) R *
        pairProb μ (t s 1) (t s 2) R := by
    calc
      p₀ ^ 2 = p₀ * p₀ := by ring
      _ ≤ pairProb μ (t s 0) (t s 1) R *
          pairProb μ (t s 1) (t s 2) R :=
        mul_le_mul ha.1 hb.1 hp.le ha_pos.le
  have hsep := mul_le_mul_of_nonneg_left hab hΔ.le
  refine ⟨s, ?_⟩
  nlinarith only [hw, hsep]

private lemma minimax_testable_mono {X : Type*} [MeasurableSpace X]
    {H₀ H₁ : Set (Measure X)} {γ γ' : ℝ} {M : ℕ}
    (h : Testable H₀ H₁ γ M) (hγ : γ ≤ γ') :
    Testable H₀ H₁ γ' M := by
  rcases h with ⟨φ, hmeas, hrange, herr⟩
  exact ⟨φ, hmeas, hrange, fun μ₀ h₀ μ₁ h₁ =>
    (herr μ₀ h₀ μ₁ h₁).trans hγ⟩

private def minimax_frequency {X : Type*} {M : ℕ}
    (S : Set X) (x : Fin M → X) : ℝ :=
  (∑ i : Fin M, S.indicator (fun _ : X => (1 : ℝ)) (x i)) / (M : ℝ)

private lemma minimax_frequency_measurable {X : Type*} [MeasurableSpace X]
    {M : ℕ} {S : Set X} (hS : MeasurableSet S) :
    Measurable (minimax_frequency (M := M) S) := by
  classical
  have hi : Measurable (S.indicator (fun _ : X => (1 : ℝ))) :=
    measurable_const.indicator hS
  unfold minimax_frequency
  fun_prop

private lemma minimax_frequency_range {X : Type*} {M : ℕ}
    (S : Set X) (x : Fin M → X) (hM : 0 < M) :
    minimax_frequency S x ∈ Icc (0 : ℝ) 1 := by
  classical
  have hterm (i : Fin M) :
      0 ≤ S.indicator (fun _ : X => (1 : ℝ)) (x i) ∧
        S.indicator (fun _ : X => (1 : ℝ)) (x i) ≤ 1 := by
    by_cases hi : x i ∈ S <;> simp [hi]
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hM
  unfold minimax_frequency
  constructor
  · exact div_nonneg
      (Finset.sum_nonneg fun i _ => (hterm i).1) hMreal.le
  · apply (div_le_one hMreal).mpr
    calc
      (∑ i : Fin M, S.indicator (fun _ : X => (1 : ℝ)) (x i)) ≤
          ∑ _i : Fin M, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => (hterm i).2
      _ = (M : ℝ) := by simp

/-- One-sided Hoeffding for independent evaluations of a centered function
whose values lie in an interval of length one. -/
private lemma minimax_bounded_sum_hoeffding {X : Type*} [MeasurableSpace X]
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

/-- The usual two-sided Hoeffding inequality for a single empirical event
frequency, obtained by applying the one-sided bound to both signs of its
centered indicator. -/
private lemma minimax_frequency_hoeffding {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Set X) (hS : MeasurableSet S) {M : ℕ} (hM : 0 < M)
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin M => μ).real
        {x | δ ≤ |minimax_frequency S x - μ.real S|} ≤
      2 * Real.exp (-2 * (M : ℝ) * δ ^ 2) := by
  classical
  let f : X → ℝ :=
    fun y => S.indicator (fun _ : X => (1 : ℝ)) y - μ.real S
  have hf : Measurable f :=
    (measurable_const.indicator hS).sub measurable_const
  have hbound (y : X) :
      f y ∈ Icc (-μ.real S) (-μ.real S + 1) := by
    dsimp only [f]
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      constructor <;> linarith
    · rw [Set.indicator_of_notMem hy]
      constructor <;> linarith
  have hi : Integrable (S.indicator (fun _ : X => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hS
  have hmean : (∫ y, f y ∂μ) = 0 := by
    dsimp only [f]
    rw [integral_sub hi (integrable_const _),
      integral_indicator_const 1 hS]
    simp [smul_eq_mul]
  have hneg_bound (y : X) :
      -f y ∈ Icc (μ.real S - 1) (μ.real S - 1 + 1) := by
    obtain ⟨hlo, hhi⟩ := hbound y
    constructor <;> linarith only [hlo, hhi]
  have hneg_mean : (∫ y, -f y ∂μ) = 0 := by
    rw [integral_neg, hmean, neg_zero]
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hM
  have hsum (x : Fin M → X) :
      (∑ i : Fin M, f (x i)) =
        (M : ℝ) * (minimax_frequency S x - μ.real S) := by
    dsimp only [f, minimax_frequency]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hMreal] <;> ring
  let U : Set (Fin M → X) :=
    {x | (M : ℝ) * δ ≤ ∑ i : Fin M, f (x i)}
  let L : Set (Fin M → X) :=
    {x | (M : ℝ) * δ ≤ ∑ i : Fin M, -f (x i)}
  have hu :
      (Measure.pi fun _ : Fin M => μ).real U ≤
        Real.exp (-2 * (M : ℝ) * δ ^ 2) :=
    minimax_bounded_sum_hoeffding μ f hf (-μ.real S)
      hbound hmean hM hδ
  have hl :
      (Measure.pi fun _ : Fin M => μ).real L ≤
        Real.exp (-2 * (M : ℝ) * δ ^ 2) :=
    minimax_bounded_sum_hoeffding μ (fun y => -f y) hf.neg
      (μ.real S - 1) hneg_bound hneg_mean hM hδ
  have hsub :
      {x : Fin M → X | δ ≤ |minimax_frequency S x - μ.real S|} ⊆
        U ∪ L := by
    intro x hx
    change δ ≤ |minimax_frequency S x - μ.real S| at hx
    change ((M : ℝ) * δ ≤ ∑ i : Fin M, f (x i)) ∨
      ((M : ℝ) * δ ≤ ∑ i : Fin M, -f (x i))
    by_cases hn : 0 ≤ minimax_frequency S x - μ.real S
    · rw [abs_of_nonneg hn] at hx
      left
      rw [hsum x]
      exact mul_le_mul_of_nonneg_left hx hMreal.le
    · rw [abs_of_neg (lt_of_not_ge hn)] at hx
      right
      rw [Finset.sum_neg_distrib, hsum x]
      calc
        (M : ℝ) * δ ≤
            (M : ℝ) * -(minimax_frequency S x - μ.real S) :=
          mul_le_mul_of_nonneg_left hx hMreal.le
        _ = -((M : ℝ) * (minimax_frequency S x - μ.real S)) := by ring
  calc
    (Measure.pi fun _ : Fin M => μ).real
        {x | δ ≤ |minimax_frequency S x - μ.real S|} ≤
        (Measure.pi fun _ : Fin M => μ).real (U ∪ L) :=
      measureReal_mono hsub
    _ ≤ (Measure.pi fun _ : Fin M => μ).real U +
        (Measure.pi fun _ : Fin M => μ).real L :=
      measureReal_union_le U L
    _ ≤ 2 * Real.exp (-2 * (M : ℝ) * δ ^ 2) := by
      linarith only [hu, hl]

/-- Threshold the empirical excess at `-ε / 2` and apply the two-sided
Hoeffding bound to the three frequencies per index. -/
private theorem testable_of_event_gap {X : Type*} [MeasurableSpace X]
    {K M : ℕ} (H₀ H₁ : Set (Measure X)) (A B : Fin K → Set X)
    (hA : ∀ s, MeasurableSet (A s)) (hB : ∀ s, MeasurableSet (B s))
    {ε : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (h₀ : ∀ μ ∈ H₀, IsProbabilityMeasure μ ∧
      ∀ s, μ.real (A s) * μ.real (B s) ≤ μ.real (A s ∩ B s))
    (h₁ : ∀ μ ∈ H₁, IsProbabilityMeasure μ ∧
      ∃ s, μ.real (A s ∩ B s) - μ.real (A s) * μ.real (B s) ≤ -ε) :
    Testable H₀ H₁
      (12 * (K : ℝ) * Real.exp (-((M : ℝ) * ε ^ 2 / 18))) M := by
  classical
  let D (x : Fin M → X) (s : Fin K) : ℝ :=
    minimax_frequency (A s ∩ B s) x -
      minimax_frequency (A s) x * minimax_frequency (B s) x
  have hD : ∀ s, Measurable (fun x => D x s) := by
    intro s
    dsimp only [D]
    exact (minimax_frequency_measurable ((hA s).inter (hB s))).sub
      ((minimax_frequency_measurable (hA s)).mul
        (minimax_frequency_measurable (hB s)))
  let reject : Set (Fin M → X) := ⋃ s, {x | D x s < -ε / 2}
  have hreject : MeasurableSet reject := by
    exact MeasurableSet.iUnion fun s =>
      measurableSet_lt (hD s) measurable_const
  let dev (μ : Measure X) (S : Set X) : Set (Fin M → X) :=
    {x | ε / 6 ≤ |minimax_frequency S x - μ.real S|}
  let bad (μ : Measure X) : Set (Fin M → X) :=
    ⋃ s : Fin K, (dev μ (A s) ∪ dev μ (B s)) ∪ dev μ (A s ∩ B s)
  let q : ℝ := Real.exp (-((M : ℝ) * ε ^ 2 / 18))
  have hbad :
      ∀ μ : Measure X, IsProbabilityMeasure μ →
        (Measure.pi fun _ : Fin M => μ).real (bad μ) ≤
          6 * (K : ℝ) * q := by
    intro μ hprob
    letI : IsProbabilityMeasure μ := hprob
    have hdev (S : Set X) (hS : MeasurableSet S) :
        (Measure.pi fun _ : Fin M => μ).real (dev μ S) ≤ 2 * q := by
      have ht := minimax_frequency_hoeffding μ S hS hM
        (δ := ε / 6) (by positivity)
      have hexp :
          -2 * (M : ℝ) * (ε / 6) ^ 2 =
            -((M : ℝ) * ε ^ 2 / 18) := by
        ring
      simpa only [dev, q, hexp] using ht
    calc
      (Measure.pi fun _ : Fin M => μ).real (bad μ) ≤
          ∑ s : Fin K, (Measure.pi fun _ : Fin M => μ).real
            ((dev μ (A s) ∪ dev μ (B s)) ∪ dev μ (A s ∩ B s)) :=
        measureReal_iUnion_fintype_le _
      _ ≤ ∑ _s : Fin K, 6 * q := by
        apply Finset.sum_le_sum
        intro s _
        have hu := measureReal_union_le
          (μ := Measure.pi fun _ : Fin M => μ)
          (dev μ (A s) ∪ dev μ (B s)) (dev μ (A s ∩ B s))
        have huv := measureReal_union_le
          (μ := Measure.pi fun _ : Fin M => μ)
          (dev μ (A s)) (dev μ (B s))
        have ha := hdev (A s) (hA s)
        have hb := hdev (B s) (hB s)
        have hw := hdev (A s ∩ B s) ((hA s).inter (hB s))
        linarith only [hu, huv, ha, hb, hw]
      _ = 6 * (K : ℝ) * q := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
  have hnotbad :
      ∀ (μ : Measure X) (x : Fin M → X), x ∉ bad μ → ∀ s,
        |minimax_frequency (A s) x - μ.real (A s)| < ε / 6 ∧
        |minimax_frequency (B s) x - μ.real (B s)| < ε / 6 ∧
        |minimax_frequency (A s ∩ B s) x - μ.real (A s ∩ B s)| < ε / 6 := by
    intro μ x hx s
    refine ⟨?_, ?_, ?_⟩
    · apply lt_of_not_ge
      intro hh
      apply hx
      exact Set.mem_iUnion.mpr ⟨s, Or.inl (Or.inl hh)⟩
    · apply lt_of_not_ge
      intro hh
      apply hx
      exact Set.mem_iUnion.mpr ⟨s, Or.inl (Or.inr hh)⟩
    · apply lt_of_not_ge
      intro hh
      apply hx
      exact Set.mem_iUnion.mpr ⟨s, Or.inr hh⟩
  have herror :
      ∀ μ : Measure X, IsProbabilityMeasure μ →
        ∀ x : Fin M → X, x ∉ bad μ → ∀ s,
          |D x s -
              (μ.real (A s ∩ B s) - μ.real (A s) * μ.real (B s))| <
            ε / 2 := by
    intro μ hprob x hx s
    letI : IsProbabilityMeasure μ := hprob
    have harange : μ.real (A s) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact ENNReal.toReal_nonneg
      · have hm : μ.real (A s) ≤ μ.real (univ : Set X) :=
          measureReal_mono (subset_univ _)
        simpa using hm
    have hbprange := minimax_frequency_range (B s) x hM
    have he := plugin_excess_error
      (a := μ.real (A s)) (b := μ.real (B s))
      (w := μ.real (A s ∩ B s))
      (ap := minimax_frequency (A s) x)
      (bp := minimax_frequency (B s) x)
      (wp := minimax_frequency (A s ∩ B s) x)
      harange hbprange
    rcases hnotbad μ x hx s with ⟨ha, hb, hw⟩
    exact lt_of_le_of_lt he (by linarith only [ha, hb, hw])
  have hrejection : ∀ μ ∈ H₀, reject ⊆ bad μ := by
    intro μ hμ x hx
    by_contra hxbad
    rcases h₀ μ hμ with ⟨hprob, hnull⟩
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
    have hs' : D x s < -ε / 2 := hs
    have hlo := (abs_lt.mp (herror μ hprob x hxbad s)).1
    have hn := hnull s
    linarith only [hs', hlo, hn]
  have hacceptance : ∀ μ ∈ H₁, rejectᶜ ⊆ bad μ := by
    intro μ hμ x hx
    by_contra hxbad
    rcases h₁ μ hμ with ⟨hprob, s, hsep⟩
    have hhi := (abs_lt.mp (herror μ hprob x hxbad s)).2
    have hnr : ¬ D x s < -ε / 2 := by
      intro hs
      exact hx (Set.mem_iUnion.mpr ⟨s, hs⟩)
    have hge := le_of_not_gt hnr
    linarith only [hhi, hsep, hge]
  refine ⟨reject.indicator (fun _ => (1 : ℝ)),
    measurable_const.indicator hreject, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ reject <;> simp [hx]
  · intro μ₀ hμ₀ μ₁ hμ₁
    letI : IsProbabilityMeasure μ₀ := (h₀ μ₀ hμ₀).1
    letI : IsProbabilityMeasure μ₁ := (h₁ μ₁ hμ₁).1
    have herr₀ :
        (Measure.pi fun _ : Fin M => μ₀).real reject ≤ 6 * (K : ℝ) * q :=
      (measureReal_mono (hrejection μ₀ hμ₀)).trans
        (hbad μ₀ (h₀ μ₀ hμ₀).1)
    have herr₁ :
        (Measure.pi fun _ : Fin M => μ₁).real rejectᶜ ≤ 6 * (K : ℝ) * q :=
      (measureReal_mono (hacceptance μ₁ hμ₁)).trans
        (hbad μ₁ (h₁ μ₁ hμ₁).1)
    have hcompl :
        (fun x : Fin M → X =>
          1 - reject.indicator (fun _ => (1 : ℝ)) x) =
          rejectᶜ.indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases hx : x ∈ reject <;> simp [hx]
    rw [hcompl, integral_indicator_const 1 hreject,
      integral_indicator_const 1 hreject.compl]
    simp only [smul_eq_mul, mul_one]
    change (Measure.pi fun _ : Fin M => μ₀).real reject +
        (Measure.pi fun _ : Fin M => μ₁).real rejectᶜ ≤
      12 * (K : ℝ) * q
    linarith only [herr₀, herr₁]

private theorem minimax_plugin_testable {N d K : ℕ} [NeZero N]
    {R p₀ Δ : ℝ} (hp : 0 < p₀) (hR : 0 < R) (hΔ : 0 < Δ)
    (t : Fin K → Fin 3 → Fin N) {M : ℕ} (hM : 0 < M) :
    Testable (nullLaws N d) (altLaws R p₀ Δ t)
      (12 * (K : ℝ) *
        Real.exp (-((M : ℝ) * Δ ^ 2 * p₀ ^ 4 / 18))) M := by
  have htest :
      Testable (nullLaws N d) (altLaws R p₀ Δ t)
        (12 * (K : ℝ) *
          Real.exp (-((M : ℝ) * (Δ * p₀ ^ 2) ^ 2 / 18))) M := by
    refine testable_of_event_gap _ _
      (fun s => ballEvent (d := d) (t s 0) (t s 1) R)
      (fun s => ballEvent (d := d) (t s 1) (t s 2) R)
      ?_ ?_ (mul_pos hΔ (sq_pos_of_pos hp)) hM ?_ ?_
    · intro s
      exact minimax_ball_measurable _ _ R
    · intro s
      exact minimax_ball_measurable _ _ R
    · intro μ hμ
      refine ⟨hμ.1, ?_⟩
      intro s
      exact nullLaws_excess hμ (t s 0) (t s 1) (t s 2) hR
    · intro μ hμ
      refine ⟨hμ.1, ?_⟩
      simpa only [pairProb, wedgeProb] using
        altLaws_negative_excess hp hΔ t hμ
  have hsq : (Δ * p₀ ^ 2) ^ 2 = Δ ^ 2 * p₀ ^ 4 := by ring
  simpa only [hsq, mul_assoc] using htest

/-- The upper bound: `C log(K+1) / Δ²` observations suffice, with `C` depending on `p₀`, `γ` only. -/
public theorem minimax_upper_proof {p₀ γ : ℝ} (hp : 0 < p₀) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N d : ℕ) [NeZero N] (K : ℕ), 1 ≤ K → ∀ (R : ℝ), 0 < R →
      ∀ (t : Fin K → Fin 3 → Fin N) (Δ : ℝ), 0 < Δ → Δ ≤ 1 → ∀ M : ℕ,
        C * Real.log (K + 1) / Δ ^ 2 ≤ M →
          Testable (nullLaws N d) (altLaws R p₀ Δ t) γ M := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let a : ℝ := 1 + |Real.log (γ / 12)| / Real.log 2
  have ha : 0 < a := by
    have hnonneg :
        0 ≤ |Real.log (γ / 12)| / Real.log (2 : ℝ) :=
      div_nonneg (abs_nonneg _) hlog2.le
    dsimp [a]
    linarith
  let C : ℝ := 18 * a / p₀ ^ 4
  have hp4 : 0 < p₀ ^ 4 := pow_pos hp 4
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos (mul_pos (by norm_num) ha) hp4
  refine ⟨C, hC, ?_⟩
  intro N d _ K hK R hR t Δ hΔ _ M hM
  have hKreal : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : 0 < (K : ℝ) + 1 := by linarith
  have hlogK : Real.log (2 : ℝ) ≤ Real.log ((K : ℝ) + 1) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlogKpos : 0 < Real.log ((K : ℝ) + 1) :=
    lt_of_lt_of_le hlog2 hlogK
  have hMpos : 0 < M := by
    have hMreal : 0 < (M : ℝ) :=
      lt_of_lt_of_le
        (div_pos (mul_pos hC hlogKpos) (sq_pos_of_pos hΔ)) hM
    exact_mod_cast hMreal
  have hbudget :
      C * Real.log ((K : ℝ) + 1) ≤ (M : ℝ) * Δ ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hΔ)).mp hM
  have hscaled :=
    mul_le_mul_of_nonneg_right hbudget
      (div_nonneg hp4.le (by norm_num : (0 : ℝ) ≤ 18))
  have hcancel :
      C * Real.log ((K : ℝ) + 1) * (p₀ ^ 4 / 18) =
        a * Real.log ((K : ℝ) + 1) := by
    dsimp [C]
    field_simp [ne_of_gt hp] <;> ring
  rw [hcancel] at hscaled
  have hratio :
      0 ≤ |Real.log (γ / 12)| / Real.log (2 : ℝ) :=
    div_nonneg (abs_nonneg _) hlog2.le
  have habs :
      |Real.log (γ / 12)| ≤
        (|Real.log (γ / 12)| / Real.log 2) *
          Real.log ((K : ℝ) + 1) := by
    have h := mul_le_mul_of_nonneg_left hlogK hratio
    have hcancelLog :
        (|Real.log (γ / 12)| / Real.log 2) * Real.log 2 =
          |Real.log (γ / 12)| :=
      div_mul_cancel₀ _ (ne_of_gt hlog2)
    rw [hcancelLog] at h
    exact h
  have hbase :
      Real.log ((K : ℝ) + 1) + |Real.log (γ / 12)| ≤
        a * Real.log ((K : ℝ) + 1) := by
    dsimp [a]
    nlinarith only [habs]
  have hexpArg :
      Real.log ((K : ℝ) + 1) - Real.log (γ / 12) ≤
        (M : ℝ) * Δ ^ 2 * p₀ ^ 4 / 18 := by
    have hneg : -Real.log (γ / 12) ≤ |Real.log (γ / 12)| :=
      neg_le_abs _
    calc
      Real.log ((K : ℝ) + 1) - Real.log (γ / 12) ≤
          Real.log ((K : ℝ) + 1) + |Real.log (γ / 12)| := by
        linarith only [hneg]
      _ ≤ a * Real.log ((K : ℝ) + 1) := hbase
      _ ≤ (M : ℝ) * Δ ^ 2 * p₀ ^ 4 / 18 := by
        nlinarith only [hscaled]
  have hexp :
      Real.exp (-((M : ℝ) * Δ ^ 2 * p₀ ^ 4 / 18)) ≤
        (γ / 12) / ((K : ℝ) + 1) := by
    calc
      Real.exp (-((M : ℝ) * Δ ^ 2 * p₀ ^ 4 / 18)) ≤
          Real.exp (-(Real.log ((K : ℝ) + 1) - Real.log (γ / 12))) :=
        Real.exp_le_exp.mpr (neg_le_neg hexpArg)
      _ = (γ / 12) / ((K : ℝ) + 1) := by
        rw [neg_sub, Real.exp_sub,
          Real.exp_log (div_pos hγ (by norm_num)), Real.exp_log hKpos]
  have htail :
      12 * (K : ℝ) *
        Real.exp (-((M : ℝ) * Δ ^ 2 * p₀ ^ 4 / 18)) ≤ γ := by
    calc
      12 * (K : ℝ) *
          Real.exp (-((M : ℝ) * Δ ^ 2 * p₀ ^ 4 / 18)) ≤
          12 * (K : ℝ) * ((γ / 12) / ((K : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = γ * (K : ℝ) / ((K : ℝ) + 1) := by ring
      _ ≤ γ := (div_le_iff₀ hKpos).mpr (by nlinarith only [le_of_lt hγ])
  exact minimax_testable_mono
    (minimax_plugin_testable (d := d) hp hR hΔ t hMpos) htail

end ChromatinGCI
