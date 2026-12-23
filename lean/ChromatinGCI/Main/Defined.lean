-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Main.SampleMean
public import ChromatinGCI.Main.ClipCount
public import ChromatinGCI.Main.Quantile
public import Mathlib.Probability.StrongLaw
public import Mathlib.Tactic

/-! # Theorem 6(1): the estimators are defined on large samples -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction

noncomputable section
namespace ChromatinGCI

variable {N d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]

private theorem estimates_count_real_eq_sum
    {Y : Type*} {M : ℕ} (z : Fin M → Y) (B : Set Y) :
    (count z B : ℝ) =
      ∑ m : Fin M, B.indicator (fun _ : Y => (1 : ℝ)) (z m) := by
  classical
  calc
    (count z B : ℝ) =
        ∑ m ∈ (Finset.univ.filter fun m : Fin M => z m ∈ B), (1 : ℝ) := by
      simp [count]
    _ = ∑ m : Fin M, B.indicator (fun _ : Y => (1 : ℝ)) (z m) := by
      rw [Finset.sum_filter]
      rfl

private theorem estimates_count_freq_tendsto
    {Y : Type*} [MeasurableSpace Y]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (Z : ℕ → Ω → Y)
    (hZm : ∀ m, Measurable (Z m)) (hind : iIndepFun Z Pr)
    (hlaw : ∀ m, Pr.map (Z m) = ρ) {B : Set Y} (hB : MeasurableSet B) :
    ∀ᵐ ω ∂Pr, Tendsto
      (fun M : ℕ => (count (fun m : Fin M => Z m ω) B : ℝ) / M)
      atTop (𝓝 (ρ.real B)) := by
  classical
  let g : Y → ℝ := B.indicator (fun _ : Y => (1 : ℝ))
  have hg : Measurable g := measurable_const.indicator hB
  have hint : Integrable (fun ω => g (Z 0 ω)) Pr := by
    refine Integrable.of_bound (hg.comp (hZm 0)).aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun ω => by
      by_cases h : Z 0 ω ∈ B <;> simp [g, h]
  have hid (m : ℕ) : IdentDistrib (Z m) (Z 0) Pr Pr :=
    ⟨(hZm m).aemeasurable, (hZm 0).aemeasurable,
      (hlaw m).trans (hlaw 0).symm⟩
  have hmean : (∫ ω, g (Z 0 ω) ∂Pr) = ρ.real B := by
    calc
      (∫ ω, g (Z 0 ω) ∂Pr) = ∫ y, g y ∂Pr.map (Z 0) :=
        (integral_map (hZm 0).aemeasurable hg.aestronglyMeasurable).symm
      _ = ∫ y, g y ∂ρ := by rw [hlaw 0]
      _ = ρ.real B := by
        change (∫ y, B.indicator (fun _ : Y => (1 : ℝ)) y ∂ρ) =
          (ρ B).toReal
        rw [integral_indicator hB]
        simp <;> rfl
  have hsl := strong_law_ae_real (fun m ω => g (Z m ω)) hint
    (fun i j hij => (hind.indepFun hij).comp hg hg)
    (fun m => (hid m).comp hg)
  rw [hmean] at hsl
  filter_upwards [hsl] with ω hω
  simpa only [estimates_count_real_eq_sum, ← Fin.sum_univ_eq_sum_range, g] using hω

private theorem estimates_detection_measurable (t : Fin 3 → Fin N) :
    MeasurableSet {o : Fin N → Bool | ∀ s : Fin 3, o (t s) = true} := by
  have hs (s : Fin 3) :
      MeasurableSet {o : Fin N → Bool | o (t s) = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply (t s))
  simpa only [setOf_forall] using MeasurableSet.iInter hs

private theorem estimates_detected_measurable (t : Fin 3 → Fin N) :
    MeasurableSet (detected (d := d) t) := by
  exact (estimates_detection_measurable t).preimage measurable_snd

private theorem estimates_detected_real_prod
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin N → Bool)) [IsProbabilityMeasure ν]
    (t : Fin 3 → Fin N) :
    (μ.prod ν).real (detected t) = ν.real {o | ∀ s, o (t s) = true} := by
  have hset :
      detected (d := d) t =
        (univ : Set (Config N d)) ×ˢ {o : Fin N → Bool | ∀ s, o (t s) = true} := by
    ext x
    simp [detected]
  rw [hset]
  change
    ((μ.prod ν)
      ((univ : Set (Config N d)) ×ˢ
        {o : Fin N → Bool | ∀ s, o (t s) = true})).toReal =
      (ν {o : Fin N → Bool | ∀ s, o (t s) = true}).toReal
  rw [Measure.prod_prod, measure_univ, one_mul]

private theorem estimates_detected_inter_fst_real_prod
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin N → Bool)) [IsProbabilityMeasure ν]
    (t : Fin 3 → Fin N) (A : Set (Config N d)) :
    (μ.prod ν).real (detected t ∩ Prod.fst ⁻¹' A) =
      μ.real A * ν.real {o | ∀ s, o (t s) = true} := by
  have hset :
      detected (d := d) t ∩ Prod.fst ⁻¹' A =
        A ×ˢ {o : Fin N → Bool | ∀ s, o (t s) = true} := by
    ext x
    simp [detected, and_comm]
  rw [hset]
  change
    ((μ.prod ν)
      (A ×ˢ {o : Fin N → Bool | ∀ s, o (t s) = true})).toReal =
      (μ A).toReal * (ν {o : Fin N → Bool | ∀ s, o (t s) = true}).toReal
  rw [Measure.prod_prod, ENNReal.toReal_mul]

private theorem estimates_normalized_ratio (a b n : ℝ) (hn : n ≠ 0) :
    (a / n) / (b / n) = a / b := by
  by_cases hb : b = 0
  · simp [hb]
  · field_simp [hn, hb] <;> ring

private theorem estimates_normalized_numerator_tendsto
    (a b : ℕ → ℝ) {p π : ℝ} (hπ : 0 < π)
    (hden : Tendsto (fun M : ℕ => b M / M) atTop (𝓝 π))
    (hratio : Tendsto (fun M : ℕ => a M / b M) atTop (𝓝 p)) :
    Tendsto (fun M : ℕ => a M / M) atTop (𝓝 (p * π)) := by
  have hpos : ∀ᶠ M : ℕ in atTop, 0 < b M / M :=
    hden.eventually (isOpen_Ioi.mem_nhds hπ)
  have heq :
      (fun M : ℕ => a M / M) =ᶠ[atTop]
        (fun M : ℕ => (a M / b M) * (b M / M)) := by
    filter_upwards [hpos] with M hM
    have hb : b M ≠ 0 := by
      intro hb
      simpa [hb] using hM
    rw [← mul_div_assoc, div_mul_cancel₀ _ hb]
  exact (tendsto_congr' heq).2 (hratio.mul hden)

/-- Complete-case frequencies converge almost surely. -/
public theorem caseFreq_tendsto (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin N → Bool)) [IsProbabilityMeasure ν] (X : ℕ → Ω → Trace N d)
    (hXm : ∀ m, Measurable (X m)) (hind : iIndepFun X Pr) (hlaw : ∀ m, Pr.map (X m) = μ.prod ν)
    (t : Fin 3 → Fin N) (hdet : 0 < ν.real {o | ∀ s, o (t s) = true}) {A : Set (Config N d)}
    (hA : MeasurableSet A) :
    ∀ᵐ ω ∂Pr, Tendsto (fun M : ℕ => caseFreq (fun m : Fin M => X m ω) t A) atTop
      (𝓝 (μ.real A)) := by
  have hnum := estimates_count_freq_tendsto (μ.prod ν) X hXm hind hlaw
    ((estimates_detected_measurable t).inter (hA.preimage measurable_fst))
  have hden := estimates_count_freq_tendsto (μ.prod ν) X hXm hind hlaw
    (estimates_detected_measurable (d := d) t)
  simp only [estimates_detected_inter_fst_real_prod] at hnum
  simp only [estimates_detected_real_prod] at hden
  filter_upwards [hnum, hden] with ω hnumω hdenω
  have hratio := hnumω.div hdenω (ne_of_gt hdet)
  rw [mul_div_cancel_right₀ _ (ne_of_gt hdet)] at hratio
  have heq :
      (fun M : ℕ => caseFreq (fun m : Fin M => X m ω) t A) =ᶠ[atTop]
        (fun M : ℕ =>
          ((count (fun m : Fin M => X m ω)
            (detected t ∩ Prod.fst ⁻¹' A) : ℝ) / M) /
          ((count (fun m : Fin M => X m ω) (detected t) : ℝ) / M)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
    exact (estimates_normalized_ratio
      (count (fun m : Fin M => X m ω) (detected t ∩ Prod.fst ⁻¹' A) : ℝ)
      (count (fun m : Fin M => X m ω) (detected t) : ℝ)
      (M : ℝ) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM))).symm
  exact (tendsto_congr' heq).2 hratio

private theorem estimates_ballEvent_measurable (i j : Fin N) (R : ℝ) :
    MeasurableSet (ballEvent (d := d) i j R) := by
  change MeasurableSet {r : Config N d | ‖r i - r j‖ ≤ R}
  exact (isClosed_le
    (((continuous_apply i).sub (continuous_apply j)).norm)
    continuous_const).measurableSet

private theorem estimates_tripletEvent_measurable
    (R : ℝ) (t : Fin 3 → Fin N) (l : Fin 3) :
    MeasurableSet (tripletEvent (d := d) R t l) := by
  fin_cases l
  · simpa [tripletEvent] using estimates_ballEvent_measurable (d := d) (t 0) (t 1) R
  · simpa [tripletEvent] using estimates_ballEvent_measurable (d := d) (t 1) (t 2) R
  · simpa [tripletEvent] using estimates_ballEvent_measurable (d := d) (t 0) (t 2) R

private theorem estimates_pairRho_continuousAt
    (hd : 1 ≤ d) {p : Fin 3 → ℝ} (hp : ∀ l, p l ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun q : Fin 3 → ℝ => pairRho d (q 0) (q 1) (q 2)) p := by
  have hq (l : Fin 3) : ContinuousAt (chiSqInv d) (p l) :=
    (chiSqInv_contDiffOn hd).continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds (hp l))
  have hr (l : Fin 3) :
      ContinuousAt (fun q : Fin 3 → ℝ => pairRadius d (q l)) p := by
    have hc : ContinuousAt (fun q : Fin 3 → ℝ => chiSqInv d (q l)) p :=
      (hq l).comp (f := fun q : Fin 3 → ℝ => q l)
        (continuous_apply l).continuousAt
    simpa only [pairRadius, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.comp
        (f := fun q : Fin 3 → ℝ => chiSqInv d (q l)) hc
  have hn (l : Fin 3) : pairRadius d (p l) ≠ 0 := by
    exact ne_of_gt (Real.sqrt_pos.2 (chiSq_quantile_spec hd (hp l)).1)
  have hi (l : Fin 3) :
      ContinuousAt (fun q : Fin 3 → ℝ => (pairRadius d (q l))⁻¹) p :=
    (hr l).inv₀ (hn l)
  unfold pairRho cosineRho
  exact ((((hi 0).pow 2).add ((hi 1).pow 2)).sub ((hi 2).pow 2)).div
    ((continuousAt_const.mul (hi 0)).mul (hi 1))
    (mul_ne_zero
      (mul_ne_zero (by norm_num) (inv_ne_zero (hn 0)))
      (inv_ne_zero (hn 1)))

private theorem estimates_eventually
    (hd : 1 ≤ d) (R : ℝ) (t : Fin 3 → Fin N)
    (p : Fin 3 → ℝ) (w : ℝ)
    (hP : ∀ l, p l ∈ Ioo (0 : ℝ) 1) (hw : 0 < w)
    (hρ : |pairRho d (p 0) (p 1) (p 2)| < 1)
    (x : (M : ℕ) → Fin M → Trace N d)
    (hpair : ∀ l, Tendsto
      (fun M : ℕ => caseFreq (x M) t (tripletEvent R t l))
      atTop (𝓝 (p l)))
    (hwedge : Tendsto
      (fun M : ℕ => caseFreq (x M) t (tripletEvent R t 0 ∩ tripletEvent R t 1))
      atTop (𝓝 w)) :
    ∀ᶠ M : ℕ in atTop, EstimatesDefined R t (x M) := by
  have hpairs : ∀ᶠ M : ℕ in atTop,
      ∀ l, caseFreq (x M) t (tripletEvent R t l) ∈ Ioo (0 : ℝ) 1 := by
    apply Filter.eventually_all.2
    intro l
    exact (hpair l).eventually (isOpen_Ioo.mem_nhds (hP l))
  have hwpos : ∀ᶠ M : ℕ in atTop,
      0 < caseFreq (x M) t (tripletEvent R t 0 ∩ tripletEvent R t 1) :=
    hwedge.eventually (isOpen_Ioi.mem_nhds hw)
  have hvec : Tendsto
      (fun M : ℕ => fun l : Fin 3 => caseFreq (x M) t (tripletEvent R t l))
      atTop (𝓝 p) :=
    tendsto_pi_nhds.2 hpair
  have hrholim : Tendsto
      (fun M : ℕ =>
        |pairRho d
          (caseFreq (x M) t (tripletEvent R t 0))
          (caseFreq (x M) t (tripletEvent R t 1))
          (caseFreq (x M) t (tripletEvent R t 2))|)
      atTop (𝓝 |pairRho d (p 0) (p 1) (p 2)|) :=
    ((estimates_pairRho_continuousAt hd hP).tendsto.comp hvec).abs
  have hrhobound := hrholim.eventually (isOpen_Iio.mem_nhds hρ)
  filter_upwards [hpairs, hwpos, hrhobound] with M h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

private theorem estimates_resampling_product (M : ℕ) :
    uniformOn (univ : Set (Fin M → Fin M)) =
      Measure.pi (fun _ : Fin M => uniformOn (univ : Set (Fin M))) := by
  simpa using
    (uniformOn_pi (Ω := Fin M) (ι := Fin M)
      (f := fun _ : Fin M => (univ : Set (Fin M))))

private theorem estimates_count_comp
    {Y : Type*} {M : ℕ} (x : Fin M → Y) (I : Fin M → Fin M) (B : Set Y) :
    count I (x ⁻¹' B) = count (x ∘ I) B := by
  rfl

private theorem estimates_uniform_real_preimage
    {Y : Type*} {M : ℕ} (x : Fin M → Y) (B : Set Y) :
    (uniformOn (univ : Set (Fin M))).real (x ⁻¹' B) =
      (count x B : ℝ) / M := by
  classical
  have hset :
      x ⁻¹' B =
        ((Finset.univ.filter fun m : Fin M => x m ∈ B) : Set (Fin M)) := by
    ext m
    simp
  change ((uniformOn (univ : Set (Fin M))) (x ⁻¹' B)).toReal = _
  rw [hset, ← Finset.coe_univ, uniformOn_apply_finset]
  simp [count, ENNReal.toReal_div]

private theorem estimates_resampling_hoeffding
    {Y : Type*} {M : ℕ} (x : Fin M → Y) (B : Set Y)
    (hM : 1 ≤ M) {γ : ℝ} (hγ : 0 < γ) :
    (uniformOn (univ : Set (Fin M → Fin M))).real
        {I | γ ≤ |(count (x ∘ I) B : ℝ) / M - (count x B : ℝ) / M|} ≤
      2 * Real.exp (-2 * M * γ ^ 2) := by
  classical
  letI : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have hmean := estimates_uniform_real_preimage x B
  have hH := count_hoeffding
    (uniformOn (univ : Set (Fin M)))
    ((Set.toFinite (x ⁻¹' B)).measurableSet) hM hγ
  rw [← estimates_resampling_product M, hmean] at hH
  simpa only [estimates_count_comp] using hH

/-- Resampling finitely many event frequencies preserves every neighbourhood of their limit. -/
private theorem estimates_resampling_neighborhood
    {Y κ : Type*} [Fintype κ]
    (B : κ → Set Y) (x : (M : ℕ) → Fin M → Y) (a : κ → ℝ)
    (ha : ∀ k, Tendsto
      (fun M : ℕ => (count (x M) (B k) : ℝ) / M)
      atTop (𝓝 (a k)))
    {U : Set (κ → ℝ)} (hU : U ∈ 𝓝 a) :
    Tendsto
      (fun M : ℕ =>
        (uniformOn (univ : Set (Fin M → Fin M))).real
          {I | (fun k => (count (x M ∘ I) (B k) : ℝ) / M) ∉ U})
      atTop (𝓝 0) := by
  classical
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  let γ : ℝ := ε / 2
  have hγ : 0 < γ := by
    dsimp [γ]
    positivity
  have hclose : ∀ᶠ M : ℕ in atTop,
      ∀ k, |(count (x M) (B k) : ℝ) / M - a k| < γ := by
    apply Filter.eventually_all.2
    intro k
    have hk := (ha k).eventually (Metric.ball_mem_nhds (a k) hγ)
    simpa only [Metric.mem_ball, Real.dist_eq] using hk
  let D : (M : ℕ) → κ → Set (Fin M → Fin M) :=
    fun M k =>
      {I | γ ≤
        |(count (x M ∘ I) (B k) : ℝ) / M -
          (count (x M) (B k) : ℝ) / M|}
  have hbound : ∀ᶠ M : ℕ in atTop,
      (uniformOn (univ : Set (Fin M → Fin M))).real
          {I | (fun k => (count (x M ∘ I) (B k) : ℝ) / M) ∉ U} ≤
        (Fintype.card κ : ℝ) * (2 * Real.exp (-2 * M * γ ^ 2)) := by
    filter_upwards [hclose, eventually_ge_atTop (1 : ℕ)] with M hcloseM hM
    have hsubset :
        {I : Fin M → Fin M |
          (fun k => (count (x M ∘ I) (B k) : ℝ) / M) ∉ U} ⊆
            ⋃ k, D M k := by
      intro I hI
      by_contra hnot
      have hsmall (k : κ) :
          |(count (x M ∘ I) (B k) : ℝ) / M -
            (count (x M) (B k) : ℝ) / M| < γ := by
        apply lt_of_not_ge
        intro hk
        exact hnot (Set.mem_iUnion.2 ⟨k, hk⟩)
      apply hI
      apply hεU
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro k
      rw [Real.dist_eq]
      calc
        |(count (x M ∘ I) (B k) : ℝ) / M - a k| ≤
            |(count (x M ∘ I) (B k) : ℝ) / M -
              (count (x M) (B k) : ℝ) / M| +
            |(count (x M) (B k) : ℝ) / M - a k| :=
          abs_sub_le _ _ _
        _ < γ + γ := add_lt_add (hsmall k) (hcloseM k)
        _ = ε := by
          dsimp [γ]
          ring
    calc
      (uniformOn (univ : Set (Fin M → Fin M))).real
          {I | (fun k => (count (x M ∘ I) (B k) : ℝ) / M) ∉ U} ≤
          (uniformOn (univ : Set (Fin M → Fin M))).real (⋃ k, D M k) :=
        measureReal_mono hsubset
      _ ≤ ∑ k, (uniformOn (univ : Set (Fin M → Fin M))).real (D M k) :=
        measureReal_iUnion_fintype_le (D M)
      _ ≤ ∑ _k : κ, 2 * Real.exp (-2 * M * γ ^ 2) := by
        apply Finset.sum_le_sum
        intro k hk
        exact estimates_resampling_hoeffding (x M) (B k) hM hγ
      _ = (Fintype.card κ : ℝ) * (2 * Real.exp (-2 * M * γ ^ 2)) := by
        simp
  have hnat : Tendsto (fun M : ℕ => (M : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hexponent :
      Tendsto (fun M : ℕ => -2 * (M : ℝ) * γ ^ 2) atTop atBot := by
    refine tendsto_atBot.2 ?_
    intro b
    have hlarge : ∀ᶠ M : ℕ in atTop, -b / (2 * γ ^ 2) ≤ (M : ℝ) :=
      hnat.eventually (eventually_ge_atTop _)
    filter_upwards [hlarge] with M hM
    have hpos : 0 < 2 * γ ^ 2 := by positivity
    have hmul := (div_le_iff₀ hpos).1 hM
    nlinarith
  have hexp :
      Tendsto (fun M : ℕ => Real.exp (-2 * (M : ℝ) * γ ^ 2))
        atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hexponent
  have hlim :
      Tendsto
        (fun M : ℕ => (Fintype.card κ : ℝ) *
          (2 * Real.exp (-2 * M * γ ^ 2)))
        atTop (𝓝 0) := by
    have h :=
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (Fintype.card κ : ℝ))
          atTop (𝓝 (Fintype.card κ : ℝ))).mul
        ((tendsto_const_nhds :
          Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).mul hexp)
    simpa only [mul_zero] using h
  refine squeeze_zero' ?_ hbound hlim
  exact Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg

private theorem estimates_resampling
    {ι : Type*} [Fintype ι] (hd : 1 ≤ d)
    (R : ℝ) (t : ι → Fin 3 → Fin N)
    (x : (M : ℕ) → Fin M → Trace N d)
    (π : ι → ℝ) (p : ι → Fin 3 → ℝ) (w : ι → ℝ)
    (hπ : ∀ s, 0 < π s)
    (hP : ∀ s l, p s l ∈ Ioo (0 : ℝ) 1)
    (hw : ∀ s, 0 < w s)
    (hρ : ∀ s, |pairRho d (p s 0) (p s 1) (p s 2)| < 1)
    (hden : ∀ s, Tendsto
      (fun M : ℕ => (count (x M) (detected (t s)) : ℝ) / M)
      atTop (𝓝 (π s)))
    (hpair : ∀ s l, Tendsto
      (fun M : ℕ => caseFreq (x M) (t s) (tripletEvent R (t s) l))
      atTop (𝓝 (p s l)))
    (hwedge : ∀ s, Tendsto
      (fun M : ℕ =>
        caseFreq (x M) (t s) (tripletEvent R (t s) 0 ∩ tripletEvent R (t s) 1))
      atTop (𝓝 (w s))) :
    Tendsto (fun M : ℕ =>
      (uniformOn (univ : Set (Fin M → Fin M))).real
        {I | ∃ s, ¬ EstimatesDefined R (t s) (x M ∘ I)})
      atTop (𝓝 0) := by
  classical
  let B : ι × Fin 5 → Set (Trace N d) := fun k =>
    ![detected (t k.1),
      detected (t k.1) ∩ Prod.fst ⁻¹' (tripletEvent R (t k.1) 0),
      detected (t k.1) ∩ Prod.fst ⁻¹' (tripletEvent R (t k.1) 1),
      detected (t k.1) ∩ Prod.fst ⁻¹' (tripletEvent R (t k.1) 2),
      detected (t k.1) ∩
        Prod.fst ⁻¹' (tripletEvent R (t k.1) 0 ∩ tripletEvent R (t k.1) 1)] k.2
  let a : ι × Fin 5 → ℝ := fun k =>
    ![π k.1, p k.1 0 * π k.1, p k.1 1 * π k.1,
      p k.1 2 * π k.1, w k.1 * π k.1] k.2
  let j : Fin 3 → Fin 5 := ![1, 2, 3]
  let q : (ι × Fin 5 → ℝ) → ι → Fin 3 → ℝ :=
    fun y s l => y (s, j l) / y (s, 0)
  let v : (M : ℕ) → (Fin M → Trace N d) → (ι × Fin 5 → ℝ) :=
    fun M z k => (count z (B k) : ℝ) / M
  let U : Set (ι × Fin 5 → ℝ) :=
    {y | ∀ s,
      (∀ l, q y s l ∈ Ioo (0 : ℝ) 1) ∧
        0 < y (s, 4) / y (s, 0) ∧
        |pairRho d (q y s 0) (q y s 1) (q y s 2)| < 1}

  have ha0 (s : ι) : a (s, 0) = π s := by
    simp [a]
  have haq (s : ι) (l : Fin 3) : q a s l = p s l := by
    fin_cases l <;> simp [q, a, j, ne_of_gt (hπ s)]
  have haw (s : ι) : a (s, 4) / a (s, 0) = w s := by
    simp [a, ne_of_gt (hπ s)]

  have hq (s : ι) (l : Fin 3) :
      Tendsto (fun y : ι × Fin 5 → ℝ => q y s l)
        (𝓝 a) (𝓝 (p s l)) := by
    have hc : ContinuousAt (fun y : ι × Fin 5 → ℝ => q y s l) a := by
      dsimp only [q]
      exact (continuous_apply (s, j l)).continuousAt.div
        (continuous_apply (s, 0)).continuousAt
        (by simpa only [ha0 s] using ne_of_gt (hπ s))
    simpa only [haq s l] using hc.tendsto
  have hwt (s : ι) :
      Tendsto (fun y : ι × Fin 5 → ℝ => y (s, 4) / y (s, 0))
        (𝓝 a) (𝓝 (w s)) := by
    have hc :
        ContinuousAt (fun y : ι × Fin 5 → ℝ => y (s, 4) / y (s, 0)) a :=
      (continuous_apply (s, 4)).continuousAt.div
        (continuous_apply (s, 0)).continuousAt
        (by simpa only [ha0 s] using ne_of_gt (hπ s))
    simpa only [haw s] using hc.tendsto

  have hgood_pair : ∀ᶠ y in 𝓝 a,
      ∀ (s : ι) (l : Fin 3), q y s l ∈ Ioo (0 : ℝ) 1 := by
    apply Filter.eventually_all.2
    intro s
    apply Filter.eventually_all.2
    intro l
    exact (hq s l).eventually (isOpen_Ioo.mem_nhds (hP s l))
  have hgood_wedge : ∀ᶠ y in 𝓝 a,
      ∀ s : ι, 0 < y (s, 4) / y (s, 0) := by
    apply Filter.eventually_all.2
    intro s
    exact (hwt s).eventually (isOpen_Ioi.mem_nhds (hw s))
  have hgood_rho : ∀ᶠ y in 𝓝 a,
      ∀ s : ι, |pairRho d (q y s 0) (q y s 1) (q y s 2)| < 1 := by
    apply Filter.eventually_all.2
    intro s
    have hvec :
        Tendsto (fun y : ι × Fin 5 → ℝ => q y s)
          (𝓝 a) (𝓝 (p s)) :=
      tendsto_pi_nhds.2 (hq s)
    have hrholim :=
      ((estimates_pairRho_continuousAt hd (hP s)).tendsto.comp hvec).abs
    exact hrholim.eventually (isOpen_Iio.mem_nhds (hρ s))
  have hU : U ∈ 𝓝 a := by
    filter_upwards [hgood_pair, hgood_wedge, hgood_rho] with y hyP hyw hyρ
    exact fun s => ⟨hyP s, hyw s, hyρ s⟩

  have hrawpair (s : ι) (l : Fin 3) :
      Tendsto
        (fun M : ℕ =>
          (count (x M)
            (detected (t s) ∩ Prod.fst ⁻¹' (tripletEvent R (t s) l)) : ℝ) / M)
        atTop (𝓝 (p s l * π s)) := by
    exact estimates_normalized_numerator_tendsto
      (fun M =>
        (count (x M)
          (detected (t s) ∩ Prod.fst ⁻¹' (tripletEvent R (t s) l)) : ℝ))
      (fun M => (count (x M) (detected (t s)) : ℝ))
      (hπ s) (hden s) (hpair s l)
  have hrawwedge (s : ι) :
      Tendsto
        (fun M : ℕ =>
          (count (x M)
            (detected (t s) ∩
              Prod.fst ⁻¹' (tripletEvent R (t s) 0 ∩ tripletEvent R (t s) 1)) : ℝ) / M)
        atTop (𝓝 (w s * π s)) := by
    exact estimates_normalized_numerator_tendsto
      (fun M =>
        (count (x M)
          (detected (t s) ∩
            Prod.fst ⁻¹' (tripletEvent R (t s) 0 ∩ tripletEvent R (t s) 1)) : ℝ))
      (fun M => (count (x M) (detected (t s)) : ℝ))
      (hπ s) (hden s) (hwedge s)
  have hraw (k : ι × Fin 5) :
      Tendsto (fun M : ℕ => (count (x M) (B k) : ℝ) / M)
        atTop (𝓝 (a k)) := by
    rcases k with ⟨s, l⟩
    fin_cases l
    · simpa [B, a] using hden s
    · simpa [B, a] using hrawpair s 0
    · simpa [B, a] using hrawpair s 1
    · simpa [B, a] using hrawpair s 2
    · simpa [B, a] using hrawwedge s

  have hB0 (s : ι) : B (s, 0) = detected (t s) := by
    simp [B]
  have hBj (s : ι) (l : Fin 3) :
      B (s, j l) =
        detected (t s) ∩ Prod.fst ⁻¹' (tripletEvent R (t s) l) := by
    fin_cases l <;> simp [B, j]
  have hB4 (s : ι) :
      B (s, 4) =
        detected (t s) ∩
          Prod.fst ⁻¹' (tripletEvent R (t s) 0 ∩ tripletEvent R (t s) 1) := by
    simp [B]
  have hfreq (M : ℕ) (hM : 0 < M) (z : Fin M → Trace N d)
      (s : ι) (l : Fin 3) :
      q (v M z) s l = caseFreq z (t s) (tripletEvent R (t s) l) := by
    change
      (((count z (B (s, j l)) : ℝ) / M) /
        ((count z (B (s, 0)) : ℝ) / M)) =
        caseFreq z (t s) (tripletEvent R (t s) l)
    rw [hBj s l, hB0 s]
    exact estimates_normalized_ratio _ _ _
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM))
  have hwfreq (M : ℕ) (hM : 0 < M) (z : Fin M → Trace N d) (s : ι) :
      v M z (s, 4) / v M z (s, 0) =
        caseFreq z (t s) (tripletEvent R (t s) 0 ∩ tripletEvent R (t s) 1) := by
    change
      (((count z (B (s, 4)) : ℝ) / M) /
        ((count z (B (s, 0)) : ℝ) / M)) =
        caseFreq z (t s) (tripletEvent R (t s) 0 ∩ tripletEvent R (t s) 1)
    rw [hB4 s, hB0 s]
    exact estimates_normalized_ratio _ _ _
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM))
  have hmem (M : ℕ) (hM : 0 < M) (z : Fin M → Trace N d) :
      v M z ∈ U ↔ ∀ s, EstimatesDefined R (t s) z := by
    change
      (∀ s,
        (∀ l, q (v M z) s l ∈ Ioo (0 : ℝ) 1) ∧
          0 < v M z (s, 4) / v M z (s, 0) ∧
          |pairRho d (q (v M z) s 0) (q (v M z) s 1) (q (v M z) s 2)| < 1) ↔
        (∀ s, EstimatesDefined R (t s) z)
    simp only [hfreq M hM z, hwfreq M hM z, EstimatesDefined]

  have hboot := estimates_resampling_neighborhood B x a hraw hU
  refine (tendsto_congr' ?_).2 hboot
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
  apply congrArg (fun E : Set (Fin M → Fin M) =>
    (uniformOn (univ : Set (Fin M → Fin M))).real E)
  ext I
  change
    (∃ s, ¬ EstimatesDefined R (t s) (x M ∘ I)) ↔
      v M (x M ∘ I) ∉ U
  simp only [hmem M hM (x M ∘ I), not_forall]

/-- For almost every sequence of traces the estimators of all triplets of the family are defined
from some `M` on, and the bootstrap probability that a resample leaves this range tends to `0`. -/
public theorem estimates_defined_proof {ι : Type*} [Fintype ι] (hd : 1 ≤ d)
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ] (ν : Measure (Fin N → Bool))
    [IsProbabilityMeasure ν] (X : ℕ → Ω → Trace N d) (hXm : ∀ m, Measurable (X m))
    (hind : iIndepFun X Pr) (hlaw : ∀ m, Pr.map (X m) = μ.prod ν) (R : ℝ)
    (t : ι → Fin 3 → Fin N) (hdet : ∀ s, 0 < ν.real {o | ∀ l, o (t s l) = true})
    (hP : ∀ s, pairProb μ (t s 0) (t s 1) R ∈ Ioo (0 : ℝ) 1 ∧
      pairProb μ (t s 1) (t s 2) R ∈ Ioo (0 : ℝ) 1 ∧ pairProb μ (t s 0) (t s 2) R ∈ Ioo (0 : ℝ) 1)
    (hPw : ∀ s, 0 < wedgeProb μ (t s 0) (t s 1) (t s 2) R R)
    (hρ : ∀ s, |pairRho d (pairProb μ (t s 0) (t s 1) R) (pairProb μ (t s 1) (t s 2) R)
      (pairProb μ (t s 0) (t s 2) R)| < 1) :
    ∀ᵐ ω ∂Pr, (∀ᶠ M : ℕ in atTop, ∀ s, EstimatesDefined R (t s) fun m : Fin M => X m ω) ∧
      Tendsto (fun M : ℕ => (uniformOn (univ : Set (Fin M → Fin M))).real
        {I | ∃ s, ¬ EstimatesDefined R (t s) fun l => X (I l) ω}) atTop (𝓝 0) := by
  classical
  have hP' (s : ι) (l : Fin 3) :
      μ.real (tripletEvent R (t s) l) ∈ Ioo (0 : ℝ) 1 := by
    fin_cases l
    · simpa [tripletEvent, pairProb] using (hP s).1
    · simpa [tripletEvent, pairProb] using (hP s).2.1
    · simpa [tripletEvent, pairProb] using (hP s).2.2
  have hPw' (s : ι) :
      0 < μ.real (tripletEvent R (t s) 0 ∩ tripletEvent R (t s) 1) := by
    simpa [tripletEvent, wedgeProb] using hPw s
  have hρ' (s : ι) :
      |pairRho d
        (μ.real (tripletEvent R (t s) 0))
        (μ.real (tripletEvent R (t s) 1))
        (μ.real (tripletEvent R (t s) 2))| < 1 := by
    simpa [tripletEvent, pairProb] using hρ s
  have hpairs : ∀ᵐ ω ∂Pr, ∀ (s : ι) (l : Fin 3),
      Tendsto
        (fun M : ℕ => caseFreq (fun m : Fin M => X m ω) (t s) (tripletEvent R (t s) l))
        atTop (𝓝 (μ.real (tripletEvent R (t s) l))) := by
    apply ae_all_iff.2
    intro s
    apply ae_all_iff.2
    intro l
    exact caseFreq_tendsto μ ν X hXm hind hlaw (t s) (hdet s)
      (estimates_tripletEvent_measurable R (t s) l)
  have hwedges : ∀ᵐ ω ∂Pr, ∀ s : ι,
      Tendsto
        (fun M : ℕ => caseFreq (fun m : Fin M => X m ω) (t s)
          (tripletEvent R (t s) 0 ∩ tripletEvent R (t s) 1))
        atTop (𝓝 (μ.real (tripletEvent R (t s) 0 ∩ tripletEvent R (t s) 1))) := by
    apply ae_all_iff.2
    intro s
    exact caseFreq_tendsto μ ν X hXm hind hlaw (t s) (hdet s)
      ((estimates_tripletEvent_measurable R (t s) 0).inter
        (estimates_tripletEvent_measurable R (t s) 1))
  have hdens : ∀ᵐ ω ∂Pr, ∀ s : ι,
      Tendsto
        (fun M : ℕ => (count (fun m : Fin M => X m ω) (detected (t s)) : ℝ) / M)
        atTop (𝓝 (ν.real {o | ∀ l, o (t s l) = true})) := by
    apply ae_all_iff.2
    intro s
    simpa only [estimates_detected_real_prod] using
      (estimates_count_freq_tendsto (μ.prod ν) X hXm hind hlaw
        (estimates_detected_measurable (d := d) (t s)))
  filter_upwards [hpairs, hwedges, hdens] with ω hpω hwω hdω
  constructor
  · apply Filter.eventually_all.2
    intro s
    exact estimates_eventually hd R (t s)
      (fun l => μ.real (tripletEvent R (t s) l))
      (μ.real (tripletEvent R (t s) 0 ∩ tripletEvent R (t s) 1))
      (hP' s) (hPw' s) (hρ' s)
      (fun M m => X m ω) (hpω s) (hwω s)
  · exact estimates_resampling hd R t
      (fun M m => X m ω)
      (fun s => ν.real {o | ∀ l, o (t s l) = true})
      (fun s l => μ.real (tripletEvent R (t s) l))
      (fun s => μ.real (tripletEvent R (t s) 0 ∩ tripletEvent R (t s) 1))
      hdet hP' hPw' hρ' hdω hpω hwω

end ChromatinGCI
