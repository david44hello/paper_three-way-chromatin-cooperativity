-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License of version 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! # The delta method on varying probability spaces -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction ENNReal NNReal

noncomputable section
namespace ChromatinGCI

variable {κ κ' : Type*} [Fintype κ] [Fintype κ']

private lemma delta_scaled_remainder_eq
    (g : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ')
    (L : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ')
    (r : ℝ) (y z : EuclideanSpace ℝ κ) :
    r • (g y - g z) - L (r • (y - z)) =
      r • (g y - g z - L (y - z)) := by
  simp only [map_smul]
  simp only [smul_sub]

private lemma delta_scaled_remainder_bound
    (g : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ')
    (L : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ')
    {y z : EuclideanSpace ℝ κ} {δ : ℝ}
    (hδ : ‖g y - g z - L (y - z)‖ ≤ δ * ‖y - z‖)
    (r : ℝ) :
    ‖r • (g y - g z) - L (r • (y - z))‖ ≤
      δ * ‖r • (y - z)‖ := by
  rw [delta_scaled_remainder_eq, norm_smul, norm_smul]
  calc
    ‖r‖ * ‖g y - g z - L (y - z)‖ ≤
        ‖r‖ * (δ * ‖y - z‖) :=
      mul_le_mul_of_nonneg_left hδ (norm_nonneg r)
    _ = δ * (‖r‖ * ‖y - z‖) := by ring

/-- Strict differentiability controls the scaled remainder uniformly in the scalar. -/
private lemma delta_eventually_scaled_remainder_bound
    (g : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ')
    (L : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ')
    {a₀ : EuclideanSpace ℝ κ} (hg : HasStrictFDerivAt g L a₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ in 𝓝 (a₀, a₀),
      ∀ r : ℝ,
        ‖r • (g p.1 - g p.2) - L (r • (p.1 - p.2))‖ ≤
          δ * ‖r • (p.1 - p.2)‖ := by
  filter_upwards [hg.isLittleO.bound hδ] with p hp
  intro r
  exact delta_scaled_remainder_bound g L hp r

private lemma delta_scaled_difference_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → EuclideanSpace ℝ κ'}
    (hf : AEMeasurable f μ) (b : EuclideanSpace ℝ κ') (r : ℝ) :
    AEMeasurable (fun ω => r • (f ω - b)) μ := by
  have hc : Continuous (fun y : EuclideanSpace ℝ κ' => r • (y - b)) := by
    fun_prop
  exact hc.measurable.comp_aemeasurable hf

private lemma delta_eventually_sqrt_gt (c : ℝ) :
    ∀ᶠ M : ℕ in atTop, c < √(M : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (c ^ 2)
  filter_upwards [eventually_ge_atTop N] with M hM
  have hNM : (N : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hM
  have hs : (√(M : ℝ)) ^ 2 = (M : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg M)
  have hsn : 0 ≤ √(M : ℝ) := Real.sqrt_nonneg _
  by_contra hc
  have hsc : √(M : ℝ) ≤ c := le_of_not_gt hc
  have hprod : 0 ≤ (c - √(M : ℝ)) * (c + √(M : ℝ)) :=
    mul_nonneg (sub_nonneg.mpr hsc) (add_nonneg (hsn.trans hsc) hsn)
  nlinarith

/-- A local relative-error estimate becomes a uniform absolute-error estimate on each
bounded set of scaled increments. This step is entirely deterministic. -/
private lemma delta_local_linearization_uniform_on_bounded
    (a : ℕ → EuclideanSpace ℝ κ) {a₀ : EuclideanSpace ℝ κ}
    (ha : Tendsto a atTop (𝓝 a₀))
    (L : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ')
    (B : ℕ → (EuclideanSpace ℝ κ × EuclideanSpace ℝ κ) → EuclideanSpace ℝ κ')
    (hlocal : ∀ δ : ℝ, 0 < δ →
      ∀ᶠ p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ in 𝓝 (a₀, a₀),
        ∀ M : ℕ,
          ‖B M p - L (√(M : ℝ) • (p.1 - p.2))‖ ≤
            δ * ‖√(M : ℝ) • (p.1 - p.2)‖)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ y : EuclideanSpace ℝ κ,
      ‖√(M : ℝ) • (y - a M)‖ ≤ R →
        ‖B M (y, a M) - L (√(M : ℝ) • (y - a M))‖ ≤ ε := by
  let K : ℝ := max R 1
  have hK : 0 < K :=
    lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hδ : 0 < ε / K := div_pos hε hK
  obtain ⟨ρ, hρ, hρbound⟩ :=
    Metric.mem_nhds_iff.mp (hlocal (ε / K) hδ)
  have haρ : ∀ᶠ M : ℕ in atTop, dist (a M) a₀ < ρ / 2 :=
    ha.eventually (Metric.ball_mem_nhds _ (half_pos hρ))
  filter_upwards [haρ, delta_eventually_sqrt_gt (max 1 (2 * K / ρ))]
    with M haM hsM
  intro y hy
  have hspos : 0 < √(M : ℝ) :=
    lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hsM)
  have hratio : 2 * K / ρ < √(M : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hsM
  have hKlt : K < √(M : ℝ) * (ρ / 2) := by
    have hmul : 2 * K < √(M : ℝ) * ρ :=
      (div_lt_iff₀ hρ).mp hratio
    nlinarith
  have hscaled : √(M : ℝ) * ‖y - a M‖ ≤ K := by
    calc
      √(M : ℝ) * ‖y - a M‖ = ‖√(M : ℝ) • (y - a M)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ R := hy
      _ ≤ K := le_max_left R 1
  have hdiff : ‖y - a M‖ < ρ / 2 := by
    by_contra hnot
    have hmul : √(M : ℝ) * (ρ / 2) ≤ √(M : ℝ) * ‖y - a M‖ :=
      mul_le_mul_of_nonneg_left (le_of_not_gt hnot) hspos.le
    exact (not_lt_of_ge hmul) (hscaled.trans_lt hKlt)
  have hdist : dist y (a M) < ρ / 2 := by
    simpa only [dist_eq_norm] using hdiff
  have hydist : dist y a₀ < ρ := by
    calc
      dist y a₀ ≤ dist y (a M) + dist (a M) a₀ :=
        dist_triangle y (a M) a₀
      _ < ρ / 2 + ρ / 2 := add_lt_add hdist haM
      _ = ρ := by ring
  have hpair : (y, a M) ∈ Metric.ball (a₀, a₀) ρ := by
    change max (dist y a₀) (dist (a M) a₀) < ρ
    exact max_lt hydist (by linarith)
  calc
    ‖B M (y, a M) - L (√(M : ℝ) • (y - a M))‖ ≤
        ε / K * ‖√(M : ℝ) • (y - a M)‖ :=
      hρbound hpair M
    _ ≤ ε / K * K :=
      mul_le_mul_of_nonneg_left (hy.trans (le_max_left R 1)) hδ.le
    _ = ε := div_mul_cancel₀ ε (ne_of_gt hK)

/-- Bounded continuous test functions are integrable after composition with an
a.e.-measurable random vector on a finite measure space. The bound is expressed as a
diameter bound, matching the bounded Lipschitz criterion for weak convergence. -/
private lemma delta_bounded_test_integrable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → EuclideanSpace ℝ κ'}
    (hX : AEMeasurable X μ)
    (F : EuclideanSpace ℝ κ' → ℝ)
    (hF_cont : Continuous F)
    {C : ℝ} (hF_bounded : ∀ x y, dist (F x) (F y) ≤ C) :
    Integrable (fun ω => F (X ω)) μ := by
  refine Integrable.of_bound
    (hF_cont.measurable.comp_aemeasurable hX).aestronglyMeasurable
    (‖F 0‖ + C) (ae_of_all _ fun ω => ?_)
  rw [← sub_le_iff_le_add']
  exact (abs_sub_abs_le_abs_sub (F (X ω)) (F 0)).trans
    (hF_bounded (X ω) 0)

/-- A bounded Lipschitz test function detects an error only through its small
pointwise part and the probability of the remaining tail. -/
private lemma delta_bounded_lipschitz_integral_error
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : Ω → EuclideanSpace ℝ κ'}
    (hU : AEMeasurable U μ) (hV : AEMeasurable V μ)
    (F : EuclideanSpace ℝ κ' → ℝ)
    {K : ℝ≥0} (hF_lip : LipschitzWith K F)
    {C : ℝ} (hF_bounded : ∀ x y, dist (F x) (F y) ≤ C)
    {δ : ℝ} (hδ : 0 < δ) :
    ‖(∫ ω, F (U ω) ∂μ) - ∫ ω, F (V ω) ∂μ‖ ≤
      (K : ℝ) * δ + C * μ.real {ω | δ ≤ ‖U ω - V ω‖} := by
  have h_int_U : Integrable (fun ω => F (U ω)) μ :=
    delta_bounded_test_integrable hU F hF_lip.continuous hF_bounded
  have h_int_V : Integrable (fun ω => F (V ω)) μ :=
    delta_bounded_test_integrable hV F hF_lip.continuous hF_bounded
  have h_int_sub : Integrable (fun ω => ‖F (U ω) - F (V ω)‖) μ :=
    (h_int_U.sub h_int_V).norm
  have hs : NullMeasurableSet {ω | ‖U ω - V ω‖ < δ} μ :=
    nullMeasurableSet_lt (by fun_prop) (by fun_prop)
  rw [← integral_sub h_int_U h_int_V]
  calc
    ‖∫ ω, F (U ω) - F (V ω) ∂μ‖ ≤
        ∫ ω, ‖F (U ω) - F (V ω)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ = (∫ ω in {ω | ‖U ω - V ω‖ < δ}, ‖F (U ω) - F (V ω)‖ ∂μ) +
        ∫ ω in {ω | δ ≤ ‖U ω - V ω‖}, ‖F (U ω) - F (V ω)‖ ∂μ := by
      symm
      simp_rw [← not_lt]
      exact integral_add_compl₀ hs h_int_sub
    _ ≤ (∫ ω in {ω | ‖U ω - V ω‖ < δ}, (K : ℝ) * δ ∂μ) +
        ∫ ω in {ω | δ ≤ ‖U ω - V ω‖}, C ∂μ := by
      apply add_le_add
      · refine setIntegral_mono_on₀ h_int_sub.integrableOn integrableOn_const hs ?_
        intro ω hω
        exact hF_lip.norm_sub_le_of_le hω.le
      · refine setIntegral_mono h_int_sub.integrableOn integrableOn_const ?_
        intro ω
        change ‖F (U ω) - F (V ω)‖ ≤ C
        simpa only [dist_eq_norm] using hF_bounded (U ω) (V ω)
    _ = (K : ℝ) * δ * μ.real {ω | ‖U ω - V ω‖ < δ} +
        C * μ.real {ω | δ ≤ ‖U ω - V ω‖} := by
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
        Set.univ_inter, smul_eq_mul]
      ring
    _ ≤ (K : ℝ) * δ + C * μ.real {ω | δ ≤ ‖U ω - V ω‖} := by
      have hm : μ.real {ω | ‖U ω - V ω‖ < δ} ≤ 1 := measureReal_le_one
      have hmul := mul_le_mul_of_nonneg_left hm (mul_nonneg K.coe_nonneg hδ.le)
      have hmul' :
          (K : ℝ) * δ * μ.real {ω | ‖U ω - V ω‖ < δ} ≤ (K : ℝ) * δ := by
        simpa only [mul_one] using hmul
      exact add_le_add hmul' le_rfl

/-- Vanishing error tails imply vanishing differences of bounded Lipschitz
test integrals, without identifying the underlying probability spaces. -/
private lemma delta_bounded_lipschitz_integral_difference_tendsto_zero
    {Ω' : ℕ → Type*} [∀ M, MeasurableSpace (Ω' M)]
    (P : (M : ℕ) → Measure (Ω' M)) [∀ M, IsProbabilityMeasure (P M)]
    (U V : (M : ℕ) → Ω' M → EuclideanSpace ℝ κ')
    (hU : ∀ M, AEMeasurable (U M) (P M))
    (hV : ∀ M, AEMeasurable (V M) (P M))
    (htail : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun M => (P M).real {ω | δ ≤ ‖U M ω - V M ω‖})
        atTop (𝓝 0))
    (F : EuclideanSpace ℝ κ' → ℝ)
    {K : ℝ≥0} (hF_lip : LipschitzWith K F)
    {C : ℝ} (hF_bounded : ∀ x y, dist (F x) (F y) ≤ C) :
    Tendsto
      (fun M => (∫ ω, F (U M ω) ∂P M) - ∫ ω, F (V M ω) ∂P M)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let δ : ℝ := ε / (2 * ((K : ℝ) + 1))
  have hden : 0 < 2 * ((K : ℝ) + 1) := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have heq : δ * (2 * ((K : ℝ) + 1)) = ε := by
    exact div_mul_cancel₀ ε (ne_of_gt hden)
  have hsmall : (K : ℝ) * δ < ε := by
    have hnonneg : 0 ≤ (K : ℝ) * δ := mul_nonneg K.coe_nonneg hδ.le
    nlinarith
  have hlim :
      Tendsto
        (fun M => (K : ℝ) * δ +
          C * (P M).real {ω | δ ≤ ‖U M ω - V M ω‖})
        atTop (𝓝 ((K : ℝ) * δ)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (K : ℝ) * δ) atTop (𝓝 ((K : ℝ) * δ))).add
        ((htail δ hδ).const_mul C)
  filter_upwards [hlim.eventually_lt_const hsmall] with M hM
  rw [dist_eq_norm, sub_zero]
  exact (delta_bounded_lipschitz_integral_error
    (hU M) (hV M) F hF_lip hF_bounded hδ).trans_lt hM

/-- Uniform approximation on each bounded set bounds the probability of a large
remainder by a norm tail of the original random vector. No measurability of the
events is needed for this outer-measure comparison. -/
private lemma delta_eventually_remainder_tail_le
    {Ω' : ℕ → Type*} [∀ M, MeasurableSpace (Ω' M)]
    (P : (M : ℕ) → Measure (Ω' M))
    (X : (M : ℕ) → Ω' M → EuclideanSpace ℝ κ)
    (Y : (M : ℕ) → Ω' M → EuclideanSpace ℝ κ')
    (L : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ')
    (happrox : ∀ (R ε : ℝ), 0 < ε →
      ∀ᶠ M : ℕ in atTop, ∀ ω : Ω' M,
        ‖X M ω‖ ≤ R → ‖Y M ω - L (X M ω)‖ ≤ ε)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop,
      (P M) {ω | ε ≤ ‖Y M ω - L (X M ω)‖} ≤
        (P M) {ω | R < ‖X M ω‖} := by
  filter_upwards [happrox R (ε / 2) (half_pos hε)] with M hM
  apply measure_mono
  intro ω hω
  change R < ‖X M ω‖
  change ε ≤ ‖Y M ω - L (X M ω)‖ at hω
  by_contra hnot
  have herr := hM ω (le_of_not_gt hnot)
  linarith

/-- Tightness of the laws gives the eventual norm-tail bounds needed for the
remainder estimate. The underlying sample spaces need not agree. -/
private lemma delta_norm_tails_from_tight_laws
    {Ω' : ℕ → Type*} [∀ M, MeasurableSpace (Ω' M)]
    (P : (M : ℕ) → Measure (Ω' M))
    (X : (M : ℕ) → Ω' M → EuclideanSpace ℝ κ)
    (hXm : ∀ M, AEMeasurable (X M) (P M))
    (S : Set (Measure (EuclideanSpace ℝ κ)))
    (hS : IsTightMeasureSet S)
    (hmem : ∀ M, (P M).map (X M) ∈ S)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ R : ℝ, ∀ᶠ M : ℕ in atTop,
      (P M) {ω | R < ‖X M ω‖} < η := by
  have hlim := tendsto_measure_norm_gt_of_isTightMeasureSet hS
  obtain ⟨R, hR⟩ := (hlim.eventually_lt_const hη).exists
  refine ⟨R, Filter.Eventually.of_forall (fun M => ?_)⟩
  have hle :
      ((P M).map (X M)) {x | R < ‖x‖} ≤
        ⨆ μ ∈ S, μ {x | R < ‖x‖} :=
    le_iSup_of_le ((P M).map (X M))
      (le_iSup_of_le (hmem M) le_rfl)
  have hs : MeasurableSet {x : EuclideanSpace ℝ κ | R < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [Measure.map_apply_of_aemeasurable (hXm M) hs] at hle
  exact hle.trans_lt hR

/-- Once eventual norm-tail bounds are available, uniform approximation on bounded
sets makes every positive remainder tail tend to zero, also on varying spaces. -/
private lemma delta_remainder_tails_tendsto_zero
    {Ω' : ℕ → Type*} [∀ M, MeasurableSpace (Ω' M)]
    (P : (M : ℕ) → Measure (Ω' M))
    (X : (M : ℕ) → Ω' M → EuclideanSpace ℝ κ)
    (Y : (M : ℕ) → Ω' M → EuclideanSpace ℝ κ')
    (L : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ')
    (happrox : ∀ (R ε : ℝ), 0 < ε →
      ∀ᶠ M : ℕ in atTop, ∀ ω : Ω' M,
        ‖X M ω‖ ≤ R → ‖Y M ω - L (X M ω)‖ ≤ ε)
    (htail : ∀ η : ℝ≥0∞, 0 < η →
      ∃ R : ℝ, ∀ᶠ M : ℕ in atTop, (P M) {ω | R < ‖X M ω‖} < η)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun M => (P M) {ω | ε ≤ ‖Y M ω - L (X M ω)‖})
      atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact (not_lt_of_ge (zero_le : (0 : ℝ≥0∞) ≤ b) hb).elim
  · intro b hb
    obtain ⟨R, hR⟩ := htail b hb
    filter_upwards
      [hR, delta_eventually_remainder_tail_le P X Y L happrox R hε]
      with M hM herr
    exact herr.trans_lt hM

/-- Tight laws and uniform approximation on bounded sets also give convergence of
the real-valued remainder-tail probabilities, as needed for integral estimates. -/
private lemma delta_remainder_real_tails_from_tight_laws
    {Ω' : ℕ → Type*} [∀ M, MeasurableSpace (Ω' M)]
    (P : (M : ℕ) → Measure (Ω' M))
    (X : (M : ℕ) → Ω' M → EuclideanSpace ℝ κ)
    (Y : (M : ℕ) → Ω' M → EuclideanSpace ℝ κ')
    (L : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ')
    (hXm : ∀ M, AEMeasurable (X M) (P M))
    (happrox : ∀ (R ε : ℝ), 0 < ε →
      ∀ᶠ M : ℕ in atTop, ∀ ω : Ω' M,
        ‖X M ω‖ ≤ R → ‖Y M ω - L (X M ω)‖ ≤ ε)
    (S : Set (Measure (EuclideanSpace ℝ κ)))
    (hS : IsTightMeasureSet S)
    (hmem : ∀ M, (P M).map (X M) ∈ S)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun M => (P M).real {ω | ε ≤ ‖Y M ω - L (X M ω)‖})
      atTop (𝓝 0) := by
  have htail : ∀ η : ℝ≥0∞, 0 < η →
      ∃ R : ℝ, ∀ᶠ M : ℕ in atTop, (P M) {ω | R < ‖X M ω‖} < η := by
    intro η hη
    exact delta_norm_tails_from_tight_laws P X hXm S hS hmem hη
  have hzero :=
    delta_remainder_tails_tendsto_zero P X Y L happrox htail hε
  change Tendsto
    (fun M => ((P M) {ω | ε ≤ ‖Y M ω - L (X M ω)‖}).toReal)
    atTop (𝓝 (0 : ℝ))
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hzero

/-- For tight input laws, uniform approximation on bounded sets makes the
bounded Lipschitz test integrals of the output and its linearization asymptotically equal. -/
private lemma delta_test_integral_difference_from_tight_laws
    {Ω' : ℕ → Type*} [∀ M, MeasurableSpace (Ω' M)]
    (P : (M : ℕ) → Measure (Ω' M)) [∀ M, IsProbabilityMeasure (P M)]
    (X : (M : ℕ) → Ω' M → EuclideanSpace ℝ κ)
    (Y : (M : ℕ) → Ω' M → EuclideanSpace ℝ κ')
    (L : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ')
    (hXm : ∀ M, AEMeasurable (X M) (P M))
    (hYm : ∀ M, AEMeasurable (Y M) (P M))
    (happrox : ∀ (R ε : ℝ), 0 < ε →
      ∀ᶠ M : ℕ in atTop, ∀ ω : Ω' M,
        ‖X M ω‖ ≤ R → ‖Y M ω - L (X M ω)‖ ≤ ε)
    (S : Set (Measure (EuclideanSpace ℝ κ)))
    (hS : IsTightMeasureSet S)
    (hmem : ∀ M, (P M).map (X M) ∈ S)
    (F : EuclideanSpace ℝ κ' → ℝ)
    {K : ℝ≥0} (hF_lip : LipschitzWith K F)
    {C : ℝ} (hF_bounded : ∀ x y, dist (F x) (F y) ≤ C) :
    Tendsto
      (fun M => (∫ ω, F (Y M ω) ∂P M) - ∫ ω, F (L (X M ω)) ∂P M)
      atTop (𝓝 0) := by
  refine delta_bounded_lipschitz_integral_difference_tendsto_zero P Y
    (fun M ω => L (X M ω)) hYm
    (fun M => L.continuous.measurable.comp_aemeasurable (hXm M))
    ?_ F hF_lip hF_bounded
  intro δ hδ
  exact delta_remainder_real_tails_from_tight_laws
    P X Y L hXm happrox S hS hmem hδ

/-- The remaining probabilistic step has no local neighborhoods or scaling sequence:
uniform approximation on bounded sets of a sequence converging in law suffices. -/
private lemma tendstoInDistribution_of_uniform_bounded_approximation
    {Ω' : ℕ → Type*} [∀ M, MeasurableSpace (Ω' M)]
    (P : (M : ℕ) → Measure (Ω' M)) [∀ M, IsProbabilityMeasure (P M)]
    (X : (M : ℕ) → Ω' M → EuclideanSpace ℝ κ)
    (Y : (M : ℕ) → Ω' M → EuclideanSpace ℝ κ')
    (L : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ')
    (hYm : ∀ M, AEMeasurable (Y M) (P M))
    (happrox : ∀ (R ε : ℝ), 0 < ε →
      ∀ᶠ M : ℕ in atTop, ∀ ω : Ω' M,
        ‖X M ω‖ ≤ R → ‖Y M ω - L (X M ω)‖ ≤ ε)
    (γ : Measure (EuclideanSpace ℝ κ)) [IsProbabilityMeasure γ]
    (h : TendstoInDistribution X atTop id P γ) :
    TendstoInDistribution Y atTop L P γ := by
  have hXm := h.forall_aemeasurable
  let μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ κ) := fun M => ⟨(P M).map (X M), inferInstance⟩
  let γ₀ : ProbabilityMeasure (EuclideanSpace ℝ κ) := ⟨γ.map id, inferInstance⟩
  have hlim : Tendsto μs atTop (𝓝 γ₀) := h.tendsto
  have hγ₀ : (γ₀ : Measure (EuclideanSpace ℝ κ)) = γ := Measure.map_id
  have hcomp : IsCompact (closure (range μs)) := by
    have h1 := hlim.isCompact_insert_range
    exact h1.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert _ _) h1.isClosed)
  have hS := isTightMeasureSet_of_isCompact_closure hcomp
  refine ⟨hYm, L.continuous.aemeasurable, ?_⟩
  refine tendsto_iff_forall_lipschitz_integral_tendsto.2 ?_
  intro F hbd hlip
  obtain ⟨C, hC⟩ := hbd
  obtain ⟨K, hK⟩ := hlip
  have h1 := delta_test_integral_difference_from_tight_laws P X Y L hXm hYm happrox _ hS
    (fun M => ⟨μs M, mem_range_self M, rfl⟩) F hK hC
  have h2 := (tendsto_iff_forall_lipschitz_integral_tendsto.1 hlim) (fun x => F (L x))
    ⟨C, fun x y => hC (L x) (L y)⟩ ⟨_, hK.comp L.lipschitz⟩
  have hFc : Continuous F := hK.continuous
  have h3 : ∀ M, ∫ x, F (L x) ∂((μs M : ProbabilityMeasure (EuclideanSpace ℝ κ)) :
      Measure (EuclideanSpace ℝ κ)) = ∫ ω, F (L (X M ω)) ∂P M := fun M =>
    integral_map (hXm M) (hFc.comp L.continuous).aestronglyMeasurable
  have h4 := h1.add (h2.congr h3)
  simp only [sub_add_cancel, zero_add] at h4
  have h5 : ∫ x, F (L x) ∂(γ₀ : Measure (EuclideanSpace ℝ κ)) = ∫ y, F y ∂(γ.map L) := by
    rw [integral_map L.continuous.aemeasurable hFc.aestronglyMeasurable, hγ₀]
  rw [h5] at h4
  refine h4.congr fun M => ?_
  exact (integral_map (hYm M) hFc.aestronglyMeasurable).symm

/-- The remaining probabilistic step: a locally uniform linearization transfers convergence
in distribution, including when the underlying probability spaces vary with the index. -/
private lemma tendstoInDistribution_of_local_linearization
    {Ω' : ℕ → Type*} [∀ M, MeasurableSpace (Ω' M)]
    (P : (M : ℕ) → Measure (Ω' M)) [∀ M, IsProbabilityMeasure (P M)]
    (A : (M : ℕ) → Ω' M → EuclideanSpace ℝ κ)
    (a : ℕ → EuclideanSpace ℝ κ) {a₀ : EuclideanSpace ℝ κ}
    (ha : Tendsto a atTop (𝓝 a₀))
    (L : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ')
    (B : ℕ → (EuclideanSpace ℝ κ × EuclideanSpace ℝ κ) → EuclideanSpace ℝ κ')
    (hBm : ∀ M, AEMeasurable (fun ω => B M (A M ω, a M)) (P M))
    (hlocal : ∀ δ : ℝ, 0 < δ →
      ∀ᶠ p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ in 𝓝 (a₀, a₀),
        ∀ M : ℕ,
          ‖B M p - L (√(M : ℝ) • (p.1 - p.2))‖ ≤
            δ * ‖√(M : ℝ) • (p.1 - p.2)‖)
    (γ : Measure (EuclideanSpace ℝ κ)) [IsProbabilityMeasure γ]
    (h : TendstoInDistribution
      (fun (M : ℕ) ω => √(M : ℝ) • (A M ω - a M)) atTop id P γ) :
    TendstoInDistribution (fun (M : ℕ) ω => B M (A M ω, a M)) atTop L P γ := by
  refine tendstoInDistribution_of_uniform_bounded_approximation P
    (fun (M : ℕ) ω => √(M : ℝ) • (A M ω - a M))
    (fun (M : ℕ) ω => B M (A M ω, a M)) L hBm ?_ γ h
  intro R ε hε
  filter_upwards
    [delta_local_linearization_uniform_on_bounded a ha L B hlocal R hε]
    with M hM
  intro ω hω
  exact hM (A M ω) hω

/-- **Delta method.** Random vectors `A_M` on probability spaces that may change with `M`, centers
`a_M → a₀`, and a function `g` that is strictly differentiable at `a₀`. If `√M (A_M - a_M)` converges
in law to `γ`, then `√M (g(A_M) - g(a_M))` converges in law to the image of `γ` under `g'`. -/
public theorem delta_method {Ω' : ℕ → Type*} [∀ M, MeasurableSpace (Ω' M)]
    (P : (M : ℕ) → Measure (Ω' M)) [∀ M, IsProbabilityMeasure (P M)]
    (A : (M : ℕ) → Ω' M → EuclideanSpace ℝ κ) (a : ℕ → EuclideanSpace ℝ κ) {a₀ : EuclideanSpace ℝ κ}
    (ha : Tendsto a atTop (𝓝 a₀)) (g : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ')
    (g' : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ') (hg : HasStrictFDerivAt g g' a₀)
    (hgm : ∀ M, AEMeasurable (fun ω => g (A M ω)) (P M)) (γ : Measure (EuclideanSpace ℝ κ))
    [IsProbabilityMeasure γ]
    (h : TendstoInDistribution (fun (M : ℕ) ω => √(M : ℝ) • (A M ω - a M)) atTop id P γ) :
    TendstoInDistribution (fun (M : ℕ) ω => √(M : ℝ) • (g (A M ω) - g (a M))) atTop g' P γ := by
  refine tendstoInDistribution_of_local_linearization P A a ha g'
    (fun M p => √(M : ℝ) • (g p.1 - g p.2)) ?_ ?_ γ h
  · intro M
    exact delta_scaled_difference_aemeasurable (hgm M) (g (a M)) (√(M : ℝ))
  · intro δ hδ
    filter_upwards [delta_eventually_scaled_remainder_bound g g' hg hδ] with p hp
    intro M
    exact hp (√(M : ℝ))

end ChromatinGCI
