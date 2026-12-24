-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Main.ClipCount
public import ChromatinGCI.Main.ClipGrowth
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Theorem 3(3): bias and noise of one clipped entry -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction

noncomputable section
namespace ChromatinGCI

private theorem entry_clip_mem_Icc {a p : ℝ} (ha : a ≤ 1 / 2) :
    max a (min p (1 - a)) ∈ Icc a (1 - a) := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

private theorem entry_clip_eq_of_mem {a ε p : ℝ} (ha : a ≤ ε)
    (hp : p ∈ Icc ε (1 - ε)) :
    max a (min p (1 - a)) = p := by
  have hp_upper : p ≤ 1 - a := by
    linarith [hp.2]
  rw [min_eq_left hp_upper, max_eq_right (ha.trans hp.1)]

/-- Measurability uses only the discrete, count-valued statistic, not regularity of `f`. -/
private theorem clipped_transform_measurable
    {X : Type*} [MeasurableSpace X] {A : Set X} (hA : MeasurableSet A)
    (M : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    Measurable fun x : Fin M → X =>
      f (max a (min ((count x A : ℝ) / M) (1 - a))) := by
  have hg : Measurable fun n : ℕ =>
      f (max a (min ((n : ℝ) / M) (1 - a))) :=
    measurable_of_countable _
  exact hg.comp (count_measurable hA M)

/-- The lower clipping threshold gives the required uniform polynomial bound. -/
private theorem clipped_inverse_polynomial_bound {d : ℕ} (hd : 1 ≤ d)
    {ε a : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2))
    (k M : ℕ) (hM : 1 ≤ M)
    (ha : ((M : ℝ) ^ k)⁻¹ ≤ a) (ha_upper : a ≤ ε) (p : ℝ) :
    0 < (chiSqInv d (max a (min p (1 - a))))⁻¹ ∧
      (chiSqInv d (max a (min p (1 - a))))⁻¹ ≤ (M : ℝ) ^ (2 * k) := by
  have hM_one : (1 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hM
  have hM_pos : 0 < (M : ℝ) := by
    linarith
  have hpow : 0 < (M : ℝ) ^ k := pow_pos hM_pos _
  have ha_pos : 0 < a := (inv_pos.mpr hpow).trans_le ha
  let q : ℝ := max a (min p (1 - a))
  have hq : q ∈ Icc a (1 - a) :=
    entry_clip_mem_Icc (ha_upper.trans hε.2.le)
  have hq_pos : 0 < q := ha_pos.trans_le hq.1
  have hq_lt_one : q < 1 := by
    linarith [hq.2]
  have hq01 : q ∈ Ioo (0 : ℝ) 1 := ⟨hq_pos, hq_lt_one⟩
  have hprod : (1 : ℝ) ≤ q * (M : ℝ) ^ k := by
    apply (div_le_iff₀ hpow).mp
    simpa only [one_div] using ha.trans hq.1
  have hinv : q⁻¹ ≤ (M : ℝ) ^ k := by
    have hdiv : (1 : ℝ) / q ≤ (M : ℝ) ^ k :=
      (div_le_iff₀ hq_pos).2 (by nlinarith [hprod])
    simpa only [one_div] using hdiv
  have hsq : (q⁻¹) ^ 2 ≤ ((M : ℝ) ^ k) ^ 2 := by
    have hnonneg :
        0 ≤ ((M : ℝ) ^ k - q⁻¹) * ((M : ℝ) ^ k + q⁻¹) :=
      mul_nonneg (sub_nonneg.mpr hinv)
        (add_nonneg hpow.le (inv_nonneg.mpr hq_pos.le))
    nlinarith
  change 0 < (chiSqInv d q)⁻¹ ∧
    (chiSqInv d q)⁻¹ ≤ (M : ℝ) ^ (2 * k)
  refine ⟨inv_pos.mpr (chiSq_quantile_spec hd hq01).1, ?_⟩
  calc
    (chiSqInv d q)⁻¹ ≤ (q⁻¹) ^ 2 := chiSqInv_inv_le hd hq01
    _ ≤ ((M : ℝ) ^ k) ^ 2 := hsq
    _ = (M : ℝ) ^ (2 * k) := by
      rw [← pow_mul, Nat.mul_comm k 2]

/-- A local Lipschitz bound transfers Hoeffding concentration through clipping. -/
private theorem entry_noise_of_lipschitz
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {A : Set X}
    (hA : MeasurableSet A) {ε : ℝ}
    (hP : μ.real A ∈ Ioo ε (1 - ε))
    (δ : ℕ → ℝ) (hδ : ∀ᶠ M : ℕ in atTop, δ M ≤ ε)
    (f : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ p ∈ Icc ε (1 - ε), |f p - f (μ.real A)| ≤ L * |p - μ.real A|) :
    ∀ η : ℝ, 0 < η → ∃ K : ℝ, ∀ᶠ M : ℕ in atTop,
      (Measure.pi fun _ : Fin M => μ).real
        {x | K / √(M : ℝ) <
          |f (max (δ M) (min ((count x A : ℝ) / M) (1 - δ M))) -
            f (μ.real A)|} ≤ η := by
  classical
  intro η hη
  let t : ℝ := √(1 / η)
  let γ : ℝ := min (μ.real A - ε) (1 - ε - μ.real A)
  have ht : 0 < t := Real.sqrt_pos.2 (one_div_pos.mpr hη)
  have ht_sq : t ^ 2 = 1 / η :=
    Real.sq_sqrt (one_div_pos.mpr hη).le
  have hηt : η * t ^ 2 = 1 := by
    rw [ht_sq]
    field_simp [ne_of_gt hη]
  have hγ : 0 < γ := by
    exact lt_min (sub_pos.mpr hP.1) (sub_pos.mpr hP.2)
  have hγ_left : γ ≤ μ.real A - ε := min_le_left _ _
  have hγ_right : γ ≤ 1 - ε - μ.real A := min_le_right _ _
  have hexp : 2 * Real.exp (-2 * t ^ 2) ≤ η := by
    have he := Real.add_one_le_exp (2 * t ^ 2)
    have he_mul := mul_le_mul_of_nonneg_left he hη.le
    rw [show -2 * t ^ 2 = -(2 * t ^ 2) by ring, Real.exp_neg,
      ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    nlinarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (t / γ) ^ 2 ≤ (n : ℝ) := exists_nat_ge _
  refine ⟨(L + 1) * t, ?_⟩
  filter_upwards [hδ, eventually_ge_atTop (max 1 n)] with M hδM hMn
  have hM : 1 ≤ M := (le_max_left 1 n).trans hMn
  have hnM : n ≤ M := (le_max_right 1 n).trans hMn
  have hM_one : (1 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hM
  have hM_pos : 0 < (M : ℝ) := by
    linarith
  have hsqrt : 0 < √(M : ℝ) := Real.sqrt_pos.2 hM_pos
  have hnM_real : (n : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hnM
  have hroot : t / γ ≤ √(M : ℝ) := by
    have h := Real.sqrt_le_sqrt (hn.trans hnM_real)
    simpa only [Real.sqrt_sq (div_pos ht hγ).le] using h
  have hthreshold : t / √(M : ℝ) ≤ γ := by
    apply (div_le_iff₀ hsqrt).2
    have h := (div_le_iff₀ hγ).mp hroot
    nlinarith
  have hsub :
      {x : Fin M → X | (L + 1) * t / √(M : ℝ) <
        |f (max (δ M) (min ((count x A : ℝ) / M) (1 - δ M))) -
          f (μ.real A)|} ⊆
      {x : Fin M → X | t / √(M : ℝ) ≤
        |(count x A : ℝ) / M - μ.real A|} := by
    intro x hx
    let p : ℝ := (count x A : ℝ) / M
    change (L + 1) * t / √(M : ℝ) <
      |f (max (δ M) (min p (1 - δ M))) - f (μ.real A)| at hx
    change t / √(M : ℝ) ≤ |p - μ.real A|
    by_contra hnot
    have hsmall : |p - μ.real A| < t / √(M : ℝ) :=
      lt_of_not_ge hnot
    have habs : |p - μ.real A| ≤ γ :=
      hsmall.le.trans hthreshold
    have hp : p ∈ Icc ε (1 - ε) := by
      obtain ⟨hlo, hhi⟩ := abs_le.mp habs
      constructor <;> linarith [hγ_left, hγ_right]
    have hclip : max (δ M) (min p (1 - δ M)) = p :=
      entry_clip_eq_of_mem hδM hp
    rw [hclip] at hx
    have hb : |f p - f (μ.real A)| ≤ (L + 1) * t / √(M : ℝ) := by
      calc
        |f p - f (μ.real A)| ≤ L * |p - μ.real A| := hf p hp
        _ ≤ L * (t / √(M : ℝ)) :=
          mul_le_mul_of_nonneg_left hsmall.le hL
        _ ≤ (L + 1) * (t / √(M : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_pos ht hsqrt).le
        _ = (L + 1) * t / √(M : ℝ) := by ring
    exact (not_lt_of_ge hb) hx
  have hexponent :
      -2 * (M : ℝ) * (t / √(M : ℝ)) ^ 2 = -2 * t ^ 2 := by
    rw [div_pow, Real.sq_sqrt hM_pos.le]
    field_simp [ne_of_gt hM_pos] <;> ring
  calc
    _ ≤ (Measure.pi fun _ : Fin M => μ).real
        {x | t / √(M : ℝ) ≤ |(count x A : ℝ) / M - μ.real A|} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ 2 * Real.exp (-2 * (M : ℝ) * (t / √(M : ℝ)) ^ 2) :=
      count_hoeffding μ hA hM (div_pos ht hsqrt)
    _ = 2 * Real.exp (-2 * t ^ 2) := by rw [hexponent]
    _ ≤ η := hexp

private theorem entry_frequency_mem_Icc
    {X : Type*} {M : ℕ} (hM : 1 ≤ M) (x : Fin M → X) (A : Set X) :
    (count x A : ℝ) / M ∈ Icc (0 : ℝ) 1 := by
  classical
  have hcount : count x A ≤ M := by
    have hsub :
        (Finset.univ.filter fun m : Fin M => x m ∈ A) ⊆ Finset.univ :=
      Finset.filter_subset _ _
    simpa [count] using Finset.card_le_card hsub
  have hM_one : (1 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hM
  have hM_pos : 0 < (M : ℝ) := by
    linarith
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) hM_pos.le
  · apply (div_le_iff₀ hM_pos).2
    have hcount_real : (count x A : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast hcount
    simpa only [one_mul] using hcount_real

/-- Exponential decay controls any fixed power along positive linear arguments. -/
private theorem entry_exponential_power_bound (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ M : ℕ in atTop,
      (M : ℝ) ^ n * Real.exp (-(a * (M : ℝ))) ≤ (a ^ n)⁻¹ := by
  have hscale : Tendsto (fun M : ℕ => a * (M : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    obtain ⟨m, hm⟩ : ∃ m : ℕ, b / a ≤ (m : ℝ) := exists_nat_ge _
    filter_upwards [eventually_ge_atTop m] with M hM
    have hcast : (m : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast hM
    have h := (div_le_iff₀ ha).mp (hm.trans hcast)
    nlinarith
  have hlim :
      Tendsto
        (fun M : ℕ =>
          (a * (M : ℝ)) ^ n * Real.exp (-(a * (M : ℝ))))
        atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hscale
  have hsmall :
      ∀ᶠ M : ℕ in atTop,
        (a * (M : ℝ)) ^ n * Real.exp (-(a * (M : ℝ))) < 1 :=
    hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hsmall] with M hM
  have hquot :
      (M : ℝ) ^ n * Real.exp (-(a * (M : ℝ))) ≤ 1 / a ^ n := by
    apply (le_div_iff₀ (pow_pos ha n)).2
    calc
      (M : ℝ) ^ n * Real.exp (-(a * (M : ℝ))) * a ^ n =
          (a * (M : ℝ)) ^ n * Real.exp (-(a * (M : ℝ))) := by
            rw [mul_pow]
            ring
      _ ≤ 1 := hM.le
  simpa only [one_div] using hquot

/-- A polynomial times the Hoeffding tail is eventually bounded by a constant over `M`. -/
private theorem entry_polynomial_exponential_bound
    (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (b : ℝ) (hb : 0 ≤ b) :
    ∃ C : ℝ, ∀ᶠ M : ℕ in atTop,
      ((M : ℝ) ^ n + b) * (2 * Real.exp (-2 * M * γ ^ 2)) ≤ C / M := by
  let a : ℝ := 2 * γ ^ 2
  have ha : 0 < a := mul_pos (by norm_num) (pow_pos hγ 2)
  refine ⟨2 * (a ^ (n + 1))⁻¹ + 2 * b * a⁻¹, ?_⟩
  filter_upwards
      [entry_exponential_power_bound (n + 1) ha,
        entry_exponential_power_bound 1 ha, eventually_ge_atTop 1]
      with M hnM h1M hM
  have hM_one : (1 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hM
  have hM_pos : 0 < (M : ℝ) := by
    linarith
  have h1 :
      (M : ℝ) * Real.exp (-(a * (M : ℝ))) ≤ a⁻¹ := by
    simpa only [pow_one] using h1M
  have hexponent : -2 * (M : ℝ) * γ ^ 2 = -(a * (M : ℝ)) := by
    dsimp [a]
    ring
  rw [hexponent]
  apply (le_div_iff₀ hM_pos).2
  calc
    ((M : ℝ) ^ n + b) * (2 * Real.exp (-(a * (M : ℝ)))) * (M : ℝ) =
        2 * ((M : ℝ) ^ (n + 1) * Real.exp (-(a * (M : ℝ)))) +
          2 * b * ((M : ℝ) * Real.exp (-(a * (M : ℝ)))) := by
            rw [pow_succ]
            ring
    _ ≤ 2 * (a ^ (n + 1))⁻¹ + 2 * b * a⁻¹ :=
      add_le_add
        (mul_le_mul_of_nonneg_left hnM (by norm_num))
        (mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) hb))

/--
The remaining probabilistic bias step, isolated from quantile regularity and growth.
The clipped transform has polynomial growth, and its local linearization has a
quadratic remainder. Centering the linear term uses `count_moments`; the part
outside the fixed interior interval is controlled by `count_hoeffding`.
-/
private theorem entry_bias_of_taylor
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {A : Set X}
    (hA : MeasurableSet A) {ε : ℝ}
    (hP : μ.real A ∈ Ioo ε (1 - ε))
    (δ : ℕ → ℝ) (hδ : ∀ᶠ M : ℕ in atTop, δ M ≤ ε)
    (k : ℕ) (f : ℝ → ℝ)
    (hbound : ∀ᶠ M : ℕ in atTop, ∀ p : ℝ,
      |f (max (δ M) (min p (1 - δ M)))| ≤ (M : ℝ) ^ (2 * k))
    (c L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ p ∈ Icc ε (1 - ε),
      |f p - f (μ.real A) - c * (p - μ.real A)| ≤ L * (p - μ.real A) ^ 2) :
    ∃ C : ℝ, ∀ᶠ M : ℕ in atTop,
      |(∫ x : Fin M → X,
        f (max (δ M) (min ((count x A : ℝ) / M) (1 - δ M)))
          ∂Measure.pi fun _ => μ) - f (μ.real A)| ≤ C / M := by
  classical
  let P : ℝ := μ.real A
  let γ : ℝ := min (P - ε) (1 - ε - P)
  have hγ : 0 < γ :=
    lt_min (sub_pos.mpr hP.1) (sub_pos.mpr hP.2)
  have hγ_left : γ ≤ P - ε := min_le_left _ _
  have hγ_right : γ ≤ 1 - ε - P := min_le_right _ _
  have hP_zero : 0 ≤ P := ENNReal.toReal_nonneg
  have hP_one : P ≤ 1 := by
    calc
      P ≤ μ.real univ :=
        ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono (subset_univ A))
      _ = 1 := by simp
  obtain ⟨Ctail, htail⟩ :=
    entry_polynomial_exponential_bound (2 * k) hγ (|f P| + |c|)
      (add_nonneg (abs_nonneg _) (abs_nonneg _))
  refine ⟨L / 4 + Ctail, ?_⟩
  filter_upwards [hδ, hbound, htail, eventually_ge_atTop 1]
    with M hδM hboundM htailM hM
  let ν : Measure (Fin M → X) := Measure.pi fun _ => μ
  let z : (Fin M → X) → ℝ := fun x => (count x A : ℝ) / M - P
  let Y : (Fin M → X) → ℝ := fun x =>
    f (max (δ M) (min ((count x A : ℝ) / M) (1 - δ M)))
  let B : ℝ := (M : ℝ) ^ (2 * k) + |f P| + |c|
  let bad : Set (Fin M → X) := {x | γ ≤ |z x|}
  change |(∫ x, Y x ∂ν) - f P| ≤ (L / 4 + Ctail) / M
  have hM_one : (1 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hM
  have hM_pos : 0 < (M : ℝ) := by
    linarith
  have hB : 0 ≤ B :=
    add_nonneg
      (add_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (abs_nonneg _))
      (abs_nonneg _)
  have hz_measurable : Measurable z := by
    have hfreq : Measurable fun x : Fin M → X => (count x A : ℝ) / M :=
      (measurable_of_countable (fun n : ℕ => (n : ℝ) / M)).comp
        (count_measurable hA M)
    exact hfreq.sub measurable_const
  have hz_abs_measurable : Measurable fun x => |z x| := by
    simpa only [Real.norm_eq_abs] using hz_measurable.norm
  have hY_measurable : Measurable Y :=
    clipped_transform_measurable hA M (δ M) f
  have hbad : MeasurableSet bad :=
    measurableSet_le measurable_const hz_abs_measurable
  have hz_bound : ∀ x, |z x| ≤ 1 := by
    intro x
    obtain ⟨hp_zero, hp_one⟩ := entry_frequency_mem_Icc hM x A
    dsimp [z]
    rw [abs_le]
    constructor <;> linarith
  have hY_bound : ∀ x, |Y x| ≤ (M : ℝ) ^ (2 * k) := by
    intro x
    exact hboundM _
  have hz_integrable : Integrable z ν := by
    refine
      (integrable_const (1 : ℝ) :
        Integrable (fun _ : Fin M → X => (1 : ℝ)) ν).mono'
        hz_measurable.aestronglyMeasurable ?_
    filter_upwards [] with x
    simpa only [Real.norm_eq_abs] using hz_bound x
  have hz2_integrable : Integrable (fun x => z x ^ 2) ν := by
    refine
      (integrable_const (1 : ℝ) :
        Integrable (fun _ : Fin M → X => (1 : ℝ)) ν).mono'
        (hz_measurable.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [] with x
    have hsq : |z x| ^ 2 ≤ (1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hz_bound x) 2
    simpa only [Real.norm_eq_abs, abs_pow, one_pow] using hsq
  have hY_integrable : Integrable Y ν := by
    refine
      (integrable_const ((M : ℝ) ^ (2 * k)) :
        Integrable (fun _ : Fin M → X => (M : ℝ) ^ (2 * k)) ν).mono'
        hY_measurable.aestronglyMeasurable ?_
    filter_upwards [] with x
    simpa only [Real.norm_eq_abs] using hY_bound x
  have hi_integrable : Integrable (bad.indicator fun _ => B) ν :=
    (integrable_const B).indicator hbad
  have hsub_integrable : Integrable (fun x => Y x - f P) ν :=
    hY_integrable.sub (integrable_const (f P))
  have hR_integrable :
      Integrable (fun x => Y x - f P - c * z x) ν :=
    hsub_integrable.sub (hz_integrable.const_mul c)
  have hzmean : (∫ x, z x ∂ν) = 0 :=
    (count_moments μ hA hM).1
  have hzsecond : (∫ x, z x ^ 2 ∂ν) ≤ 1 / (4 * (M : ℝ)) :=
    (count_moments μ hA hM).2
  have hRmean :
      (∫ x, (Y x - f P - c * z x) ∂ν) =
        (∫ x, Y x ∂ν) - f P := by
    rw [integral_sub hsub_integrable (hz_integrable.const_mul c),
      integral_sub hY_integrable (integrable_const (f P)),
      integral_const_mul, hzmean]
    simp
  have hImean :
      (∫ x, bad.indicator (fun _ => B) x ∂ν) = ν.real bad * B := by
    rw [integral_indicator hbad, integral_const]
    change ((ν.restrict bad) univ).toReal * B = (ν bad).toReal * B
    simp
  have hbadprob :
      ν.real bad ≤ 2 * Real.exp (-2 * (M : ℝ) * γ ^ 2) :=
    count_hoeffding μ hA hM hγ
  have hpoint :
      ∀ x, |Y x - f P - c * z x| ≤
        L * z x ^ 2 + bad.indicator (fun _ => B) x := by
    intro x
    by_cases hx : x ∈ bad
    · rw [Set.indicator_of_mem hx]
      have hrough : |Y x - f P - c * z x| ≤ B := by
        calc
          |Y x - f P - c * z x| ≤ |Y x - f P| + |c * z x| :=
            abs_sub _ _
          _ ≤ (|Y x| + |f P|) + |c * z x| := by
            linarith [abs_sub (Y x) (f P)]
          _ = (|Y x| + |f P|) + |c| * |z x| := by
            rw [abs_mul]
          _ ≤ ((M : ℝ) ^ (2 * k) + |f P|) + |c| * 1 :=
            add_le_add
              (by linarith [hY_bound x])
              (mul_le_mul_of_nonneg_left (hz_bound x) (abs_nonneg c))
          _ = B := by
            dsimp [B]
            ring
      exact hrough.trans
        (le_add_of_nonneg_left (mul_nonneg hL (sq_nonneg (z x))))
    · have hsmall : |z x| < γ := lt_of_not_ge hx
      have hp : (count x A : ℝ) / M ∈ Icc ε (1 - ε) := by
        have habs : |(count x A : ℝ) / M - P| ≤ γ := hsmall.le
        obtain ⟨hlo, hhi⟩ := abs_le.mp habs
        constructor <;> linarith [hγ_left, hγ_right]
      rw [Set.indicator_of_notMem hx, add_zero]
      dsimp [Y, z]
      rw [entry_clip_eq_of_mem hδM hp]
      exact hf _ hp
  have htail_bound :
      (2 * Real.exp (-2 * (M : ℝ) * γ ^ 2)) * B ≤ Ctail / M := by
    calc
      (2 * Real.exp (-2 * (M : ℝ) * γ ^ 2)) * B =
          ((M : ℝ) ^ (2 * k) + (|f P| + |c|)) *
            (2 * Real.exp (-2 * (M : ℝ) * γ ^ 2)) := by
              dsimp [B]
              ring
      _ ≤ Ctail / M := htailM
  calc
    |(∫ x, Y x ∂ν) - f P| =
        |∫ x, (Y x - f P - c * z x) ∂ν| :=
      congrArg abs hRmean.symm
    _ ≤ ∫ x, |Y x - f P - c * z x| ∂ν := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := ν)
          (fun x => Y x - f P - c * z x))
    _ ≤ ∫ x, (L * z x ^ 2 + bad.indicator (fun _ => B) x) ∂ν :=
      integral_mono_ae hR_integrable.abs
        ((hz2_integrable.const_mul L).add hi_integrable)
        (Filter.Eventually.of_forall hpoint)
    _ = L * (∫ x, z x ^ 2 ∂ν) + ν.real bad * B := by
      rw [integral_add (hz2_integrable.const_mul L) hi_integrable,
        integral_const_mul, hImean]
    _ ≤ L * (1 / (4 * (M : ℝ))) +
        (2 * Real.exp (-2 * (M : ℝ) * γ ^ 2)) * B :=
      add_le_add
        (mul_le_mul_of_nonneg_left hzsecond hL)
        (mul_le_mul_of_nonneg_right hbadprob hB)
    _ ≤ L * (1 / (4 * (M : ℝ))) + Ctail / M := by
      linarith [htail_bound]
    _ = (L / 4 + Ctail) / M := by
      field_simp [ne_of_gt hM_pos] <;> ring

/-- One clipped entry: with `P ∈ (ε₀, 1 - ε₀)` and `M^{-k} ≤ δ_M ≤ ε₀` for large `M`, the plug-in
value of `1/F^{-1}` has bias `O(M⁻¹)` and noise `O_p(M^{-1/2})`. -/
public theorem clipped_entry_rates {d : ℕ} (hd : 1 ≤ d) {ε₀ : ℝ} (hε : ε₀ ∈ Ioo (0 : ℝ) (1 / 2))
    (k : ℕ) (δ : ℕ → ℝ) (hδ : ∀ᶠ M : ℕ in atTop, ((M : ℝ) ^ k)⁻¹ ≤ δ M ∧ δ M ≤ ε₀)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {A : Set X}
    (hA : MeasurableSet A) (hP : μ.real A ∈ Ioo ε₀ (1 - ε₀)) :
    (∃ C : ℝ, ∀ᶠ M : ℕ in atTop,
      |(∫ x : Fin M → X, (chiSqInv d (max (δ M) (min (count x A / M) (1 - δ M))))⁻¹
        ∂Measure.pi fun _ => μ) - (chiSqInv d (μ.real A))⁻¹| ≤ C / M) ∧
    (∀ η : ℝ, 0 < η → ∃ K : ℝ, ∀ᶠ M : ℕ in atTop, (Measure.pi fun _ : Fin M => μ).real
      {x | K / √M < |(chiSqInv d (max (δ M) (min (count x A / M) (1 - δ M))))⁻¹ -
        (chiSqInv d (μ.real A))⁻¹|} ≤ η) := by
  obtain ⟨c, L, hL, htaylor⟩ :=
    chiSqInv_inv_taylor (u := ε₀) (v := 1 - ε₀) (P := μ.real A)
      hd hε.1 (by linarith [hε.1]) hP
  have hδ_upper : ∀ᶠ M : ℕ in atTop, δ M ≤ ε₀ :=
    hδ.mono fun _ h => h.2
  have hbound : ∀ᶠ M : ℕ in atTop, ∀ p : ℝ,
      |(chiSqInv d (max (δ M) (min p (1 - δ M))))⁻¹| ≤
        (M : ℝ) ^ (2 * k) := by
    filter_upwards [hδ, eventually_ge_atTop 1] with M hδM hM
    intro p
    obtain ⟨hpos, hub⟩ :=
      clipped_inverse_polynomial_bound hd hε k M hM hδM.1 hδM.2 p
    simpa only [abs_of_pos hpos] using hub
  constructor
  · exact entry_bias_of_taylor μ hA hP δ hδ_upper k
      (fun p => (chiSqInv d p)⁻¹) hbound c L hL
      (fun p hp => (htaylor p hp).1)
  · exact entry_noise_of_lipschitz μ hA hP δ hδ_upper
      (fun p => (chiSqInv d p)⁻¹) L hL
      (fun p hp => (htaylor p hp).2)

end ChromatinGCI
