-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Main.Polar
public import ChromatinGCI.Main.WedgeShape

/-! # Theorem 2(3): the clique probability in three dimensions -/

open MeasureTheory ProbabilityTheory Set Filter Topology

noncomputable section
namespace ChromatinGCI

/-- The clique condition in terms of `r = ‖u‖`, `s = ‖v‖` and the cosine `z`. -/
def cliqueSet (a b : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | q.1 ≤ a ∧ q.2.1 ≤ b ∧
    (q.1 / a) ^ 2 + (q.2.1 / b) ^ 2 - 2 * (q.1 / a) * (q.2.1 / b) * q.2.2 ≤ 1}

theorem measurableSet_cliqueSet (a b : ℝ) : MeasurableSet (cliqueSet a b) := by
  have h : Measurable fun q : ℝ × ℝ × ℝ =>
      (q.1 / a) ^ 2 + (q.2.1 / b) ^ 2 - 2 * (q.1 / a) * (q.2.1 / b) * q.2.2 := by fun_prop
  exact (measurableSet_le measurable_fst measurable_const).inter
    ((measurableSet_le (measurable_fst.comp measurable_snd) measurable_const).inter
      (measurableSet_le h measurable_const))

theorem clique_norm_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : Space 3) :
    ‖a⁻¹ • u - b⁻¹ • v‖ ≤ 1 ↔ (‖u‖ / a) ^ 2 + (‖v‖ / b) ^ 2 -
      2 * (‖u‖ / a) * (‖v‖ / b) * (inner ℝ u v / (‖u‖ * ‖v‖)) ≤ 1 := by
  have h1 : ‖a⁻¹ • u - b⁻¹ • v‖ ^ 2 = (‖u‖ / a) ^ 2 + (‖v‖ / b) ^ 2 -
      2 * (‖u‖ / a) * (‖v‖ / b) * (inner ℝ u v / (‖u‖ * ‖v‖)) := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg (inv_nonneg.2 ha.le), Real.norm_of_nonneg (inv_nonneg.2 hb.le)]
    by_cases hu : ‖u‖ = 0
    · have : u = 0 := norm_eq_zero.1 hu
      subst this
      simp
      ring
    · by_cases hv : ‖v‖ = 0
      · have : v = 0 := norm_eq_zero.1 hv
        subst this
        simp
        ring
      · field_simp
        ring
  rw [← h1]
  constructor
  · intro h; nlinarith [norm_nonneg (a⁻¹ • u - b⁻¹ • v)]
  · intro h; nlinarith [norm_nonneg (a⁻¹ • u - b⁻¹ • v)]

/-- The integral `∫_{z₀}^1 e^{κz} dz`. -/
def capInt (κ z₀ : ℝ) : ℝ := ∫ z in z₀..1, Real.exp (κ * z)

theorem capInt_continuous : Continuous fun p : ℝ × ℝ => capInt p.1 p.2 := by
  have h : Continuous fun p : ℝ × ℝ => ∫ z in (1 : ℝ)..p.2, Real.exp (p.1 * z) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × ℝ) z => Real.exp (p.1 * z)) (by fun_prop) continuous_snd
  have e : (fun p : ℝ × ℝ => capInt p.1 p.2) = fun p => -∫ z in (1 : ℝ)..p.2, Real.exp (p.1 * z) := by
    funext p
    rw [capInt, intervalIntegral.integral_symm]
  rw [e]
  exact h.neg

theorem zMin_mem (a b r s : ℝ) : zMin a b r s ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem capInt_nonneg (κ : ℝ) {z₀ : ℝ} (h : z₀ ≤ 1) : 0 ≤ capInt κ z₀ :=
  intervalIntegral.integral_nonneg h fun z _ => (Real.exp_pos _).le

/-- For `z` in `(-1, 1)` the clique condition says `z ≥ z_min`. -/
theorem clique_cap {a b r s z : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : 0 < s)
    (hz : z ∈ Ioo (-1 : ℝ) 1) :
    (r / a) ^ 2 + (s / b) ^ 2 - 2 * (r / a) * (s / b) * z ≤ 1 ↔ zMin a b r s ≤ z := by
  have h0 : 0 < 2 * (r / a) * (s / b) := by positivity
  have h1 : (r / a) ^ 2 + (s / b) ^ 2 - 2 * (r / a) * (s / b) * z ≤ 1 ↔
      ((r / a) ^ 2 + (s / b) ^ 2 - 1) / (2 * (r / a) * (s / b)) ≤ z := by
    rw [div_le_iff₀ h0]
    constructor <;> intro h <;> linarith
  rw [h1, zMin]
  constructor
  · intro h
    exact max_le hz.1.le ((min_le_right _ _).trans h)
  · intro h
    have h2 := (le_max_right _ _).trans h
    rcases min_le_iff.1 h2 with h3 | h3
    · exact absurd h3 (not_le.2 hz.2)
    · exact h3

/-- The angular integral of the clique event. -/
theorem clique_angular {a b r s : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : r ∈ Ioc 0 a) (hs : s ∈ Ioc 0 b)
    (κ : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    ∫⁻ θ : Metric.sphere (0 : Space 3) 1, (cliqueSet a b).indicator (fun _ => (1 : ENNReal))
        (r, s, (θ : Space 3) 0) * ENNReal.ofReal (k * Real.exp (κ * (θ : Space 3) 0))
        ∂(volume : Measure (Space 3)).toSphere =
      ENNReal.ofReal (2 * Real.pi * k * capInt κ (zMin a b r s)) := by
  have hm : Measurable fun θ : Metric.sphere (0 : Space 3) 1 => (θ : Space 3) 0 :=
    measurable_sphere_coord
  have hg : Measurable fun z : ℝ => (cliqueSet a b).indicator (fun _ => (1 : ENNReal)) (r, s, z) *
      ENNReal.ofReal (k * Real.exp (κ * z)) := by
    refine Measurable.mul ?_ (by fun_prop)
    exact (measurable_const.indicator (measurableSet_cliqueSet a b)).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have e1 := (lintegral_map hg hm (μ := (volume : Measure (Space 3)).toSphere)).symm
  refine e1.trans ?_
  rw [sphere_coord_law (d := 3) (by norm_num), lintegral_withDensity_eq_lintegral_mul _
    (by fun_prop) hg]
  obtain ⟨hz1, hz2⟩ := zMin_mem a b r s
  have hexp : Continuous fun z : ℝ => 2 * Real.pi * k * Real.exp (κ * z) := by fun_prop
  have hpi := Real.pi_pos
  have e2 : ENNReal.ofReal (2 * Real.pi * k * capInt κ (zMin a b r s)) =
      ∫⁻ z in Ioc (zMin a b r s) 1, ENNReal.ofReal (2 * Real.pi * k * Real.exp (κ * z)) := by
    rw [capInt, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hz2]
    refine ofReal_integral_eq_lintegral_ofReal ?_ (.of_forall fun z => by positivity)
    exact (hexp.integrableOn_Icc (a := zMin a b r s) (b := 1)).mono_set Ioc_subset_Icc_self
  rw [e2, ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr_ae ?_
  have hne : ∀ᵐ z : ℝ, z ≠ zMin a b r s ∧ z ≠ 1 := by
    have h1 : ∀ᵐ z : ℝ, z ≠ zMin a b r s := by simp [ae_iff]
    have h2 : ∀ᵐ z : ℝ, z ≠ 1 := by simp [ae_iff]
    exact h1.and h2
  filter_upwards [hne] with z hz
  by_cases hzI : z ∈ Ioo (-1 : ℝ) 1
  · rw [indicator_of_mem hzI]
    simp only [Pi.mul_apply]
    have e3 : ENNReal.ofReal (sphereArea (3 - 1) * (1 - z ^ 2) ^ ((((3 : ℕ) : ℝ) - 3) / 2)) =
        ENNReal.ofReal (2 * Real.pi) := by
      rw [show (3 - 1 : ℕ) = 2 from rfl, sphereArea_two]; norm_num
    rw [e3]
    by_cases hc : zMin a b r s ≤ z
    · have hmem : (r, s, z) ∈ cliqueSet a b :=
        ⟨hr.2, hs.2, (clique_cap ha hb hr.1 hs.1 hzI).2 hc⟩
      have hmem2 : z ∈ Ioc (zMin a b r s) 1 := ⟨lt_of_le_of_ne hc (Ne.symm hz.1), hzI.2.le⟩
      rw [indicator_of_mem hmem, indicator_of_mem hmem2, one_mul,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · have hmem : (r, s, z) ∉ cliqueSet a b := fun h =>
        hc ((clique_cap ha hb hr.1 hs.1 hzI).1 h.2.2)
      have hmem2 : z ∉ Ioc (zMin a b r s) 1 := fun h => hc h.1.le
      rw [indicator_of_notMem hmem, indicator_of_notMem hmem2, zero_mul, mul_zero]
  · have hmem2 : z ∉ Ioc (zMin a b r s) 1 := fun h =>
      hzI ⟨lt_of_le_of_lt hz1 h.1, lt_of_le_of_ne h.2 hz.2⟩
    rw [indicator_of_notMem hzI, indicator_of_notMem hmem2]

/-- The integrand over the two radii. -/
def cliqueDens (a b ρ r s : ℝ) : ℝ :=
  2 * Real.pi * radialKernel 3 ρ r s * capInt (ρ * r * s / (1 - ρ ^ 2)) (zMin a b r s)

theorem cliqueDens_measurable (a b ρ : ℝ) :
    Measurable fun p : ℝ × ℝ => cliqueDens a b ρ p.1 p.2 := by
  have h1 : Measurable fun p : ℝ × ℝ => radialKernel 3 ρ p.1 p.2 := by
    unfold radialKernel; fun_prop
  have h2 : Measurable fun p : ℝ × ℝ => zMin a b p.1 p.2 := by unfold zMin; fun_prop
  have h3 : Measurable fun p : ℝ × ℝ => (ρ * p.1 * p.2 / (1 - ρ ^ 2), zMin a b p.1 p.2) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ => ρ * p.1 * p.2 / (1 - ρ ^ 2)).prodMk h2
  exact (h1.const_mul _).mul (capInt_continuous.measurable.comp h3)

theorem cliqueDens_nonneg {a b ρ r s : ℝ} (hρ : |ρ| < 1) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ cliqueDens a b ρ r s := by
  have h1 := radialKernel_nonneg (d := 3) hρ hr hs
  have h2 := capInt_nonneg (ρ * r * s / (1 - ρ ^ 2)) (zMin_mem a b r s).2
  have := Real.pi_pos
  unfold cliqueDens
  positivity

theorem clique_lintegral {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : |ρ| < 1) :
    ((stdGaussian (Space 3)).prod (stdGaussian (Space 3)))
      {p | ‖p.1‖ ≤ a ∧ ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ ≤ b ∧
        ‖a⁻¹ • p.1 - b⁻¹ • (ρ • p.1 + √(1 - ρ ^ 2) • p.2)‖ ≤ 1} =
      ∫⁻ r in Ioc 0 a, ∫⁻ s in Ioc 0 b, ENNReal.ofReal (cliqueDens a b ρ r s) := by
  have hSp : MeasurableSet {p : Space 3 × Space 3 | ‖p.1‖ ≤ a ∧ ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ ≤ b ∧
      ‖a⁻¹ • p.1 - b⁻¹ • (ρ • p.1 + √(1 - ρ ^ 2) • p.2)‖ ≤ 1} := by
    have h1 : Continuous fun p : Space 3 × Space 3 => ‖p.1‖ := by fun_prop
    have h2 : Continuous fun p : Space 3 × Space 3 => ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ := by fun_prop
    have h3 : Continuous fun p : Space 3 × Space 3 =>
      ‖a⁻¹ • p.1 - b⁻¹ • (ρ • p.1 + √(1 - ρ ^ 2) • p.2)‖ := by fun_prop
    exact (measurableSet_le h1.measurable measurable_const).inter
      ((measurableSet_le h2.measurable measurable_const).inter
        (measurableSet_le h3.measurable measurable_const))
  have h := lintegral_pair_polar (d := 3) hρ ((cliqueSet a b).indicator fun _ => 1)
    (measurable_const.indicator (measurableSet_cliqueSet a b))
  rw [← lintegral_indicator_one hSp]
  refine Eq.trans (lintegral_congr fun p => ?_) (h.trans ?_)
  · by_cases hp : ‖p.1‖ ≤ a ∧ ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ ≤ b ∧
        ‖a⁻¹ • p.1 - b⁻¹ • (ρ • p.1 + √(1 - ρ ^ 2) • p.2)‖ ≤ 1
    · rw [indicator_of_mem (by exact hp), indicator_of_mem (by
        exact ⟨hp.1, hp.2.1, (clique_norm_iff ha hb _ _).1 hp.2.2⟩)]
      rfl
    · rw [indicator_of_notMem (by exact hp), indicator_of_notMem (by
        exact fun h => hp ⟨h.1, h.2.1, (clique_norm_iff ha hb _ _).2 h.2.2⟩)]
  · rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ Ioc 0 a
    · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr.1), indicator_of_mem hr,
        ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun s => ?_
      by_cases hs : s ∈ Ioc 0 b
      · rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs.1), indicator_of_mem hs]
        exact clique_angular ha hb hr hs _ (radialKernel_nonneg hρ hr.1.le hs.1.le)
      · rw [indicator_of_notMem hs]
        by_cases hs1 : 0 < s
        · rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs1)]
          have hsb : ¬ s ≤ b := fun h => hs ⟨hs1, h⟩
          simp [indicator, cliqueSet, hsb]
        · rw [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs1)]
    · rw [indicator_of_notMem hr]
      by_cases hr1 : 0 < r
      · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr1)]
        have hra : ¬ r ≤ a := fun h => hr ⟨hr1, h⟩
        simp [indicator, cliqueSet, hra]
      · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr1)]

/-- The clique probability in `d = 3` as an integral over the two radii. -/
public theorem cliqueGauss_integral_proof {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : |ρ| < 1) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 ^ 2 * p.2 ^ 2 *
        Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * (1 - ρ ^ 2))) *
          ∫ z in zMin a b p.1 p.2..1, Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2) * z))
        (Ioc 0 a ×ˢ Ioc 0 b) ∧
      cliqueGauss 3 a b ρ = 1 / (Real.pi * (1 - ρ ^ 2) ^ (3 / 2 : ℝ)) *
        ∫ r in (0 : ℝ)..a, ∫ s in (0 : ℝ)..b, r ^ 2 * s ^ 2 *
          Real.exp (-(r ^ 2 + s ^ 2) / (2 * (1 - ρ ^ 2))) *
            ∫ z in zMin a b r s..1, Real.exp (ρ * r * s / (1 - ρ ^ 2) * z) := by
  have hw : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ |>.1, abs_lt.1 hρ |>.2]
  have hm := cliqueDens_measurable a b ρ
  have hin : Measurable fun r => ∫⁻ s in Ioc 0 b, ENNReal.ofReal (cliqueDens a b ρ r s) :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (Ioc 0 b))
      (f := fun p : ℝ × ℝ => ENNReal.ofReal (cliqueDens a b ρ p.1 p.2)) hm.ennreal_ofReal
  have hfin : ∫⁻ r in Ioc 0 a, ∫⁻ s in Ioc 0 b, ENNReal.ofReal (cliqueDens a b ρ r s) ≠ ⊤ := by
    rw [← clique_lintegral ha hb hρ]; exact measure_ne_top _ _
  have hinner : ∀ r ∈ Ioc 0 a, ∫ s in (0 : ℝ)..b, cliqueDens a b ρ r s =
      (∫⁻ s in Ioc 0 b, ENNReal.ofReal (cliqueDens a b ρ r s)).toReal := by
    intro r hr
    rw [intervalIntegral.integral_of_le hb.le, integral_eq_lintegral_of_nonneg_ae]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact cliqueDens_nonneg hρ hr.1.le hs.1.le
    · exact (hm.comp measurable_prodMk_left).aestronglyMeasurable
  have key : cliqueGauss 3 a b ρ = ∫ r in (0 : ℝ)..a, ∫ s in (0 : ℝ)..b, cliqueDens a b ρ r s := by
    rw [cliqueGauss, measureReal_def, clique_lintegral ha hb hρ,
      intervalIntegral.integral_of_le ha.le, setIntegral_congr_fun measurableSet_Ioc hinner,
      integral_toReal hin.aemeasurable (ae_lt_top hin hfin)]
  have hpow : (1 - ρ ^ 2) ^ (-((3 : ℕ) : ℝ) / 2) = ((1 - ρ ^ 2) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hw.le]; norm_num
  have hpos : 0 < (1 - ρ ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hw _
  have hpi := Real.pi_pos
  have e : ∀ r s, cliqueDens a b ρ r s = 1 / (Real.pi * (1 - ρ ^ 2) ^ (3 / 2 : ℝ)) *
      (r ^ 2 * s ^ 2 * Real.exp (-(r ^ 2 + s ^ 2) / (2 * (1 - ρ ^ 2))) *
          ∫ z in zMin a b r s..1, Real.exp (ρ * r * s / (1 - ρ ^ 2) * z)) := by
    intro r s
    rw [cliqueDens, capInt, radialKernel, sphereArea_three, hpow]
    field_simp
    norm_num
  have hI : IntegrableOn (fun p : ℝ × ℝ => cliqueDens a b ρ p.1 p.2) (Ioc 0 a ×ˢ Ioc 0 b) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
      exact lt_top_iff_ne_top.2 hfin
    · filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      exact cliqueDens_nonneg hρ hp.1.1.le hp.2.1.le
  refine ⟨?_, ?_⟩
  · have hc : Real.pi * (1 - ρ ^ 2) ^ (3 / 2 : ℝ) ≠ 0 := (mul_pos hpi hpos).ne'
    refine (hI.const_mul (Real.pi * (1 - ρ ^ 2) ^ (3 / 2 : ℝ))).congr
      (Filter.Eventually.of_forall fun p => ?_)
    change Real.pi * (1 - ρ ^ 2) ^ (3 / 2 : ℝ) * cliqueDens a b ρ p.1 p.2 = _
    rw [e, ← mul_assoc, mul_one_div_cancel hc, one_mul]
  rw [key]
  simp only [e, intervalIntegral.integral_const_mul]

/-- At `ρ = ±1` the clique event is `‖u‖ ≤ min(a, b, |a⁻¹ ∓ b⁻¹|⁻¹)`, where the last bound is
absent if `ρ = 1` and `a = b`. -/
public theorem cliqueGauss_boundary_proof {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    cliqueGauss d a b 1 = chiSqCDF d
        ((if a = b then a else min (min a b) |a⁻¹ - b⁻¹|⁻¹) ^ 2) ∧
      cliqueGauss d a b (-1) = chiSqCDF d ((min (min a b) |a⁻¹ + b⁻¹|⁻¹) ^ 2) := by
  have hia := inv_pos.2 ha
  have hib := inv_pos.2 hb
  have hscale : ∀ (c : ℝ) (u : Space d), c ≠ 0 → (‖c • u‖ ≤ 1 ↔ ‖u‖ ≤ |c|⁻¹) := by
    intro c u hc
    have hc' : 0 < |c| := abs_pos.2 hc
    rw [norm_smul, Real.norm_eq_abs, ← one_div, le_div_iff₀' hc']
  constructor
  · split_ifs with h
    · subst h
      rw [chiSqCDF_sq ha.le, ← prod_real_fst]
      unfold cliqueGauss
      congr 1
      ext p
      simp
    · have hne : a⁻¹ - b⁻¹ ≠ 0 := fun h0 => h (inv_injective (sub_eq_zero.1 h0))
      have hc : 0 < |a⁻¹ - b⁻¹|⁻¹ := inv_pos.2 (abs_pos.2 hne)
      rw [chiSqCDF_sq (le_min (le_min ha.le hb.le) hc.le), ← prod_real_fst]
      unfold cliqueGauss
      congr 1
      ext p
      simp only [mem_ofPred_eq, le_min_iff, one_pow, sub_self, Real.sqrt_zero, zero_smul, add_zero,
        one_smul, ← sub_smul, hscale _ _ hne]
      tauto
  · have hne : a⁻¹ + b⁻¹ ≠ 0 := by positivity
    have hc : 0 < |a⁻¹ + b⁻¹|⁻¹ := inv_pos.2 (abs_pos.2 hne)
    rw [chiSqCDF_sq (le_min (le_min ha.le hb.le) hc.le), ← prod_real_fst]
    unfold cliqueGauss
    congr 1
    ext p
    have e : a⁻¹ • p.1 - b⁻¹ • ((-1 : ℝ) • p.1 + √(1 - (-1) ^ 2) • p.2) = (a⁻¹ + b⁻¹) • p.1 := by
      simp [add_smul]
    have e2 : ‖(-1 : ℝ) • p.1 + √(1 - (-1) ^ 2) • p.2‖ = ‖p.1‖ := by simp
    simp only [mem_ofPred_eq, le_min_iff, e, e2, hscale _ _ hne]
    tauto

end ChromatinGCI
