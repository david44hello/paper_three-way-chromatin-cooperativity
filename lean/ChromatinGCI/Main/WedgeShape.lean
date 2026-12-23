-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Main.WedgeDeriv
public import ChromatinGCI.Proofs.ChiSq
public import Mathlib.MeasureTheory.Integral.Indicator

/-! # Theorem 2(3): symmetry, monotonicity and boundary values of the wedge probability -/

open MeasureTheory ProbabilityTheory Set Filter Topology

noncomputable section
namespace ChromatinGCI

/-- The event of the wedge probability. -/
def wedgeSet (d : ℕ) (a b ρ : ℝ) : Set (Space d × Space d) :=
  {p | ‖p.1‖ ≤ a ∧ ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ ≤ b}

theorem measurableSet_wedgeSet (d : ℕ) (a b ρ : ℝ) : MeasurableSet (wedgeSet d a b ρ) := by
  have h1 : Continuous fun p : Space d × Space d => ‖p.1‖ := by fun_prop
  have h2 : Continuous fun p : Space d × Space d => ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ := by fun_prop
  exact (measurableSet_le h1.measurable measurable_const).inter
    (measurableSet_le h2.measurable measurable_const)

/-- Events in the first component only. -/
public theorem prod_real_fst {d : ℕ} (S : Set (Space d)) :
    ((stdGaussian (Space d)).prod (stdGaussian (Space d))).real {p | p.1 ∈ S} =
      (stdGaussian (Space d)).real S := by
  have h : {p : Space d × Space d | p.1 ∈ S} = S ×ˢ univ := by ext p; simp
  rw [h, measureReal_def, Measure.prod_prod, measure_univ, mul_one, measureReal_def]

public theorem chiSqCDF_sq {d : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    chiSqCDF d (c ^ 2) = (stdGaussian (Space d)).real {z | ‖z‖ ≤ c} := by
  unfold chiSqCDF
  congr 1
  ext z
  simp only [mem_ofPred_eq]
  exact ⟨fun h => (sq_le_sq₀ (norm_nonneg z) hc).1 h, fun h => (sq_le_sq₀ (norm_nonneg z) hc).2 h⟩

public theorem min_chiSqCDF {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min (chiSqCDF d (a ^ 2)) (chiSqCDF d (b ^ 2)) =
      (stdGaussian (Space d)).real {z | ‖z‖ ≤ min a b} := by
  rw [← chiSqCDF_sq (le_min ha.le hb.le)]
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (chiSqCDF_monotone (by gcongr))]
  · rw [min_eq_right h, min_eq_right (chiSqCDF_monotone (by gcongr))]

/-- At `ρ = ±1` the wedge probability is the smaller of the two pair probabilities. -/
public theorem wedgeGauss_boundary_proof {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    wedgeGauss d a b 1 = min (chiSqCDF d (a ^ 2)) (chiSqCDF d (b ^ 2)) ∧
      wedgeGauss d a b (-1) = min (chiSqCDF d (a ^ 2)) (chiSqCDF d (b ^ 2)) := by
  rw [min_chiSqCDF ha hb, ← prod_real_fst]
  constructor <;>
  · unfold wedgeGauss
    congr 1
    ext p
    simp [le_min_iff]

theorem measurePreserving_negFst (d : ℕ) :
    MeasurePreserving (fun p : Space d × Space d => (-p.1, p.2))
      ((stdGaussian (Space d)).prod (stdGaussian (Space d)))
      ((stdGaussian (Space d)).prod (stdGaussian (Space d))) := by
  have h : MeasurePreserving (fun x : Space d => -x) (stdGaussian (Space d))
      (stdGaussian (Space d)) :=
    ⟨measurable_neg, stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := Space d))⟩
  exact h.prod (MeasurePreserving.id _)

public theorem wedgeGauss_even (d : ℕ) (a b ρ : ℝ) : wedgeGauss d a b (-ρ) = wedgeGauss d a b ρ := by
  have h := (measurePreserving_negFst d).measure_preimage
    (measurableSet_wedgeSet d a b ρ).nullMeasurableSet
  change (((stdGaussian (Space d)).prod (stdGaussian (Space d))) (wedgeSet d a b (-ρ))).toReal =
    (((stdGaussian (Space d)).prod (stdGaussian (Space d))) (wedgeSet d a b ρ)).toReal
  rw [← h]
  congr 2
  ext p
  simp [wedgeSet]

/-- The boundary of the second event is a null set. -/
theorem wedge_boundary_null {d : ℕ} (hd : 1 ≤ d) (b : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ((stdGaussian (Space d)).prod (stdGaussian (Space d)))
      {p | ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ = b} = 0 := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hc : Continuous fun p : Space d × Space d => ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ := by fun_prop
  have hm : MeasurableSet {p : Space d × Space d | ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ = b} :=
    measurableSet_eq_fun hc.measurable measurable_const
  have hw : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  rcases hw.eq_or_lt with h0 | hpos
  · have hsq : ρ ^ 2 = 1 := by linarith
    have hρa : |ρ| = 1 := by
      have : |ρ| ^ 2 = 1 := by rw [sq_abs, hsq]
      nlinarith [abs_nonneg ρ]
    have hset : {p : Space d × Space d | ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ = b} =
        Metric.sphere (0 : Space d) b ×ˢ univ := by
      ext p
      simp [← h0, norm_smul, hρa]
    rw [hset, Measure.prod_prod, (stdGaussian_ac_volume d).1 (Measure.addHaar_sphere volume 0 b),
      zero_mul]
  · rw [Measure.measure_prod_null hm]
    refine .of_forall fun u => ?_
    have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 hpos
    refine (stdGaussian_ac_volume d).1 (measure_mono_null (t := Metric.sphere
      (-((√(1 - ρ ^ 2))⁻¹ * ρ) • u) (b / √(1 - ρ ^ 2))) (fun y hy => ?_)
        (Measure.addHaar_sphere volume _ _))
    have hy' : ‖ρ • u + √(1 - ρ ^ 2) • y‖ = b := hy
    have e : y - -((√(1 - ρ ^ 2))⁻¹ * ρ) • u =
        (√(1 - ρ ^ 2))⁻¹ • (ρ • u + √(1 - ρ ^ 2) • y) := by
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, neg_smul,
        sub_neg_eq_add, add_comm]
    rw [mem_sphere_iff_norm, e, norm_smul, hy', Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
    field_simp

public theorem wedgeGauss_continuousOn {d : ℕ} (hd : 1 ≤ d) (a b : ℝ) :
    ContinuousOn (wedgeGauss d a b) (Icc (-1 : ℝ) 1) := by
  intro ρ hρ
  have h : Tendsto (fun ρ' => ((stdGaussian (Space d)).prod (stdGaussian (Space d)))
      (wedgeSet d a b ρ')) (𝓝[Icc (-1 : ℝ) 1] ρ)
      (𝓝 (((stdGaussian (Space d)).prod (stdGaussian (Space d))) (wedgeSet d a b ρ))) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _
      (measurableSet_wedgeSet d a b ρ) (fun ρ' => measurableSet_wedgeSet d a b ρ') ?_
    have hnull := wedge_boundary_null hd b hρ
    have hae : ∀ᵐ p ∂((stdGaussian (Space d)).prod (stdGaussian (Space d))),
        ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ ≠ b := by
      rw [ae_iff]; simpa using hnull
    filter_upwards [hae] with p hp
    have hcp : Continuous fun ρ' : ℝ => ‖ρ' • p.1 + √(1 - ρ' ^ 2) • p.2‖ := by fun_prop
    have hev : ∀ᶠ ρ' in 𝓝 ρ, (‖ρ' • p.1 + √(1 - ρ' ^ 2) • p.2‖ ≤ b ↔
        ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ ≤ b) := by
      rcases lt_or_gt_of_ne hp with h1 | h1
      · filter_upwards [hcp.continuousAt.eventually_lt continuousAt_const h1] with ρ' h2
        exact ⟨fun _ => h1.le, fun _ => h2.le⟩
      · filter_upwards [continuousAt_const.eventually_lt hcp.continuousAt h1] with ρ' h2
        exact ⟨fun h3 => absurd h3 (not_le.2 h2), fun h3 => absurd h3 (not_le.2 h1)⟩
    filter_upwards [nhdsWithin_le_nhds hev] with ρ' h2
    simp only [wedgeSet, mem_ofPred_eq, h2]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

theorem radialKernel_pos {d : ℕ} (hd : 1 ≤ d) {a b τ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hτ : |τ| < 1) : 0 < radialKernel d τ a b := by
  have hw : 0 < 1 - τ ^ 2 := by nlinarith [abs_lt.1 hτ |>.1, abs_lt.1 hτ |>.2]
  have hA := sphereArea_pos hd
  unfold radialKernel
  positivity

theorem deriv_value_pos {d : ℕ} [NeZero d] {a b τ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    0 < radialKernel d τ a b * sphereMoment d 1 (τ * a * b / (1 - τ ^ 2)) := by
  have hw : 0 < 1 - τ ^ 2 := by nlinarith [hτ.1, hτ.2]
  have h0 := hτ.1
  exact mul_pos (radialKernel_pos (NeZero.pos d) ha hb (abs_lt.2 ⟨by linarith, hτ.2⟩))
    (sphereMoment_one_pos (by positivity))

public theorem wedgeGauss_strictMonoOn {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (wedgeGauss d a b) (Icc (0 : ℝ) 1) := by
  haveI : NeZero d := ⟨by omega⟩
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    ((wedgeGauss_continuousOn hd a b).mono (Icc_subset_Icc_left (by norm_num))) fun τ hτ => ?_
  rw [interior_Icc] at hτ
  have h0 := hτ.1
  rw [(wedgeGauss_hasDerivAt (d := d) ha hb (abs_lt.2 ⟨by linarith, hτ.2⟩)).deriv]
  exact deriv_value_pos ha hb hτ

/-- `d = 1`. -/
public theorem wedgeGauss_deriv_one_proof {a b τ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (wedgeGauss 1 a b) (2 / (Real.pi * √(1 - τ ^ 2)) *
        Real.exp (-(a ^ 2 + b ^ 2) / (2 * (1 - τ ^ 2))) * Real.sinh (τ * a * b / (1 - τ ^ 2))) τ ∧
      0 < 2 / (Real.pi * √(1 - τ ^ 2)) *
        Real.exp (-(a ^ 2 + b ^ 2) / (2 * (1 - τ ^ 2))) * Real.sinh (τ * a * b / (1 - τ ^ 2)) := by
  have hw : 0 < 1 - τ ^ 2 := by nlinarith [hτ.1, hτ.2]
  have h0 := hτ.1
  have hs : (1 - τ ^ 2) ^ (-((1 : ℕ) : ℝ) / 2) = (√(1 - τ ^ 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hw.le]; norm_num
  have hs0 : 0 < √(1 - τ ^ 2) := Real.sqrt_pos.2 hw
  have e : radialKernel 1 τ a b * sphereMoment 1 1 (τ * a * b / (1 - τ ^ 2)) =
      2 / (Real.pi * √(1 - τ ^ 2)) * Real.exp (-(a ^ 2 + b ^ 2) / (2 * (1 - τ ^ 2))) *
        Real.sinh (τ * a * b / (1 - τ ^ 2)) := by
    rw [sphereMoment_one_dim, radialKernel, hs, sphereArea_one]
    have := Real.pi_pos
    field_simp
    simp
  rw [← e]
  exact ⟨wedgeGauss_hasDerivAt ha hb (abs_lt.2 ⟨by linarith, hτ.2⟩), deriv_value_pos ha hb hτ⟩

/-- `d ≥ 2`. -/
public theorem wedgeGauss_deriv_proof {d : ℕ} (hd : 2 ≤ d) {a b τ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (wedgeGauss d a b)
        (2 * a ^ (d - 1) * b ^ (d - 1) * sphereArea d * sphereArea (d - 1) /
          ((2 * Real.pi) ^ d * (1 - τ ^ 2) ^ ((d : ℝ) / 2)) *
          Real.exp (-(a ^ 2 + b ^ 2) / (2 * (1 - τ ^ 2))) *
          ∫ z in (0 : ℝ)..1, z * Real.sinh (τ * a * b / (1 - τ ^ 2) * z) *
            (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2)) τ ∧
      0 < 2 * a ^ (d - 1) * b ^ (d - 1) * sphereArea d * sphereArea (d - 1) /
          ((2 * Real.pi) ^ d * (1 - τ ^ 2) ^ ((d : ℝ) / 2)) *
          Real.exp (-(a ^ 2 + b ^ 2) / (2 * (1 - τ ^ 2))) *
          ∫ z in (0 : ℝ)..1, z * Real.sinh (τ * a * b / (1 - τ ^ 2) * z) *
            (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2) := by
  haveI : NeZero d := ⟨by omega⟩
  have hw : 0 < 1 - τ ^ 2 := by nlinarith [hτ.1, hτ.2]
  have h0 := hτ.1
  have e : radialKernel d τ a b * sphereMoment d 1 (τ * a * b / (1 - τ ^ 2)) =
      2 * a ^ (d - 1) * b ^ (d - 1) * sphereArea d * sphereArea (d - 1) /
          ((2 * Real.pi) ^ d * (1 - τ ^ 2) ^ ((d : ℝ) / 2)) *
          Real.exp (-(a ^ 2 + b ^ 2) / (2 * (1 - τ ^ 2))) *
          ∫ z in (0 : ℝ)..1, z * Real.sinh (τ * a * b / (1 - τ ^ 2) * z) *
            (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2) := by
    rw [sphereMoment_one_eq hd, radialKernel, neg_div, Real.rpow_neg hw.le]
    have := Real.pi_pos
    have h2 : 0 < (1 - τ ^ 2) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hw _
    field_simp
  rw [← e]
  exact ⟨wedgeGauss_hasDerivAt ha hb (abs_lt.2 ⟨by linarith, hτ.2⟩), deriv_value_pos ha hb hτ⟩

/-- The wedge probability is even in `ρ ∈ [-1, 1]` and strictly increasing in `|ρ|`. -/
public theorem wedgeGauss_monotone_proof {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ ρ ∈ Icc (-1 : ℝ) 1, wedgeGauss d a b (-ρ) = wedgeGauss d a b ρ) ∧
      StrictMonoOn (wedgeGauss d a b) (Icc (0 : ℝ) 1) :=
  ⟨fun ρ _ => wedgeGauss_even d a b ρ, wedgeGauss_strictMonoOn hd ha hb⟩

/-- At fixed pair probabilities, `𝒬^{Gauss}` increases strictly as `ρ ≤ 0` decreases to `-1`. -/
public theorem wedgeGauss_coop_proof {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictAntiOn (fun ρ => wedgeGauss d a b ρ / (chiSqCDF d (a ^ 2) * chiSqCDF d (b ^ 2)))
        (Icc (-1 : ℝ) 0) ∧
      Tendsto (fun ρ => wedgeGauss d a b ρ / (chiSqCDF d (a ^ 2) * chiSqCDF d (b ^ 2)))
        (𝓝[>] (-1)) (𝓝 (min (chiSqCDF d (a ^ 2)) (chiSqCDF d (b ^ 2)) /
          (chiSqCDF d (a ^ 2) * chiSqCDF d (b ^ 2)))) := by
  have hF : ∀ c : ℝ, 0 < c → 0 < chiSqCDF d (c ^ 2) := by
    intro c hc
    have h := chiSqCDF_lt hd le_rfl (show (0 : ℝ) < c ^ 2 by positivity)
    rwa [chiSqCDF_eq_zero_of_nonpos hd le_rfl] at h
  have hpos : 0 < chiSqCDF d (a ^ 2) * chiSqCDF d (b ^ 2) := mul_pos (hF a ha) (hF b hb)
  constructor
  · intro x hx y hy hxy
    have h := wedgeGauss_strictMonoOn hd ha hb
      (show -y ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hy.2], by linarith [hy.1]⟩)
      (show -x ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (by linarith : -y < -x)
    rw [wedgeGauss_even, wedgeGauss_even] at h
    exact div_lt_div_of_pos_right h hpos
  · rw [← (wedgeGauss_boundary_proof (d := d) ha hb).2]
    have h := (wedgeGauss_continuousOn hd a b) (-1) ⟨le_rfl, by norm_num⟩
    have h2 : Tendsto (wedgeGauss d a b) (𝓝[>] (-1)) (𝓝 (wedgeGauss d a b (-1))) :=
      h.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT (by norm_num)))
    exact h2.div_const _

end ChromatinGCI
