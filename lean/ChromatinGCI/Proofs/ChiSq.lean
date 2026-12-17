-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Polymer
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.MeasureTheory.Measure.Stieltjes

/-! # The `χ²_d` distribution function

For `d ≥ 1`, `chiSqCDF d` is continuous, vanishes on `(-∞, 0]`, is strictly increasing on
`[0, ∞)` and tends to `1`; hence every `p ∈ (0,1)` has exactly one positive quantile.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology

noncomputable section
namespace ChromatinGCI

/-- Finite products of standard normals and Lebesgue measure are mutually absolutely
continuous. -/
public theorem pi_gaussian_ac_volume : ∀ n : ℕ,
    (Measure.pi fun _ : Fin n => gaussianReal 0 1) ≪
        (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) ∧
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) ≪
        (Measure.pi fun _ : Fin n => gaussianReal 0 1)
  | 0 => by
    have h : (Measure.pi fun _ : Fin 0 => gaussianReal 0 1) =
        Measure.pi fun _ : Fin 0 => (volume : Measure ℝ) := by
      rw [Measure.pi_of_empty, Measure.pi_of_empty]
    rw [h]
    exact ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := pi_gaussian_ac_volume n
    have e1 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0
    have e2 := measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0
    have m := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm.measurableEmbedding
    rw [← (e1.symm _).map_eq, ← (e2.symm _).map_eq]
    have g1 : gaussianReal 0 1 ≪ (volume : Measure ℝ) :=
      gaussianReal_absolutelyContinuous 0 one_ne_zero
    have g2 : (volume : Measure ℝ) ≪ gaussianReal 0 1 :=
      gaussianReal_absolutelyContinuous' 0 one_ne_zero
    exact ⟨m.absolutelyContinuous_map (g1.prod h1), m.absolutelyContinuous_map (g2.prod h2)⟩

/-- The standard Gaussian on `ℝ^d` and Lebesgue measure are mutually absolutely continuous. -/
public theorem stdGaussian_ac_volume (d : ℕ) :
    stdGaussian (Space d) ≪ volume ∧ volume ≪ stdGaussian (Space d) := by
  rw [← map_pi_eq_stdGaussian (ι := Fin d), ← (PiLp.volume_preserving_toLp (Fin d)).map_eq]
  have m := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  obtain ⟨h1, h2⟩ := pi_gaussian_ac_volume d
  exact ⟨m.absolutelyContinuous_map h1, m.absolutelyContinuous_map h2⟩

/-- Spheres are null for the standard Gaussian when `d ≥ 1`. -/
public theorem stdGaussian_normSq_eq {d : ℕ} (hd : 1 ≤ d) (x : ℝ) :
    stdGaussian (Space d) {z | ‖z‖ ^ 2 = x} = 0 := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  apply (stdGaussian_ac_volume d).1
  apply measure_mono_null (t := Metric.sphere (0 : Space d) (Real.sqrt x))
  · intro z hz
    simp only [mem_ofPred_eq] at hz
    simp [← hz, Real.sqrt_sq (norm_nonneg z)]
  · exact Measure.addHaar_sphere (μ := volume) 0 _

/-- Nonempty open sets have positive standard Gaussian measure. -/
public theorem stdGaussian_pos_of_isOpen {d : ℕ} {U : Set (Space d)} (hU : IsOpen U)
    (hne : U.Nonempty) : 0 < stdGaussian (Space d) U := by
  have h := hU.measure_pos volume hne
  exact pos_iff_ne_zero.2 (fun h0 => h.ne' ((stdGaussian_ac_volume d).2 h0))

/-- **(L1)** `chiSqCDF d` is monotone. -/
public theorem chiSqCDF_monotone {d : ℕ} : Monotone (chiSqCDF d) := by
  intro x y hxy
  unfold chiSqCDF
  exact measureReal_mono (fun z hz => le_trans hz hxy)

public theorem chiSqCDF_nonneg {d : ℕ} (x : ℝ) : 0 ≤ chiSqCDF d x := measureReal_nonneg

public theorem chiSqCDF_le_one {d : ℕ} (x : ℝ) : chiSqCDF d x ≤ 1 := by
  unfold chiSqCDF
  exact measureReal_le_one

/-- `chiSqCDF d x = 0` for `x ≤ 0` when `d ≥ 1`. -/
public theorem chiSqCDF_eq_zero_of_nonpos {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : x ≤ 0) :
    chiSqCDF d x = 0 := by
  unfold chiSqCDF
  have hsub : {z : Space d | ‖z‖ ^ 2 ≤ x} ⊆ {z | ‖z‖ ^ 2 = 0} := by
    intro z hz
    simp only [mem_ofPred_eq] at hz ⊢
    nlinarith [sq_nonneg ‖z‖]
  simp [measureReal_def, measure_mono_null hsub (stdGaussian_normSq_eq hd 0)]

/-- `chiSqCDF d` is the CDF of the law of `‖Z‖²`. -/
public theorem chiSqCDF_eq_cdf (d : ℕ) :
    chiSqCDF d = cdf ((stdGaussian (Space d)).map fun z : Space d => ‖z‖ ^ 2) := by
  funext x
  rw [cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  rfl

public theorem chiSqCDF_tendsto_one (d : ℕ) : Tendsto (chiSqCDF d) atTop (𝓝 1) := by
  rw [chiSqCDF_eq_cdf]
  exact tendsto_cdf_atTop _

/-- `chiSqCDF d` is continuous for `d ≥ 1`. -/
public theorem chiSqCDF_continuous {d : ℕ} (hd : 1 ≤ d) : Continuous (chiSqCDF d) := by
  set ν := (stdGaussian (Space d)).map fun z : Space d => ‖z‖ ^ 2 with hν
  rw [chiSqCDF_eq_cdf, continuous_iff_continuousAt]
  intro x
  rw [(cdf ν).mono.continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  have hsing : ν {x} = 0 := by
    rw [hν, Measure.map_apply (by fun_prop) (measurableSet_singleton x)]
    exact stdGaussian_normSq_eq hd x
  have h2 := (cdf ν).measure_singleton x
  rw [measure_cdf, hsing] at h2
  have h3 : cdf ν x - Function.leftLim (cdf ν) x ≤ 0 := ENNReal.ofReal_eq_zero.1 h2.symm
  have h4 : Function.leftLim (cdf ν) x ≤ cdf ν x := (cdf ν).mono.leftLim_le le_rfl
  linarith

/-- Strict increase on `[0, ∞)` for `d ≥ 1`. -/
public theorem chiSqCDF_lt {d : ℕ} (hd : 1 ≤ d) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    chiSqCDF d x < chiSqCDF d y := by
  unfold chiSqCDF
  set U := {z : Space d | x < ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 < y} with hU
  have hc : Continuous fun z : Space d => ‖z‖ ^ 2 := by fun_prop
  have hUo : IsOpen U := by
    rw [hU, Set.setOf_and]
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hUne : U.Nonempty := by
    refine ⟨Real.sqrt ((x + y) / 2) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ), ?_⟩
    have hn : ‖Real.sqrt ((x + y) / 2) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ ^ 2
        = (x + y) / 2 := by
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
    simp only [hU, mem_ofPred_eq, hn]
    constructor <;> linarith
  have hpos := stdGaussian_pos_of_isOpen hUo hUne
  have hsub : {z : Space d | ‖z‖ ^ 2 ≤ x} ∪ U ⊆ {z | ‖z‖ ^ 2 ≤ y} := by
    rintro z (hz | hz)
    · exact le_trans hz hxy.le
    · exact hz.2.le
  have hdisj : Disjoint {z : Space d | ‖z‖ ^ 2 ≤ x} U := by
    rw [Set.disjoint_left]
    intro z hz hz'
    exact absurd hz (not_le.2 hz'.1)
  have hUpos : 0 < (stdGaussian (Space d)).real U := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  calc (stdGaussian (Space d)).real {z | ‖z‖ ^ 2 ≤ x}
      < (stdGaussian (Space d)).real {z | ‖z‖ ^ 2 ≤ x} + (stdGaussian (Space d)).real U := by
        linarith
    _ = (stdGaussian (Space d)).real ({z | ‖z‖ ^ 2 ≤ x} ∪ U) :=
        (measureReal_union hdisj hUo.measurableSet).symm
    _ ≤ _ := measureReal_mono hsub

public theorem chiSqCDF_strictMonoOn {d : ℕ} (hd : 1 ≤ d) :
    StrictMonoOn (chiSqCDF d) (Ici 0) :=
  fun _ hx _ _ hxy => chiSqCDF_lt hd hx hxy

/-- Injectivity on `[0, ∞)`. -/
public theorem chiSqCDF_injOn {d : ℕ} (hd : 1 ≤ d) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : chiSqCDF d x = chiSqCDF d y) : x = y :=
  (chiSqCDF_strictMonoOn hd).injOn (mem_Ici.2 hx) (mem_Ici.2 hy) h

/-- Monotone comparison: `F x ≤ F y → x ≤ y` on `[0,∞)` when `d ≥ 1`. -/
public theorem le_of_chiSqCDF_le {d : ℕ} (hd : 1 ≤ d) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : chiSqCDF d x ≤ chiSqCDF d y) : x ≤ y :=
  (chiSqCDF_strictMonoOn hd).le_iff_le (mem_Ici.2 hx) (mem_Ici.2 hy) |>.1 h

/-- **Statement `chiSq_quantile_existsUnique`.** -/
public theorem chiSq_quantile_existsUnique_proof {d : ℕ} (hd : 1 ≤ d) (p : ℝ)
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃! q : ℝ, 0 < q ∧ chiSqCDF d q = p := by
  obtain ⟨M, hM⟩ := ((chiSqCDF_tendsto_one d).eventually (lt_mem_nhds hp.2)).exists
  have hM0 : 0 ≤ M := by
    by_contra h
    push Not at h
    have := chiSqCDF_eq_zero_of_nonpos hd h.le
    linarith [hp.1]
  have hF0 : chiSqCDF d 0 = 0 := chiSqCDF_eq_zero_of_nonpos hd le_rfl
  obtain ⟨q, hq, hFq⟩ := intermediate_value_Icc hM0 (chiSqCDF_continuous hd).continuousOn
    ⟨by rw [hF0]; exact hp.1.le, hM.le⟩
  have hq0 : 0 < q := by
    rcases hq.1.lt_or_eq with h | h
    · exact h
    · rw [← h, hF0] at hFq
      linarith [hp.1]
  refine ⟨q, ⟨hq0, hFq⟩, fun q' hq' => ?_⟩
  exact chiSqCDF_injOn hd hq'.1.le hq0.le (hq'.2.trans hFq.symm)

end ChromatinGCI
