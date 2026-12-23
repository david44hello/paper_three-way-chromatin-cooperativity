-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Proofs.ChiSq
public import ChromatinGCI.Main.PolarA
public import ChromatinGCI.Main.Polar
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Distributions.Gamma

/-! # The `χ²` distribution function and its quantile -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace ChromatinGCI

/-- For `d ≥ 1` and `p ∈ (0,1)`, `F_{χ²_d}^{-1}(p)` is the only positive solution of `F(q) = p`. -/
public theorem chiSq_quantile_spec {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    0 < chiSqInv d p ∧ chiSqCDF d (chiSqInv d p) = p ∧
      ∀ q : ℝ, 0 < q → chiSqCDF d q = p → q = chiSqInv d p := by
  obtain ⟨q, hq, huniq⟩ := chiSq_quantile_existsUnique_proof hd p hp
  have hqmem : q ∈ {r : ℝ | 0 ≤ r ∧ p ≤ chiSqCDF d r} :=
    ⟨hq.1.le, hq.2.ge⟩
  have hlower :
      ∀ r ∈ {r : ℝ | 0 ≤ r ∧ p ≤ chiSqCDF d r}, q ≤ r := by
    intro r hr
    exact le_of_chiSqCDF_le hd hq.1.le hr.1 (hq.2.le.trans hr.2)
  have hinv : chiSqInv d p = q := by
    change sInf {r : ℝ | 0 ≤ r ∧ p ≤ chiSqCDF d r} = q
    apply le_antisymm
    · exact csInf_le ⟨q, fun r hr => hlower r hr⟩ hqmem
    · exact le_csInf ⟨q, hqmem⟩ hlower
  rw [hinv]
  exact ⟨hq.1, hq.2, fun r hr heq => huniq r ⟨hr, heq⟩⟩

/-- A continuous positive local right inverse agrees locally with the quantile. -/
private theorem chiSqInv_eventuallyEq_of_localInverse {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ}
    (hg : ContinuousAt g p) (hgpos : 0 < g p)
    (hright : ∀ᶠ r in 𝓝 p, chiSqCDF d (g r) = r) :
    chiSqInv d =ᶠ[𝓝 p] g := by
  have hpos : ∀ᶠ r in 𝓝 p, 0 < g r :=
    hg.eventually (isOpen_Ioi.mem_nhds hgpos)
  filter_upwards [isOpen_Ioo.mem_nhds hp, hpos, hright] with r hr hgr hFr
  exact ((chiSq_quantile_spec hd hr).2.2 (g r) hgr hFr).symm

public theorem chiSqPDF_pos {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) : 0 < chiSqPDF d x := by
  have hdpos : (0 : ℝ) < d := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hshape : 0 < (d : ℝ) / 2 := div_pos hdpos (by norm_num)
  have hden :
      0 < (2 : ℝ) ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.Gamma_pos_of_pos hshape)
  unfold chiSqPDF
  exact div_pos
    (mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)) hden

/-- The radial density of the standard Gaussian law in the variable `t = r²`. -/
private theorem radial_density {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    r ^ (d - 1) * gaussDensity d r * sphereArea d = |2 * r| * chiSqPDF d (r ^ 2) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hG := Real.Gamma_pos_of_pos (show (0 : ℝ) < (d : ℝ) / 2 by positivity)
  have h1 : (r ^ 2) ^ ((d : ℝ) / 2 - 1) = r ^ (d - 1) / r := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r (d - 1),
      Nat.cast_sub hd, ← Real.rpow_sub_one hr.ne']
    congr 1
    push_cast
    ring
  have h2 : (2 * Real.pi) ^ (-(d : ℝ) / 2) =
      (2 ^ ((d : ℝ) / 2) * Real.pi ^ ((d : ℝ) / 2))⁻¹ := by
    rw [← Real.mul_rpow (by norm_num) Real.pi_pos.le, neg_div, Real.rpow_neg (by positivity)]
  rw [abs_of_pos (by positivity), sphereArea_eq hd, gaussDensity, chiSqPDF, h1, h2]
  have h3 : (0 : ℝ) < 2 ^ ((d : ℝ) / 2) := by positivity
  have h4 : (0 : ℝ) < Real.pi ^ ((d : ℝ) / 2) := by positivity
  generalize (2 : ℝ) ^ ((d : ℝ) / 2) = c at h3 ⊢
  generalize Real.pi ^ ((d : ℝ) / 2) = e at h4 ⊢
  generalize Real.Gamma ((d : ℝ) / 2) = g at hG ⊢
  generalize r ^ (d - 1) = q
  generalize Real.exp (-r ^ 2 / 2) = w
  field_simp

private theorem image_sq {x : ℝ} (hx : 0 ≤ x) :
    (fun r : ℝ => r ^ 2) '' Ioc 0 (Real.sqrt x) = Ioc 0 x := by
  ext t
  constructor
  · rintro ⟨r, ⟨hr, hrx⟩, rfl⟩
    exact ⟨by positivity, (Real.le_sqrt hr.le hx).1 hrx⟩
  · rintro ⟨ht, htx⟩
    exact ⟨Real.sqrt t, ⟨Real.sqrt_pos.2 ht, Real.sqrt_le_sqrt htx⟩, Real.sq_sqrt ht.le⟩

private theorem measurable_chiSqPDF (d : ℕ) : Measurable (chiSqPDF d) := by
  unfold chiSqPDF
  fun_prop

private theorem stdGaussian_ball_eq {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    stdGaussian (Space d) {z | ‖z‖ ^ 2 ≤ x} =
      ∫⁻ t in Ioc 0 x, ENNReal.ofReal (chiSqPDF d t) := by
  haveI : NeZero d := ⟨by omega⟩
  have hset : MeasurableSet {z : Space d | ‖z‖ ^ 2 ≤ x} :=
    (isClosed_le (continuous_norm.pow 2) continuous_const).measurableSet
  have hc : Continuous fun y : Space d => gaussDensity d ‖y‖ :=
    (gaussDensity_continuous d).comp continuous_norm
  have hind : Measurable ({z : Space d | ‖z‖ ^ 2 ≤ x}.indicator (1 : Space d → ENNReal)) :=
    measurable_one.indicator hset
  have hinj : InjOn (fun r : ℝ => r ^ 2) (Ioc 0 (Real.sqrt x)) := fun r hr s hs h =>
    (sq_eq_sq₀ hr.1.le hs.1.le).1 h
  have hder : ∀ r ∈ Ioc 0 (Real.sqrt x),
      HasDerivWithinAt (fun r : ℝ => r ^ 2) (2 * r) (Ioc 0 (Real.sqrt x)) r := fun r _ => by
    simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt
  rw [← image_sq hx, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc hder hinj,
    ← lintegral_indicator_one hset, lintegral_stdGaussian _ hind]
  refine (lintegral_polar (fun y => ENNReal.ofReal (gaussDensity d ‖y‖) *
    {z : Space d | ‖z‖ ^ 2 ≤ x}.indicator (1 : Space d → ENNReal) y)
    (hc.measurable.ennreal_ofReal.mul hind)).trans ?_
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun r => ?_
  by_cases hr : 0 < r
  · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr)]
    by_cases hrx : r ≤ Real.sqrt x
    · have hrx2 : r ^ 2 ≤ x := (Real.le_sqrt hr.le hx).1 hrx
      rw [indicator_of_mem (show r ∈ Ioc 0 (Real.sqrt x) from ⟨hr, hrx⟩)]
      have h1 : ∀ θ : Metric.sphere (0 : Space d) 1,
          ENNReal.ofReal (gaussDensity d ‖r • (θ : Space d)‖) *
            {z : Space d | ‖z‖ ^ 2 ≤ x}.indicator (1 : Space d → ENNReal) (r • (θ : Space d)) =
          ENNReal.ofReal (gaussDensity d r) := fun θ => by
        have hn := norm_smul_sphere hr θ
        rw [indicator_of_mem (by rw [mem_ofPred_eq, hn]; exact hrx2), hn, Pi.one_apply, mul_one]
      rw [lintegral_congr h1, lintegral_const, ← ofReal_measureReal (measure_ne_top _ _),
        ← ENNReal.ofReal_mul (gaussDensity_pos d r).le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (abs_nonneg _), ← radial_density hd hr, mul_assoc]
      rfl
    · have hrx2 : ¬ r ^ 2 ≤ x := fun h => hrx ((Real.le_sqrt hr.le hx).2 h)
      rw [indicator_of_notMem (show r ∉ Ioc 0 (Real.sqrt x) from fun h => hrx h.2)]
      have h1 : ∀ θ : Metric.sphere (0 : Space d) 1,
          ENNReal.ofReal (gaussDensity d ‖r • (θ : Space d)‖) *
            {z : Space d | ‖z‖ ^ 2 ≤ x}.indicator (1 : Space d → ENNReal) (r • (θ : Space d)) =
          0 := fun θ => by
        have hn := norm_smul_sphere hr θ
        rw [indicator_of_notMem (by rw [mem_ofPred_eq, hn]; exact hrx2), mul_zero]
      rw [lintegral_congr h1, lintegral_zero, mul_zero]
  · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr),
      indicator_of_notMem (show r ∉ Ioc 0 (Real.sqrt x) from fun h => hr h.1)]

/-- `F_{χ²_d}` is the integral of the density `f_{χ²_d}`. -/
public theorem chiSqCDF_eq_integral {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (chiSqPDF d) volume 0 x ∧ chiSqCDF d x = ∫ t in (0 : ℝ)..x, chiSqPDF d t := by
  have key := stdGaussian_ball_eq hd hx
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 x)] chiSqPDF d :=
    (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht => (chiSqPDF_pos hd ht.1).le)
  have hm : AEStronglyMeasurable (chiSqPDF d) (volume.restrict (Ioc 0 x)) :=
    (measurable_chiSqPDF d).aestronglyMeasurable
  have hint : IntegrableOn (chiSqPDF d) (Ioc 0 x) := by
    refine ⟨hm, (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩
    rw [← key]
    exact measure_lt_top _ _
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hx).2 hint, ?_⟩
  rw [intervalIntegral.integral_of_le hx, integral_eq_lintegral_of_nonneg_ae hnn hm, ← key,
    chiSqCDF, measureReal_def]

/-- The density is smooth away from the origin on the positive half-line. -/
private theorem chiSqPDF_contDiffAt {d : ℕ} {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ (chiSqPDF d) x := by
  unfold chiSqPDF
  have hpow :
      ContDiffAt ℝ ∞ (fun t : ℝ => t ^ ((d : ℝ) / 2 - 1)) x := by
    first
    | exact Real.contDiffAt_rpow_const (ne_of_gt hx)
    | exact Real.contDiffAt_rpow_const (Or.inl (ne_of_gt hx))
    | fun_prop (disch := positivity)
  have hexp :
      ContDiffAt ℝ ∞ (fun t : ℝ => Real.exp (-t / 2)) x := by
    fun_prop
  exact (hpow.mul hexp).div_const _

private theorem chiSqPDF_contDiffOn (d : ℕ) :
    ContDiffOn ℝ ∞ (chiSqPDF d) (Ioi (0 : ℝ)) := by
  intro x hx
  exact (chiSqPDF_contDiffAt (d := d) hx).contDiffWithinAt

public theorem chiSqCDF_hasDerivAt {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (chiSqCDF d) (chiSqPDF d x) x := by
  have hcont : ContinuousAt (chiSqPDF d) x :=
    (chiSqPDF_contDiffAt (d := d) hx).continuousAt
  have hmeas : AEStronglyMeasurable (chiSqPDF d) volume := by
    have hm : Measurable (chiSqPDF d) := by
      unfold chiSqPDF
      fun_prop
    exact hm.aestronglyMeasurable
  have hmeasAt : StronglyMeasurableAtFilter (chiSqPDF d) (𝓝 x) := by
    first
    | exact hmeas.stronglyMeasurableAtFilter
    | exact hmeas.stronglyMeasurableAtFilter (𝓝 x)
    | exact ⟨univ, Filter.univ_mem, by simpa using hmeas⟩
  have hderiv :
      HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..y, chiSqPDF d t)
        (chiSqPDF d x) x := by
    exact intervalIntegral.integral_hasDerivAt_right
      (chiSqCDF_eq_integral hd hx.le).1 hmeasAt hcont
  apply hderiv.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
  first
  | exact (chiSqCDF_eq_integral hd hy.le).2
  | exact (chiSqCDF_eq_integral hd hy.le).2.symm

/-- Smoothness of the CDF follows from smoothness of its density. -/
private theorem chiSqCDF_contDiffOn {d : ℕ} (hd : 1 ≤ d) :
    ContDiffOn ℝ ∞ (chiSqCDF d) (Ioi (0 : ℝ)) := by
  have hUD : UniqueDiffOn ℝ (Ioi (0 : ℝ)) := uniqueDiffOn_Ioi 0
  have hiter : ∀ m : ℕ,
      EqOn
        (iteratedDerivWithin (m + 1) (chiSqCDF d) (Ioi (0 : ℝ)))
        (iteratedDerivWithin m (chiSqPDF d) (Ioi (0 : ℝ)))
        (Ioi (0 : ℝ)) := by
    intro m
    induction m with
    | zero =>
        intro x hx
        simpa only [iteratedDerivWithin_succ, iteratedDerivWithin_zero] using
          (chiSqCDF_hasDerivAt hd hx).hasDerivWithinAt.derivWithin (hUD x hx)
    | succ m ihm =>
        intro x hx
        have hpoint :
            iteratedDerivWithin (m + 1) (chiSqCDF d) (Ioi (0 : ℝ)) x =
              iteratedDerivWithin m (chiSqPDF d) (Ioi (0 : ℝ)) x := by
          first
          | exact ihm hx
          | exact ihm x hx
        have hc :
            derivWithin
                (iteratedDerivWithin (m + 1) (chiSqCDF d) (Ioi (0 : ℝ)))
                (Ioi (0 : ℝ)) x =
              derivWithin
                (iteratedDerivWithin m (chiSqPDF d) (Ioi (0 : ℝ)))
                (Ioi (0 : ℝ)) x :=
          derivWithin_congr ihm hpoint
        simpa only [iteratedDerivWithin_succ] using hc
  apply contDiffOn_of_differentiableOn_deriv (n := ⊤)
  intro m hm
  cases m with
  | zero =>
      have hdiff : DifferentiableOn ℝ (chiSqCDF d) (Ioi (0 : ℝ)) := by
        intro x hx
        exact (chiSqCDF_hasDerivAt hd hx).differentiableAt.differentiableWithinAt
      simpa only [iteratedDerivWithin_zero] using hdiff
  | succ m =>
      have hdiff :
          DifferentiableOn ℝ
            (iteratedDerivWithin m (chiSqPDF d) (Ioi (0 : ℝ)))
            (Ioi (0 : ℝ)) := by
        apply (chiSqPDF_contDiffOn d).differentiableOn_iteratedDerivWithin
        all_goals
          first
          | exact hUD
          | exact hm
          | exact_mod_cast (show (m : ℕ∞) < ⊤ by simp)
          | exact_mod_cast (show (m + 1 : ℕ∞) ≤ ⊤ from le_top)
      first
      | exact hdiff.congr (hiter m)
      | exact hdiff.congr (hiter m).symm

/-- The quantile function is smooth on `(0,1)`. -/
public theorem chiSqInv_contDiffOn {d : ℕ} (hd : 1 ≤ d) :
    ContDiffOn ℝ ∞ (chiSqInv d) (Ioo (0 : ℝ) 1) := by
  intro p hp
  have hspec := chiSq_quantile_spec hd hp
  have hC : ContDiffAt ℝ ∞ (chiSqCDF d) (chiSqInv d p) :=
    (chiSqCDF_contDiffOn hd _ hspec.1).contDiffAt
      (isOpen_Ioi.mem_nhds hspec.1)
  have hD := chiSqCDF_hasDerivAt hd hspec.1
  have hstrict := hC.hasStrictDerivAt' hD (by simp)
  have hne : chiSqPDF d (chiSqInv d p) ≠ 0 :=
    ne_of_gt (chiSqPDF_pos hd hspec.1)
  have hFD := (hstrict.hasStrictFDerivAt_equiv hne).hasFDerivAt
  let g : ℝ → ℝ := hC.localInverse hFD (by simp)
  have hgImage :
      ContDiffAt ℝ ∞ g (chiSqCDF d (chiSqInv d p)) :=
    hC.to_localInverse hFD (by simp)
  have hg : ContDiffAt ℝ ∞ g p := by
    simpa only [hspec.2.1] using hgImage
  have hgp : g p = chiSqInv d p := by
    have himage : g (chiSqCDF d (chiSqInv d p)) = chiSqInv d p :=
      hC.localInverse_apply_image hFD (by simp)
    simpa only [hspec.2.1] using himage
  have hgpos : 0 < g p := by
    rw [hgp]
    exact hspec.1
  have hright : ∀ᶠ r in 𝓝 p, chiSqCDF d (g r) = r := by
    have hr :
        ∀ᶠ r in 𝓝 (chiSqCDF d (chiSqInv d p)), chiSqCDF d (g r) = r := by
      exact hstrict.eventually_right_inverse hne
    simpa only [hspec.2.1] using hr
  have heq : chiSqInv d =ᶠ[𝓝 p] g :=
    chiSqInv_eventuallyEq_of_localInverse hd hp hg.continuousAt hgpos hright
  have hquant : ContDiffAt ℝ ∞ (chiSqInv d) p := by
    first
    | exact hg.congr_of_eventuallyEq heq
    | exact hg.congr_of_eventuallyEq heq.symm
  exact hquant.contDiffWithinAt

end ChromatinGCI
