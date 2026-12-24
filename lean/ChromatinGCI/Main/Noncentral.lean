-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Proofs.ChiSq
public import ChromatinGCI.Main.Quantile
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Theorem 2(3): the wedge probability as a noncentral `χ²` integral -/

open MeasureTheory ProbabilityTheory Set Filter Topology

noncomputable section
namespace ChromatinGCI

/-- The measure of a measurable Gaussian section is measurable in its parameter. -/
private theorem stdGaussian_section_measurable
    {α : Type*} [MeasurableSpace α] (d : ℕ)
    {S : Set (α × Space d)} (hS : MeasurableSet S) :
    Measurable (fun t : α =>
      stdGaussian (Space d) (Prod.mk t ⁻¹' S)) := by
  exact measurable_measure_prodMk_left hS

/-- The noncentral distribution function is measurable in its noncentrality parameter. -/
private theorem ncChiSqCDF_measurable_param (d : ℕ) (x : ℝ) :
    Measurable (fun lam : ℝ => ncChiSqCDF d lam x) := by
  let v : Space d := WithLp.toLp 2 (fun _ : Fin d => (1 : ℝ))
  let S : Set (ℝ × Space d) :=
    {p | ‖p.2 + √(p.1 / (d : ℝ)) • v‖ ^ 2 ≤ x}
  have hS : MeasurableSet S := by
    have hc : Continuous (fun p : ℝ × Space d =>
        ‖p.2 + √(p.1 / (d : ℝ)) • v‖ ^ 2) := by
      fun_prop
    exact (isClosed_le hc continuous_const).measurableSet
  have hm : Measurable (fun lam : ℝ =>
      stdGaussian (Space d) (Prod.mk lam ⁻¹' S)) :=
    stdGaussian_section_measurable d hS
  have hvec (lam : ℝ) :
      (WithLp.toLp 2 (fun _ : Fin d => √(lam / (d : ℝ))) : Space d) =
        √(lam / (d : ℝ)) • v := by
    ext i
    change √(lam / (d : ℝ)) = √(lam / (d : ℝ)) * 1
    exact (mul_one _).symm
  have hsets (lam : ℝ) :
      {z : Space d |
        ‖z + WithLp.toLp 2 (fun _ : Fin d => √(lam / (d : ℝ)))‖ ^ 2 ≤ x} =
        Prod.mk lam ⁻¹' S := by
    ext z
    change
      (‖z + WithLp.toLp 2 (fun _ : Fin d => √(lam / (d : ℝ)))‖ ^ 2 ≤ x) ↔
        (‖z + √(lam / (d : ℝ)) • v‖ ^ 2 ≤ x)
    rw [hvec lam]
  have heq :
      (fun lam : ℝ => ncChiSqCDF d lam x) =
        (fun lam : ℝ =>
          (stdGaussian (Space d) (Prod.mk lam ⁻¹' S)).toReal) := by
    funext lam
    change
      (stdGaussian (Space d)
        {z : Space d |
          ‖z + WithLp.toLp 2 (fun _ : Fin d => √(lam / (d : ℝ)))‖ ^ 2 ≤ x}).toReal =
        (stdGaussian (Space d) (Prod.mk lam ⁻¹' S)).toReal
    rw [hsets lam]
  rw [heq]
  exact hm.ennreal_toReal

/-- Every value of the noncentral distribution function belongs to `[0,1]`. -/
private theorem ncChiSqCDF_mem_Icc (d : ℕ) (lam x : ℝ) :
    ncChiSqCDF d lam x ∈ Icc (0 : ℝ) 1 := by
  let s : Set (Space d) :=
    {z | ‖z + WithLp.toLp 2 (fun _ : Fin d => √(lam / (d : ℝ)))‖ ^ 2 ≤ x}
  change
    0 ≤ (stdGaussian (Space d) s).toReal ∧
      (stdGaussian (Space d) s).toReal ≤ 1
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have h : stdGaussian (Space d) s ≤ (1 : ENNReal) := by
    calc
      stdGaussian (Space d) s ≤ stdGaussian (Space d) Set.univ :=
        measure_mono (Set.subset_univ s)
      _ = 1 := measure_univ
  have h' :=
    ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) h
  simpa only [ENNReal.toReal_one] using h'

/-- Multiplication by a measurable function valued in `[0,1]` preserves interval
integrability. -/
private theorem intervalIntegrable_mul_of_mem_Icc
    {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b)
    (hg : Measurable g)
    (hgb : ∀ t, g t ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t => f t * g t) volume a b := by
  have hg_norm (t : ℝ) : ‖g t‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hgb t).1]
    exact (hgb t).2
  have hbound (t : ℝ) : ‖f t * g t‖ ≤ ‖f t‖ := by
    calc
      ‖f t * g t‖ = ‖f t‖ * ‖g t‖ := norm_mul _ _
      _ ≤ ‖f t‖ * 1 :=
        mul_le_mul_of_nonneg_left (hg_norm t) (norm_nonneg _)
      _ = ‖f t‖ := mul_one _
  constructor
  · exact hf.1.norm.mono'
      (hf.1.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Filter.Eventually.of_forall hbound)
  · exact hf.2.norm.mono'
      (hf.2.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Filter.Eventually.of_forall hbound)

/-- Integrability does not require positivity of either radius or a restriction on `ρ`. -/
private theorem wedgeGauss_noncentral_intervalIntegrable
    {d : ℕ} (hd : 1 ≤ d) (a b ρ : ℝ) :
    IntervalIntegrable (fun t => chiSqPDF d t *
      ncChiSqCDF d (ρ ^ 2 * t / (1 - ρ ^ 2))
        (b ^ 2 / (1 - ρ ^ 2))) volume 0 (a ^ 2) := by
  apply intervalIntegrable_mul_of_mem_Icc
    ((chiSqCDF_eq_integral hd (sq_nonneg a)).1)
  · exact
      (ncChiSqCDF_measurable_param d (b ^ 2 / (1 - ρ ^ 2))).comp
        (by fun_prop)
  · intro t
    exact ncChiSqCDF_mem_Icc d _ _

/-- Applying an orthogonal map to the shift does not change the distribution
of the squared norm. -/
private theorem stdGaussian_shift_normSq_isometry
    (d : ℕ) (T : Space d ≃ₗᵢ[ℝ] Space d) (m : Space d) (x : ℝ) :
    (stdGaussian (Space d)).real {z : Space d | ‖z + T m‖ ^ 2 ≤ x} =
      (stdGaussian (Space d)).real {z : Space d | ‖z + m‖ ^ 2 ≤ x} := by
  let S : Set (Space d) := {z | ‖z + T m‖ ^ 2 ≤ x}
  let R : Set (Space d) := {z | ‖z + m‖ ^ 2 ≤ x}
  have hS : MeasurableSet S := by
    have hc : Continuous (fun z : Space d => ‖z + T m‖ ^ 2) := by
      fun_prop
    exact (isClosed_le hc continuous_const).measurableSet
  have hpre : T ⁻¹' S = R := by
    ext z
    change (‖T z + T m‖ ^ 2 ≤ x) ↔ (‖z + m‖ ^ 2 ≤ x)
    rw [← T.map_add, T.norm_map]
  change (stdGaussian (Space d) S).toReal =
    (stdGaussian (Space d) R).toReal
  apply congrArg ENNReal.toReal
  calc
    stdGaussian (Space d) S =
        ((stdGaussian (Space d)).map T) S := by
      rw [stdGaussian_map T]
    _ = stdGaussian (Space d) (T ⁻¹' S) :=
      Measure.map_apply T.continuous.measurable hS
    _ = stdGaussian (Space d) R := by rw [hpre]

/-- The canonical shift used in `ncChiSqCDF` has the specified squared norm. -/
private theorem ncChiSq_mean_norm_sq
    {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖(WithLp.toLp 2 (fun _ : Fin d => √(lam / (d : ℝ))) : Space d)‖ ^ 2 =
      lam := by
  have hdpos : 0 < (d : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ _ : Fin d, (√(lam / (d : ℝ))) ^ 2) = lam
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sq_sqrt (div_nonneg hlam hdpos.le)]
  field_simp [ne_of_gt hdpos] <;> ring

/-- An arbitrary shift gives the canonical noncentral distribution with parameter
equal to its squared norm. -/
private theorem stdGaussian_shift_normSq_eq_ncChiSqCDF
    {d : ℕ} (hd : 1 ≤ d) (m : Space d) (x : ℝ) :
    (stdGaussian (Space d)).real {z : Space d | ‖z + m‖ ^ 2 ≤ x} =
      ncChiSqCDF d (‖m‖ ^ 2) x := by
  let v : Space d :=
    WithLp.toLp 2 (fun _ : Fin d => √(‖m‖ ^ 2 / (d : ℝ)))
  have hv_sq : ‖v‖ ^ 2 = ‖m‖ ^ 2 :=
    ncChiSq_mean_norm_sq hd (sq_nonneg ‖m‖)
  have hv : ‖m‖ = ‖v‖ := by
    nlinarith [norm_nonneg m, norm_nonneg v]
  let T : Space d ≃ₗᵢ[ℝ] Space d :=
    (ℝ ∙ (m - v))ᗮ.reflection
  have hT : T m = v := Submodule.reflection_sub hv
  change
    (stdGaussian (Space d)).real {z : Space d | ‖z + m‖ ^ 2 ≤ x} =
      (stdGaussian (Space d)).real {z : Space d | ‖z + v‖ ^ 2 ≤ x}
  simpa only [hT] using
    (stdGaussian_shift_normSq_isometry d T m x).symm

/-- The shift obtained by dividing the conditional Gaussian by its standard
deviation has the expected squared norm. -/
private theorem gaussian_scaled_mean_norm_sq
    {d : ℕ} {w : ℝ} (hw : 0 < w) (ρ : ℝ) (u : Space d) :
    ‖(ρ / √w) • u‖ ^ 2 = ρ ^ 2 * ‖u‖ ^ 2 / w := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt hw.le]
  ring

/-- Pointwise normalization of a Gaussian section. -/
private theorem gaussian_scaled_section_iff
    {d : ℕ} {w b ρ : ℝ} (hw : 0 < w) (hb : 0 ≤ b)
    (u z : Space d) :
    ‖ρ • u + √w • z‖ ≤ b ↔
      ‖z + (ρ / √w) • u‖ ^ 2 ≤ b ^ 2 / w := by
  have hs : 0 < √w := Real.sqrt_pos.2 hw
  have hmul : √w * (ρ / √w) = ρ := by
    field_simp [ne_of_gt hs] <;> ring
  have heq :
      ρ • u + √w • z = √w • (z + (ρ / √w) • u) := by
    rw [smul_add, smul_smul, hmul, add_comm]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
    ← sq_le_sq₀ (mul_nonneg hs.le (norm_nonneg _)) hb,
    mul_pow, Real.sq_sqrt hw.le, le_div_iff₀ hw, mul_comm w]

/-- Fubini expresses the wedge probability as the integral of its Gaussian
sections over the first ball. -/
private theorem wedgeGauss_eq_integral_section
    (d : ℕ) (a b ρ : ℝ) :
    wedgeGauss d a b ρ =
      ∫ u in {u : Space d | ‖u‖ ≤ a},
        (stdGaussian (Space d)).real
          {z : Space d | ‖ρ • u + √(1 - ρ ^ 2) • z‖ ≤ b}
        ∂stdGaussian (Space d) := by
  let μ : Measure (Space d) := stdGaussian (Space d)
  let A : Set (Space d) := {u | ‖u‖ ≤ a}
  let S : Set (Space d × Space d) :=
    {p | ‖p.1‖ ≤ a ∧ ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ ≤ b}
  let F : Space d × Space d → ℝ := S.indicator (fun _ => 1)
  have hA : MeasurableSet A := by
    exact (isClosed_le continuous_norm continuous_const).measurableSet
  have hS : MeasurableSet S := by
    have hc₁ : Continuous (fun p : Space d × Space d => ‖p.1‖) := by
      fun_prop
    have hc₂ : Continuous (fun p : Space d × Space d =>
        ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖) := by
      fun_prop
    change MeasurableSet
      ({p : Space d × Space d | ‖p.1‖ ≤ a} ∩
        {p : Space d × Space d | ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ ≤ b})
    exact (isClosed_le hc₁ continuous_const).measurableSet.inter
      (isClosed_le hc₂ continuous_const).measurableSet
  have hF : Integrable F (μ.prod μ) :=
    (integrable_const (1 : ℝ)).indicator hS
  calc
    wedgeGauss d a b ρ = ∫ p, F p ∂μ.prod μ := by
      change (μ.prod μ).real S =
        ∫ p, S.indicator (fun _ => (1 : ℝ)) p ∂μ.prod μ
      rw [integral_indicator hS, setIntegral_const]
      simp
    _ = ∫ u, ∫ z, F (u, z) ∂μ ∂μ :=
      integral_prod F hF
    _ = ∫ u in A,
        μ.real {z : Space d | ‖ρ • u + √(1 - ρ ^ 2) • z‖ ≤ b} ∂μ := by
      rw [← integral_indicator hA]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall ?_
      intro u
      change (∫ z : Space d, F (u, z) ∂μ) =
        A.indicator
          (fun u : Space d =>
            μ.real {z : Space d | ‖ρ • u + √(1 - ρ ^ 2) • z‖ ≤ b}) u
      let B : Set (Space d) :=
        {z | ‖ρ • u + √(1 - ρ ^ 2) • z‖ ≤ b}
      have hB : MeasurableSet B := by
        have hc : Continuous (fun z : Space d =>
            ‖ρ • u + √(1 - ρ ^ 2) • z‖) := by
          fun_prop
        exact (isClosed_le hc continuous_const).measurableSet
      by_cases hu : u ∈ A
      · have hua : ‖u‖ ≤ a := hu
        have hFu :
            (fun z : Space d => F (u, z)) =
              B.indicator (fun _ => (1 : ℝ)) := by
          funext z
          simp [F, S, B, Set.indicator, hua]
        rw [hFu, integral_indicator hB, setIntegral_const]
        simp [Set.indicator, hu, B]
      · have hua : ¬ ‖u‖ ≤ a := hu
        have hFu :
            (fun z : Space d => F (u, z)) = fun _ => (0 : ℝ) := by
          funext z
          simp [F, S, Set.indicator, hua]
        rw [hFu, integral_zero]
        simp [Set.indicator, hu]

/-- After Fubini and normalization, only shifted standard Gaussian ball
probabilities remain. -/
private theorem wedgeGauss_eq_integral_shifted
    {d : ℕ} {a b ρ : ℝ} (hb : 0 ≤ b) (hρ : |ρ| < 1) :
    wedgeGauss d a b ρ =
      ∫ u in {u : Space d | ‖u‖ ≤ a},
        (stdGaussian (Space d)).real
          {z : Space d |
            ‖z + (ρ / √(1 - ρ ^ 2)) • u‖ ^ 2 ≤ b ^ 2 / (1 - ρ ^ 2)}
        ∂stdGaussian (Space d) := by
  have hleft : 0 < 1 - ρ := by
    linarith [(abs_lt.mp hρ).2]
  have hright : 0 < 1 + ρ := by
    linarith [(abs_lt.mp hρ).1]
  have hw : 0 < 1 - ρ ^ 2 := by
    nlinarith only [mul_pos hleft hright]
  rw [wedgeGauss_eq_integral_section d a b ρ]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall ?_
  intro u
  apply congrArg (fun s : Set (Space d) => (stdGaussian (Space d)).real s)
  ext z
  exact gaussian_scaled_section_iff hw hb u z

/-- The squared-norm image of a Gaussian restricted to a ball has the
corresponding truncated cumulative distribution function. -/
private theorem stdGaussian_normSq_restrict_map_Iic
    {d : ℕ} {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    (((stdGaussian (Space d)).restrict {u : Space d | ‖u‖ ≤ a}).map
      (fun u : Space d => ‖u‖ ^ 2)) (Iic x) =
        ENNReal.ofReal (chiSqCDF d (min (a ^ 2) x)) := by
  have hq : Measurable (fun u : Space d => ‖u‖ ^ 2) := by
    fun_prop
  rw [Measure.map_apply hq measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage hq)]
  have hset :
      (fun u : Space d => ‖u‖ ^ 2) ⁻¹' Iic x ∩
          {u : Space d | ‖u‖ ≤ a} =
        {u : Space d | ‖u‖ ^ 2 ≤ min (a ^ 2) x} := by
    ext u
    change (‖u‖ ^ 2 ≤ x ∧ ‖u‖ ≤ a) ↔
      ‖u‖ ^ 2 ≤ min (a ^ 2) x
    constructor
    · intro h
      exact le_min ((sq_le_sq₀ (norm_nonneg u) ha).2 h.2) h.1
    · intro h
      exact ⟨(le_min_iff.mp h).2,
        (sq_le_sq₀ (norm_nonneg u) ha).1 (le_min_iff.mp h).1⟩
  rw [hset]
  change
    stdGaussian (Space d) {u : Space d | ‖u‖ ^ 2 ≤ min (a ^ 2) x} =
      ENNReal.ofReal
        (stdGaussian (Space d)
          {u : Space d | ‖u‖ ^ 2 ≤ min (a ^ 2) x}).toReal
  exact (ENNReal.ofReal_toReal (by finiteness)).symm

/-- The density restricted to a finite positive interval has the truncated
`χ²` cumulative distribution function. -/
private theorem chiSqPDF_cutoff_measure_Iic
    {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    ((volume.restrict (Ioc (0 : ℝ) c)).withDensity
      (fun t : ℝ => ENNReal.ofReal (chiSqPDF d t))) (Iic x) =
        ENNReal.ofReal (chiSqCDF d (min c x)) := by
  have hcut :
      Iic x ∩ Ioc (0 : ℝ) c = Ioc (0 : ℝ) (min c x) := by
    rw [Set.inter_comm, Set.Ioc_inter_Iic]
  rw [withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, hcut]
  by_cases hx : 0 ≤ min c x
  · have hpdf :
        Integrable (chiSqPDF d)
          (volume.restrict (Ioc (0 : ℝ) (min c x))) :=
      (chiSqCDF_eq_integral hd hx).1.1
    have hnn :
        ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) (min c x))),
          0 ≤ chiSqPDF d t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (chiSqPDF_pos hd ht.1).le
    rw [← ofReal_integral_eq_lintegral_ofReal hpdf hnn]
    apply congrArg ENNReal.ofReal
    exact ((chiSqCDF_eq_integral hd hx).2.trans
      (intervalIntegral.integral_of_le hx)).symm
  · have hx' : min c x ≤ 0 := le_of_not_ge hx
    have hs : Ioc (0 : ℝ) (min c x) = ∅ := by
      ext t
      constructor
      · intro ht
        exact (not_lt_of_ge (le_trans ht.2 hx')) ht.1
      · intro ht
        exact False.elim ht
    simp [hs, chiSqCDF_eq_zero_of_nonpos hd hx']

/-- Equality of the truncated squared-norm law and its density follows from
equality on left-infinite closed intervals. -/
private theorem stdGaussian_normSq_restrict_map_eq
    {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : 0 ≤ a) :
    ((stdGaussian (Space d)).restrict {u : Space d | ‖u‖ ≤ a}).map
        (fun u : Space d => ‖u‖ ^ 2) =
      (volume.restrict (Ioc (0 : ℝ) (a ^ 2))).withDensity
        (fun t : ℝ => ENNReal.ofReal (chiSqPDF d t)) := by
  apply Measure.ext_of_Iic
  intro x
  rw [stdGaussian_normSq_restrict_map_Iic ha x,
    chiSqPDF_cutoff_measure_Iic hd (sq_nonneg a) x]

/-- Integrating a bounded measurable function of the squared Gaussian norm over
a ball is integration against the `χ²_d` density on the corresponding interval. -/
private theorem stdGaussian_normSq_setIntegral
    {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : 0 ≤ a)
    {g : ℝ → ℝ} (hg : Measurable g)
    (hgb : ∀ t, g t ∈ Icc (0 : ℝ) 1) :
    (∫ u in {u : Space d | ‖u‖ ≤ a},
      g (‖u‖ ^ 2) ∂stdGaussian (Space d)) =
      ∫ t in (0 : ℝ)..a ^ 2, chiSqPDF d t * g t := by
  have hq : Measurable (fun u : Space d => ‖u‖ ^ 2) := by
    fun_prop
  have hpdf :
      Integrable (chiSqPDF d) (volume.restrict (Ioc (0 : ℝ) (a ^ 2))) :=
    (chiSqCDF_eq_integral hd (sq_nonneg a)).1.1
  have hmeas :
      AEMeasurable (fun t : ℝ => ENNReal.ofReal (chiSqPDF d t))
        (volume.restrict (Ioc (0 : ℝ) (a ^ 2))) :=
    hpdf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have htop :
      ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) (a ^ 2))),
        ENNReal.ofReal (chiSqPDF d t) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => by simp)
  calc
    (∫ u in {u : Space d | ‖u‖ ≤ a},
        g (‖u‖ ^ 2) ∂stdGaussian (Space d)) =
        ∫ t, g t
          ∂(((stdGaussian (Space d)).restrict {u : Space d | ‖u‖ ≤ a}).map
            (fun u : Space d => ‖u‖ ^ 2)) := by
      exact (integral_map hq.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ t, g t
        ∂((volume.restrict (Ioc (0 : ℝ) (a ^ 2))).withDensity
          (fun t : ℝ => ENNReal.ofReal (chiSqPDF d t))) := by
      rw [stdGaussian_normSq_restrict_map_eq hd ha]
    _ = ∫ t, (ENNReal.ofReal (chiSqPDF d t)).toReal • g t
        ∂(volume.restrict (Ioc (0 : ℝ) (a ^ 2))) :=
      integral_withDensity_eq_integral_toReal_smul₀ hmeas htop g
    _ = ∫ t in Ioc (0 : ℝ) (a ^ 2), chiSqPDF d t * g t := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [ENNReal.toReal_ofReal (chiSqPDF_pos hd ht.1).le]
      rfl
    _ = ∫ t in (0 : ℝ)..a ^ 2, chiSqPDF d t * g t :=
      (intervalIntegral.integral_of_le (sq_nonneg a)).symm

/-- The remaining probability identity: Gaussian conditioning followed by integration
against the law of the squared norm. -/
private theorem wedgeGauss_noncentral_integral_aux
    {d : ℕ} (hd : 1 ≤ d) {a b ρ : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hρ : |ρ| < 1) :
    wedgeGauss d a b ρ = ∫ t in (0 : ℝ)..a ^ 2, chiSqPDF d t *
      ncChiSqCDF d (ρ ^ 2 * t / (1 - ρ ^ 2))
        (b ^ 2 / (1 - ρ ^ 2)) := by
  have hleft : 0 < 1 - ρ := by
    linarith [(abs_lt.mp hρ).2]
  have hright : 0 < 1 + ρ := by
    linarith [(abs_lt.mp hρ).1]
  have hw : 0 < 1 - ρ ^ 2 := by
    nlinarith only [mul_pos hleft hright]
  rw [wedgeGauss_eq_integral_shifted hb.le hρ]
  calc
    (∫ u in {u : Space d | ‖u‖ ≤ a},
        (stdGaussian (Space d)).real
          {z : Space d |
            ‖z + (ρ / √(1 - ρ ^ 2)) • u‖ ^ 2 ≤ b ^ 2 / (1 - ρ ^ 2)}
        ∂stdGaussian (Space d)) =
        ∫ u in {u : Space d | ‖u‖ ≤ a},
          ncChiSqCDF d (ρ ^ 2 * ‖u‖ ^ 2 / (1 - ρ ^ 2))
            (b ^ 2 / (1 - ρ ^ 2)) ∂stdGaussian (Space d) := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall ?_
      intro u
      have h := stdGaussian_shift_normSq_eq_ncChiSqCDF hd
        ((ρ / √(1 - ρ ^ 2)) • u) (b ^ 2 / (1 - ρ ^ 2))
      rw [gaussian_scaled_mean_norm_sq hw ρ u] at h
      exact h
    _ = ∫ t in (0 : ℝ)..a ^ 2, chiSqPDF d t *
        ncChiSqCDF d (ρ ^ 2 * t / (1 - ρ ^ 2))
          (b ^ 2 / (1 - ρ ^ 2)) := by
      apply stdGaussian_normSq_setIntegral
        (g := fun t : ℝ =>
          ncChiSqCDF d (ρ ^ 2 * t / (1 - ρ ^ 2))
            (b ^ 2 / (1 - ρ ^ 2))) hd ha.le
      · exact
          (ncChiSqCDF_measurable_param d (b ^ 2 / (1 - ρ ^ 2))).comp
            (by fun_prop)
      · intro t
        exact ncChiSqCDF_mem_Icc d _ _

/-- `P^{Gauss}_{j;ik}(a, b; ρ) = ∫_0^{a²} f_{χ²_d}(t) F_{χ'²_d(ρ² t/(1-ρ²))}(b²/(1-ρ²)) dt`. -/
public theorem wedgeGauss_noncentral_proof {d : ℕ} (hd : 1 ≤ d) {a b ρ : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hρ : |ρ| < 1) :
    IntervalIntegrable (fun t => chiSqPDF d t *
        ncChiSqCDF d (ρ ^ 2 * t / (1 - ρ ^ 2)) (b ^ 2 / (1 - ρ ^ 2))) volume 0 (a ^ 2) ∧
      wedgeGauss d a b ρ = ∫ t in (0 : ℝ)..a ^ 2, chiSqPDF d t *
        ncChiSqCDF d (ρ ^ 2 * t / (1 - ρ ^ 2)) (b ^ 2 / (1 - ρ ^ 2)) := by
  exact ⟨wedgeGauss_noncentral_intervalIntegrable hd a b ρ,
    wedgeGauss_noncentral_integral_aux hd ha hb hρ⟩

end ChromatinGCI
