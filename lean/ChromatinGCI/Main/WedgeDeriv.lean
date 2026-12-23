-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Main.Polar
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The heat-kernel derivative of the wedge probability -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace ChromatinGCI

theorem abs_sphere_coord_le {d : ℕ} [NeZero d] (θ : Metric.sphere (0 : Space d) 1) :
    |(θ : Space d) 0| ≤ 1 := by
  have h := PiLp.norm_apply_le (θ : Space d) 0
  have hθ : ‖(θ : Space d)‖ = 1 := by simp
  rwa [hθ, Real.norm_eq_abs] at h

/-- `M_n' = M_{n+1}`. -/
public theorem sphereMoment_hasDerivAt {d : ℕ} [NeZero d] (n : ℕ) (κ : ℝ) :
    HasDerivAt (sphereMoment d n) (sphereMoment d (n + 1) κ) κ := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (κ : ℝ) (θ : Metric.sphere (0 : Space d) 1) =>
      ((θ : Space d) 0) ^ n * Real.exp (κ * (θ : Space d) 0))
    (F' := fun (κ : ℝ) (θ : Metric.sphere (0 : Space d) 1) =>
      ((θ : Space d) 0) ^ (n + 1) * Real.exp (κ * (θ : Space d) 0))
    (bound := fun _ => Real.exp (|κ| + 1)) (Metric.ball_mem_nhds κ one_pos)
    (.of_forall fun κ' => (sphereMoment_integrable n κ').1) (sphereMoment_integrable n κ)
    (sphereMoment_integrable (n + 1) κ).1 (.of_forall fun θ κ' hκ' => ?_)
    (integrable_const _) (.of_forall fun θ κ' _ => ?_)).2
  · have h1 := abs_sphere_coord_le θ
    have h2 : |κ'| ≤ |κ| + 1 := by
      have := abs_lt.1 (by simpa [Real.dist_eq] using hκ' : |κ' - κ| < 1)
      cases abs_cases κ' <;> cases abs_cases κ <;> linarith
    rw [Real.norm_eq_abs, abs_mul, abs_pow, Real.abs_exp]
    have h3 : |(θ : Space d) 0| ^ (n + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) h1
    have h4 : κ' * (θ : Space d) 0 ≤ |κ| + 1 := by
      calc κ' * (θ : Space d) 0 ≤ |κ' * (θ : Space d) 0| := le_abs_self _
        _ = |κ'| * |(θ : Space d) 0| := abs_mul _ _
        _ ≤ |κ'| * 1 := by gcongr
        _ ≤ |κ| + 1 := by linarith
    calc _ ≤ 1 * Real.exp (|κ| + 1) := by gcongr
      _ = _ := one_mul _
  · have h := ((hasDerivAt_id κ').mul_const ((θ : Space d) 0)).exp.const_mul
      (((θ : Space d) 0) ^ n)
    convert! h using 1
    simp only [id]
    ring

/-- The law of the first coordinate on the sphere is symmetric. -/
theorem sphere_coord_symm {d : ℕ} [NeZero d] (g : ℝ → ENNReal) (hg : Measurable g) :
    ∫⁻ θ : Metric.sphere (0 : Space d) 1, g (-(θ : Space d) 0)
        ∂(volume : Measure (Space d)).toSphere =
      ∫⁻ θ : Metric.sphere (0 : Space d) 1, g ((θ : Space d) 0)
        ∂(volume : Measure (Space d)).toSphere := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := NeZero.pos d; omega⟩
  have h1 := sphere_side (n := n) g hg
  have h2 := sphere_side (n := n) (fun z => g (-z)) (hg.comp measurable_neg)
  have h3 : ∫⁻ x : Space (n + 1), g (x 0 / ‖x‖) * ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2)) =
      ∫⁻ x : Space (n + 1), g (-(x 0 / ‖x‖)) * ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2)) := by
    rw [← lintegral_neg_eq_self]
    refine lintegral_congr fun x => ?_
    simp [neg_div]
  exact (ENNReal.mul_right_inj (radialMass_ne_zero n) (radialMass_ne_top n)).1
    (h2.symm.trans (h3.symm.trans h1))

/-- Parity of the moment functions. -/
theorem sphereMoment_neg {d : ℕ} [NeZero d] (n : ℕ) (κ : ℝ) :
    sphereMoment d n (-κ) = (-1) ^ n * sphereMoment d n κ := by
  have hm : Measurable fun θ : Metric.sphere (0 : Space d) 1 => (θ : Space d) 0 :=
    (by fun_prop : Continuous fun θ : Metric.sphere (0 : Space d) 1 => (θ : Space d) 0).measurable
  have hmn : Measurable fun θ : Metric.sphere (0 : Space d) 1 => -(θ : Space d) 0 := hm.neg
  have hlaw : ((volume : Measure (Space d)).toSphere).map
      (fun θ : Metric.sphere (0 : Space d) 1 => -(θ : Space d) 0) =
      ((volume : Measure (Space d)).toSphere).map
        (fun θ : Metric.sphere (0 : Space d) 1 => (θ : Space d) 0) := by
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    rw [lintegral_map hg hmn, lintegral_map hg hm]
    exact sphere_coord_symm g hg
  have hg : ∀ μ : Measure ℝ, AEStronglyMeasurable (fun z : ℝ => z ^ n * Real.exp (κ * z)) μ :=
    fun μ => (by fun_prop : Continuous fun z : ℝ => z ^ n * Real.exp (κ * z)).aestronglyMeasurable
  have e1 : sphereMoment d n κ = ∫ z, z ^ n * Real.exp (κ * z)
      ∂(((volume : Measure (Space d)).toSphere).map
        (fun θ : Metric.sphere (0 : Space d) 1 => (θ : Space d) 0)) := by
    rw [integral_map hm.aemeasurable (hg _)]; rfl
  rw [e1, ← hlaw, integral_map hmn.aemeasurable (hg _), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  have h1 : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  have h2 : -κ * (θ : Space d) 0 = κ * -(θ : Space d) 0 := by ring
  simp only
  rw [neg_pow ((θ : Space d) 0), ← mul_assoc, ← mul_assoc, h1, one_mul, h2]

theorem sphereMoment_one_zero {d : ℕ} [NeZero d] : sphereMoment d 1 0 = 0 := by
  have h := sphereMoment_neg (d := d) 1 0
  rw [neg_zero] at h
  linarith

/-- The moment functions as integrals over `(-1, 1)`, for `d ≥ 2`. -/
theorem sphereMoment_eq_interval {d : ℕ} [NeZero d] (hd : 2 ≤ d) (n : ℕ) (κ : ℝ) :
    IntegrableOn (fun z : ℝ => (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2) * (z ^ n * Real.exp (κ * z)))
        (Ioo (-1) 1) ∧
      sphereMoment d n κ = sphereArea (d - 1) *
        ∫ z in Ioo (-1 : ℝ) 1, (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2) * (z ^ n * Real.exp (κ * z)) := by
  have hA : 0 < sphereArea (d - 1) := sphereArea_pos (by omega)
  have hm : Measurable fun θ : Metric.sphere (0 : Space d) 1 => (θ : Space d) 0 :=
    (by fun_prop : Continuous fun θ : Metric.sphere (0 : Space d) 1 => (θ : Space d) 0).measurable
  have hg : Continuous fun z : ℝ => z ^ n * Real.exp (κ * z) := by fun_prop
  have hdm : Measurable fun z : ℝ =>
      ENNReal.ofReal (sphereArea (d - 1) * (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2)) := by fun_prop
  have hsm : ∀ z ∈ Ioo (-1 : ℝ) 1, (ENNReal.ofReal (sphereArea (d - 1) *
      (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2))).toReal • (z ^ n * Real.exp (κ * z)) =
      sphereArea (d - 1) * ((1 - z ^ 2) ^ (((d : ℝ) - 3) / 2) * (z ^ n * Real.exp (κ * z))) := by
    intro z hz
    have h1 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_assoc]
  constructor
  · have h1 : Integrable (fun z : ℝ => z ^ n * Real.exp (κ * z))
        (((volume : Measure (Space d)).toSphere).map
          (fun θ : Metric.sphere (0 : Space d) 1 => (θ : Space d) 0)) :=
      (integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).2
        (sphereMoment_integrable n κ)
    rw [sphere_coord_law hd, integrable_withDensity_iff_integrable_smul' hdm
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
    have h2 : IntegrableOn (fun z : ℝ => sphereArea (d - 1) *
        ((1 - z ^ 2) ^ (((d : ℝ) - 3) / 2) * (z ^ n * Real.exp (κ * z)))) (Ioo (-1) 1) :=
      h1.congr ((ae_restrict_mem measurableSet_Ioo).mono hsm)
    exact (h2.const_mul (sphereArea (d - 1))⁻¹).congr (.of_forall fun z => by
      simp only; rw [← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul])
  · have e1 : sphereMoment d n κ = ∫ z, z ^ n * Real.exp (κ * z)
        ∂(((volume : Measure (Space d)).toSphere).map
          (fun θ : Metric.sphere (0 : Space d) 1 => (θ : Space d) 0)) := by
      rw [integral_map hm.aemeasurable hg.aestronglyMeasurable]; rfl
    rw [e1, sphere_coord_law hd, integral_withDensity_eq_integral_toReal_smul hdm
      (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo hsm

theorem sphere_coord_sq_one (θ : Metric.sphere (0 : Space 1) 1) : ((θ : Space 1) 0) ^ 2 = 1 := by
  have h : ‖(θ : Space 1)‖ ^ 2 = 1 := by simp
  rw [EuclideanSpace.real_norm_sq_eq] at h
  simpa using h

/-- The Bessel-type equation `κ (M_0 - M_2) = (d - 1) M_1`. -/
public theorem sphereMoment_ode {d : ℕ} [NeZero d] (κ : ℝ) :
    κ * (sphereMoment d 0 κ - sphereMoment d 2 κ) = ((d : ℝ) - 1) * sphereMoment d 1 κ := by
  rcases (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)).eq_or_lt with h1 | h2
  · subst h1
    have : sphereMoment 1 2 κ = sphereMoment 1 0 κ := by
      refine integral_congr_ae (.of_forall fun θ => ?_)
      simp only [Fin.isValue, pow_zero]
      rw [show ((θ : Space 1) 0) ^ 2 = 1 from sphere_coord_sq_one θ]
    rw [this]; simp
  · obtain ⟨i0, e0⟩ := sphereMoment_eq_interval (d := d) h2 0 κ
    obtain ⟨i1, e1⟩ := sphereMoment_eq_interval (d := d) h2 1 κ
    obtain ⟨i2, e2⟩ := sphereMoment_eq_interval (d := d) h2 2 κ
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast h2
    set p : ℝ := ((d : ℝ) - 3) / 2 with hp
    have hp1 : 0 < p + 1 := by rw [hp]; linarith
    set U : ℝ → ℝ := fun z => (1 - z ^ 2) ^ (p + 1) * Real.exp (κ * z) with hU
    set U' : ℝ → ℝ := fun z => κ * ((1 - z ^ 2) ^ p * (z ^ 0 * Real.exp (κ * z)) -
      (1 - z ^ 2) ^ p * (z ^ 2 * Real.exp (κ * z))) -
      ((d : ℝ) - 1) * ((1 - z ^ 2) ^ p * (z ^ 1 * Real.exp (κ * z))) with hU'
    have hderiv : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt U (U' z) z := by
      intro z hz
      have hz0 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
      have a1 : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-(2 * z)) z := by
        have := (hasDerivAt_pow 2 z).const_sub 1
        simpa using this
      have a2 := a1.rpow_const (p := p + 1) (Or.inl hz0.ne')
      have a3 : HasDerivAt (fun z : ℝ => Real.exp (κ * z)) (Real.exp (κ * z) * κ) z := by
        simpa using ((hasDerivAt_id z).const_mul κ).exp
      have a4 := a2.mul a3
      convert! a4 using 1
      rw [hU', Real.rpow_add_one hz0.ne', add_sub_cancel_right, hp]
      ring
    have hcont : ContinuousOn U (Icc (-1) 1) := by
      refine ContinuousOn.mul ?_ (by fun_prop)
      exact ContinuousOn.rpow_const (by fun_prop) fun _ _ => Or.inr hp1.le
    have hint : IntegrableOn U' (Ioo (-1) 1) := ((i0.sub i2).const_mul κ).sub (i1.const_mul _)
    have hII : IntervalIntegrable U' volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
      exact hint
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont hderiv hII
    have hends : U 1 - U (-1) = 0 := by simp [hU, Real.zero_rpow hp1.ne']
    rw [hends, intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo] at hft
    have h1 := integral_sub ((i0.sub i2).const_mul κ) (i1.const_mul ((d : ℝ) - 1))
    rw [integral_const_mul, integral_const_mul] at h1
    have h2 := integral_sub i0 i2
    simp only [Pi.sub_apply] at h1
    rw [h2] at h1
    have h3 := h1.symm.trans hft
    rw [e0, e1, e2]
    linear_combination (sphereArea (d - 1)) * h3

/-- `M_1(κ) = 2 sinh κ` for `d = 1`. -/
public theorem sphereMoment_one_dim (κ : ℝ) : sphereMoment 1 1 κ = 2 * Real.sinh κ := by
  have e : ∀ θ : Metric.sphere (0 : Space 1) 1, ((θ : Space 1) 0) ^ 1 *
      Real.exp (κ * (θ : Space 1) 0) = Real.cosh κ * (((θ : Space 1) 0) ^ 1 *
        Real.exp (0 * (θ : Space 1) 0)) + Real.sinh κ := by
    intro θ
    have h := sphere_coord_sq_one θ
    have h1 : ((θ : Space 1) 0 - 1) * ((θ : Space 1) 0 + 1) = 0 := by linear_combination h
    have h2 : (θ : Space 1) 0 = 1 ∨ (θ : Space 1) 0 = -1 := by
      rcases mul_eq_zero.1 h1 with h3 | h3
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases h2 with h2 | h2 <;> rw [h2] <;> simp [Real.cosh_eq, Real.sinh_eq] <;> ring
  unfold sphereMoment
  rw [integral_congr_ae (.of_forall e), integral_add
    ((sphereMoment_integrable 1 0).const_mul _) (integrable_const _), integral_const_mul]
  have h0 : ∫ θ : Metric.sphere (0 : Space 1) 1, ((θ : Space 1) 0) ^ 1 *
      Real.exp (0 * (θ : Space 1) 0) ∂(volume : Measure (Space 1)).toSphere = 0 :=
    sphereMoment_one_zero (d := 1)
  rw [h0, integral_const, mul_zero, zero_add, smul_eq_mul]
  have : (volume : Measure (Space 1)).toSphere.real univ = 2 := sphereArea_one
  rw [this]

/-- `M_1(κ) = 2 ω_{d-1} ∫_0^1 z sinh(κ z) (1 - z²)^{(d-3)/2} dz` for `d ≥ 2`, with an integrable
integrand. -/
theorem sphereMoment_one_eq_aux {d : ℕ} [NeZero d] (hd : 2 ≤ d) (κ : ℝ) :
    IntervalIntegrable (fun z : ℝ => z * Real.sinh (κ * z) * (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2))
      volume 0 1 ∧
    sphereMoment d 1 κ = 2 * sphereArea (d - 1) *
      ∫ z in (0 : ℝ)..1, z * Real.sinh (κ * z) * (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2) := by
  obtain ⟨i1, e1⟩ := sphereMoment_eq_interval (d := d) hd 1 κ
  set f : ℝ → ℝ := fun z => (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2) * (z ^ 1 * Real.exp (κ * z)) with hf
  have hI : IntervalIntegrable f volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
    exact i1
  have hI1 : IntervalIntegrable f volume 0 1 := by
    refine hI.mono_set ?_
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc_left (by norm_num)
  have hI0 : IntervalIntegrable f volume (-1) 0 := by
    refine hI.mono_set ?_
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc_right (by norm_num)
  have hneg : ∫ z in (-1 : ℝ)..0, f z = ∫ z in (0 : ℝ)..1, f (-z) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := 1) f
    rw [this]; simp
  have hI2 : IntervalIntegrable (fun z => f (-z)) volume 0 1 := by
    have h := (hI0.comp_mul_left (c := -1)).symm
    simpa using h
  have e2 : ∀ z : ℝ, f (-z) + f z =
      2 * (z * Real.sinh (κ * z) * (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2)) := by
    intro z
    simp only [hf, Real.sinh_eq]
    rw [neg_sq, mul_neg, pow_one, pow_one]
    ring
  constructor
  · have h := (hI2.add hI1).const_mul (1 / 2)
    refine h.congr fun z _ => ?_
    have h3 := e2 z
    change 1 / 2 * (f (-z) + f z) = _
    rw [h3]; ring
  · rw [e1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      ← intervalIntegral.integral_add_adjacent_intervals hI0 hI1, hneg,
      ← intervalIntegral.integral_add hI2 hI1,
      intervalIntegral.integral_congr (g := fun z => 2 * (z * Real.sinh (κ * z) *
        (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2))) (fun z _ => e2 z), intervalIntegral.integral_const_mul]
    ring

/-- `M_1(κ) = 2 ω_{d-1} ∫_0^1 z sinh(κ z) (1 - z²)^{(d-3)/2} dz` for `d ≥ 2`. -/
public theorem sphereMoment_one_eq {d : ℕ} [NeZero d] (hd : 2 ≤ d) (κ : ℝ) :
    sphereMoment d 1 κ = 2 * sphereArea (d - 1) *
      ∫ z in (0 : ℝ)..1, z * Real.sinh (κ * z) * (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2) :=
  (sphereMoment_one_eq_aux hd κ).2

public theorem sphereMoment_one_pos {d : ℕ} [NeZero d] {κ : ℝ} (hκ : 0 < κ) :
    0 < sphereMoment d 1 κ := by
  rcases (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)).eq_or_lt with h1 | h2
  · subst h1
    rw [sphereMoment_one_dim]
    have := Real.sinh_pos_iff.2 hκ
    linarith
  · obtain ⟨hi, he⟩ := sphereMoment_one_eq_aux (d := d) h2 κ
    have hA : 0 < sphereArea (d - 1) := sphereArea_pos (by omega)
    rw [he]
    refine mul_pos (by positivity) ?_
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hi (fun z hz => ?_) one_pos
    have h3 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have h4 : 0 < Real.sinh (κ * z) := Real.sinh_pos_iff.2 (mul_pos hκ hz.1)
    have h5 := hz.1
    positivity

theorem sphereMoment_two_dim_one (κ : ℝ) : sphereMoment 1 2 κ = sphereMoment 1 0 κ := by
  refine integral_congr_ae (.of_forall fun θ => ?_)
  simp only [Fin.isValue, pow_zero]
  rw [show ((θ : Space 1) 0) ^ 2 = 1 from sphere_coord_sq_one θ]

theorem pow_moment {d : ℕ} [NeZero d] (c s : ℝ) :
    ((d - 1 : ℕ) : ℝ) * s ^ (d - 1 - 1) * sphereMoment d 1 (c * s) =
      c * s ^ (d - 1) * (sphereMoment d 0 (c * s) - sphereMoment d 2 (c * s)) := by
  rcases (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)).eq_or_lt with h1 | h2
  · subst h1
    rw [sphereMoment_two_dim_one]; simp
  · have h := sphereMoment_ode (d := d) (c * s)
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
    have e1 : k + 2 - 1 - 1 = k := by omega
    have e2 : k + 2 - 1 = k + 1 := by omega
    rw [e1, e2, pow_succ]
    push_cast at h ⊢
    linear_combination (-s ^ k) * h

theorem hasDerivAt_gauss (w s : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-s ^ 2 / (2 * w))) (Real.exp (-s ^ 2 / (2 * w)) * (-s / w)) s := by
  have h1 : HasDerivAt (fun s : ℝ => -s ^ 2 / (2 * w)) (-s / w) s := by
    have h := ((hasDerivAt_pow 2 s).fun_neg).div_const (2 * w)
    refine h.congr_deriv ?_
    rcases eq_or_ne w 0 with hw | hw
    · simp [hw]
    · field_simp
      norm_num
  exact h1.exp

theorem hasDerivAt_moment {d : ℕ} [NeZero d] (n : ℕ) (c s : ℝ) :
    HasDerivAt (fun s => sphereMoment d n (c * s)) (sphereMoment d (n + 1) (c * s) * c) s := by
  have h1 : HasDerivAt (fun s : ℝ => c * s) c s := by simpa using (hasDerivAt_id s).const_mul c
  exact (sphereMoment_hasDerivAt (d := d) n (c * s)).comp s h1

theorem key_one {d : ℕ} [NeZero d] (w c s : ℝ) :
    HasDerivAt (fun s => s ^ (d - 1) * Real.exp (-s ^ 2 / (2 * w)) * sphereMoment d 1 (c * s))
      (s ^ (d - 1) * Real.exp (-s ^ 2 / (2 * w)) *
        (c * sphereMoment d 0 (c * s) - s / w * sphereMoment d 1 (c * s))) s := by
  have h := ((hasDerivAt_pow (d - 1) s).mul (hasDerivAt_gauss w s)).mul
    (hasDerivAt_moment (d := d) 1 c s)
  convert! h using 1
  have h1 := pow_moment (d := d) c s
  simp only [Pi.mul_apply]
  linear_combination (-Real.exp (-s ^ 2 / (2 * w))) * h1

theorem key_two {d : ℕ} [NeZero d] (w c r : ℝ) :
    HasDerivAt (fun r => r ^ d * Real.exp (-r ^ 2 / (2 * w)) * sphereMoment d 0 (c * r))
      (r ^ (d - 1) * Real.exp (-r ^ 2 / (2 * w)) *
        ((d - r ^ 2 / w) * sphereMoment d 0 (c * r) + c * r * sphereMoment d 1 (c * r))) r := by
  have h := ((hasDerivAt_pow d r).mul (hasDerivAt_gauss w r)).mul (hasDerivAt_moment (d := d) 0 c r)
  convert! h using 1
  have h1 : r ^ d = r ^ (d - 1) * r := (pow_sub_one_mul (NeZero.ne d) r).symm
  simp only [Pi.mul_apply]
  rw [h1]
  ring

/-- `H = K M_1`. -/
def kernH (d : ℕ) [NeZero d] (τ r s : ℝ) : ℝ :=
  radialKernel d τ r s * sphereMoment d 1 (τ * r * s / (1 - τ ^ 2))

/-- `∂_s H`. -/
def kernA (d : ℕ) [NeZero d] (τ r s : ℝ) : ℝ :=
  radialKernel d τ r s * (τ * r / (1 - τ ^ 2) * sphereMoment d 0 (τ * r * s / (1 - τ ^ 2)) -
    s / (1 - τ ^ 2) * sphereMoment d 1 (τ * r * s / (1 - τ ^ 2)))

/-- `∂_r ∂_s H = ∂_τ (K M_0)`. -/
def kernD (d : ℕ) [NeZero d] (τ r s : ℝ) : ℝ :=
  radialKernel d τ r s * ((d * τ / (1 - τ ^ 2) - τ * (r ^ 2 + s ^ 2) / (1 - τ ^ 2) ^ 2) *
      sphereMoment d 0 (τ * r * s / (1 - τ ^ 2)) +
    r * s * (1 + τ ^ 2) / (1 - τ ^ 2) ^ 2 * sphereMoment d 1 (τ * r * s / (1 - τ ^ 2)))

theorem radialKernel_split (d : ℕ) (τ r s : ℝ) :
    radialKernel d τ r s = sphereArea d / (2 * Real.pi) ^ d * (1 - τ ^ 2) ^ (-(d : ℝ) / 2) *
      (r ^ (d - 1) * Real.exp (-r ^ 2 / (2 * (1 - τ ^ 2)))) *
        (s ^ (d - 1) * Real.exp (-s ^ 2 / (2 * (1 - τ ^ 2)))) := by
  have h : Real.exp (-(r ^ 2 + s ^ 2) / (2 * (1 - τ ^ 2))) =
      Real.exp (-r ^ 2 / (2 * (1 - τ ^ 2))) * Real.exp (-s ^ 2 / (2 * (1 - τ ^ 2))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [radialKernel, h]; ring

theorem kernH_hasDerivAt {d : ℕ} [NeZero d] (τ r s : ℝ) :
    HasDerivAt (fun s => kernH d τ r s) (kernA d τ r s) s := by
  have h := (key_one (d := d) (1 - τ ^ 2) (τ * r / (1 - τ ^ 2)) s).const_mul
    (sphereArea d / (2 * Real.pi) ^ d * (1 - τ ^ 2) ^ (-(d : ℝ) / 2) *
      (r ^ (d - 1) * Real.exp (-r ^ 2 / (2 * (1 - τ ^ 2)))))
  have e : ∀ s, τ * r / (1 - τ ^ 2) * s = τ * r * s / (1 - τ ^ 2) := fun s => by ring
  simp only [e] at h
  convert! h using 1
  · funext s; rw [kernH, radialKernel_split]; ring
  · rw [kernA, radialKernel_split]; ring

theorem kernA_hasDerivAt {d : ℕ} [NeZero d] (τ r s : ℝ) :
    HasDerivAt (fun r => kernA d τ r s) (kernD d τ r s) r := by
  have h1 := (key_one (d := d) (1 - τ ^ 2) (τ * s / (1 - τ ^ 2)) r).const_mul (s / (1 - τ ^ 2))
  have h2 := (key_two (d := d) (1 - τ ^ 2) (τ * s / (1 - τ ^ 2)) r).const_mul (τ / (1 - τ ^ 2))
  have h := (h2.sub h1).const_mul
    (sphereArea d / (2 * Real.pi) ^ d * (1 - τ ^ 2) ^ (-(d : ℝ) / 2) *
      (s ^ (d - 1) * Real.exp (-s ^ 2 / (2 * (1 - τ ^ 2)))))
  have e : ∀ r, τ * r * s / (1 - τ ^ 2) = τ * s / (1 - τ ^ 2) * r := fun r => by ring
  convert! h using 1
  · funext r
    have h1 : r ^ d = r ^ (d - 1) * r := (pow_sub_one_mul (NeZero.ne d) r).symm
    simp only [Pi.sub_apply]
    rw [kernA, radialKernel_split, h1, e r]; ring
  · rw [kernD, radialKernel_split, e r]
    generalize 1 - τ ^ 2 = w
    ring

theorem kernT_hasDerivAt {d : ℕ} [NeZero d] {τ : ℝ} (hτ : |τ| < 1) (r s : ℝ) :
    HasDerivAt (fun τ => radialKernel d τ r s * sphereMoment d 0 (τ * r * s / (1 - τ ^ 2)))
      (kernD d τ r s) τ := by
  have hw : 0 < 1 - τ ^ 2 := by nlinarith [abs_lt.1 hτ |>.1, abs_lt.1 hτ |>.2]
  have a1 : HasDerivAt (fun τ : ℝ => 1 - τ ^ 2) (-(2 * τ)) τ := by
    have := (hasDerivAt_pow 2 τ).const_sub 1
    simpa using this
  have a2 := a1.rpow_const (p := -(d : ℝ) / 2) (Or.inl hw.ne')
  have a3 : HasDerivAt (fun τ : ℝ => Real.exp (-(r ^ 2 + s ^ 2) / (2 * (1 - τ ^ 2))))
      (Real.exp (-(r ^ 2 + s ^ 2) / (2 * (1 - τ ^ 2))) *
        (-(τ * (r ^ 2 + s ^ 2) / (1 - τ ^ 2) ^ 2))) τ := by
    have h1 : HasDerivAt (fun τ : ℝ => -(r ^ 2 + s ^ 2) / (2 * (1 - τ ^ 2)))
        (-(τ * (r ^ 2 + s ^ 2) / (1 - τ ^ 2) ^ 2)) τ := by
      have h := (hasDerivAt_const τ (-(r ^ 2 + s ^ 2))).fun_div (a1.const_mul 2) (by positivity)
      refine h.congr_deriv ?_
      field_simp
      ring
    exact h1.exp
  have a4 : HasDerivAt (fun τ : ℝ => τ * r * s / (1 - τ ^ 2))
      (r * s * (1 + τ ^ 2) / (1 - τ ^ 2) ^ 2) τ := by
    have h := (((hasDerivAt_id τ).mul_const r).mul_const s).div a1 hw.ne'
    convert! h using 1
    simp only [id]
    ring
  have a5 := (sphereMoment_hasDerivAt (d := d) 0 (τ * r * s / (1 - τ ^ 2))).comp τ a4
  have h := ((a2.const_mul (sphereArea d / (2 * Real.pi) ^ d * r ^ (d - 1) * s ^ (d - 1))).mul
    a3).mul a5
  convert! h using 1
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [kernD, radialKernel, Real.rpow_sub_one hw.ne']
  field_simp
  ring

theorem kernD_symm (d : ℕ) [NeZero d] (τ r s : ℝ) : kernD d τ r s = kernD d τ s r := by
  have e : τ * r * s = τ * s * r := by ring
  have e2 : radialKernel d τ r s = radialKernel d τ s r := by
    rw [radialKernel_split, radialKernel_split]; ring
  rw [kernD, kernD, e, e2]; ring

theorem kernH_symm (d : ℕ) [NeZero d] (τ r s : ℝ) : kernH d τ r s = kernH d τ s r := by
  have e : τ * r * s = τ * s * r := by ring
  have e2 : radialKernel d τ r s = radialKernel d τ s r := by
    rw [radialKernel_split, radialKernel_split]; ring
  rw [kernH, kernH, e, e2]

theorem radialKernel_continuousRS (d : ℕ) (τ : ℝ) :
    Continuous fun p : ℝ × ℝ => radialKernel d τ p.1 p.2 := by
  unfold radialKernel; fun_prop

theorem kernD_continuousRS (d : ℕ) [NeZero d] (τ : ℝ) :
    Continuous fun p : ℝ × ℝ => kernD d τ p.1 p.2 := by
  have hx : Continuous fun p : ℝ × ℝ => τ * p.1 * p.2 / (1 - τ ^ 2) := by fun_prop
  exact (radialKernel_continuousRS d τ).mul (((by fun_prop : Continuous fun p : ℝ × ℝ =>
    d * τ / (1 - τ ^ 2) - τ * (p.1 ^ 2 + p.2 ^ 2) / (1 - τ ^ 2) ^ 2).mul
      ((sphereMoment_continuous 0).comp hx)).add ((by fun_prop : Continuous fun p : ℝ × ℝ =>
        p.1 * p.2 * (1 + τ ^ 2) / (1 - τ ^ 2) ^ 2).mul ((sphereMoment_continuous 1).comp hx)))

theorem kernA_continuousRS (d : ℕ) [NeZero d] (τ : ℝ) :
    Continuous fun p : ℝ × ℝ => kernA d τ p.1 p.2 := by
  have hx : Continuous fun p : ℝ × ℝ => τ * p.1 * p.2 / (1 - τ ^ 2) := by fun_prop
  exact (radialKernel_continuousRS d τ).mul (((by fun_prop : Continuous fun p : ℝ × ℝ =>
    τ * p.1 / (1 - τ ^ 2)).mul ((sphereMoment_continuous 0).comp hx)).sub
      ((by fun_prop : Continuous fun p : ℝ × ℝ => p.2 / (1 - τ ^ 2)).mul
        ((sphereMoment_continuous 1).comp hx)))

/-- The double integral of the mixed derivative is the boundary value. -/
theorem integral_kernD {d : ℕ} [NeZero d] (τ a b : ℝ) :
    ∫ r in (0 : ℝ)..a, ∫ s in (0 : ℝ)..b, kernD d τ r s = kernH d τ a b := by
  have e1 : ∀ r, ∫ s in (0 : ℝ)..b, kernD d τ r s = kernA d τ b r := by
    intro r
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := b)
      (fun s _ => kernA_hasDerivAt (d := d) τ s r)
      (((kernD_continuousRS d τ).comp (by fun_prop : Continuous fun s : ℝ => (s, r))).intervalIntegrable 0 b)
    have h0 : kernA d τ 0 r = 0 := by
      simp [kernA, sphereMoment_one_zero]
    rw [h0, sub_zero] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun s _ => kernD_symm d τ r s
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := a)
    (fun r _ => kernH_hasDerivAt (d := d) τ b r)
    (((kernA_continuousRS d τ).comp (by fun_prop : Continuous fun r : ℝ => (b, r))).intervalIntegrable 0 a)
  have h0 : kernH d τ b 0 = 0 := by simp [kernH, sphereMoment_one_zero]
  simp only [e1]
  rw [h, h0, sub_zero, kernH_symm]

/-- Differentiation under an interval integral, for continuous integrands. -/
theorem hasDerivAt_single {g D : ℝ → ℝ → ℝ} (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2)
    (hD : Continuous fun p : ℝ × ℝ => D p.1 p.2) {U : Set ℝ} (hU : IsOpen U)
    (h : ∀ τ ∈ U, ∀ s, HasDerivAt (fun τ => g τ s) (D τ s) τ) {τ : ℝ} (hτ : τ ∈ U) (b : ℝ) :
    HasDerivAt (fun τ => ∫ s in (0 : ℝ)..b, g τ s) (∫ s in (0 : ℝ)..b, D τ s) τ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU τ hτ
  obtain ⟨C, hC⟩ := ((isCompact_closedBall τ ε).prod (isCompact_uIcc (a := (0 : ℝ)) (b := b)))
    |>.exists_bound_of_continuousOn hD.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := g) (F' := D) (bound := fun _ => C) (Metric.ball_mem_nhds τ hε)
    (.of_forall fun x => (hg.comp (Continuous.prodMk_right x)).aestronglyMeasurable)
    ((hg.comp (Continuous.prodMk_right τ)).intervalIntegrable 0 b)
    (hD.comp (Continuous.prodMk_right τ)).aestronglyMeasurable
    (.of_forall fun s hs x hx => hC (x, s) ⟨Metric.ball_subset_closedBall hx, uIoc_subset_uIcc hs⟩)
    intervalIntegrable_const (.of_forall fun s _ x hx => h x (hball hx) s)).2

/-- Differentiation under a double integral, for continuous integrands. -/
theorem hasDerivAt_double {g D : ℝ → ℝ → ℝ → ℝ}
    (hg : Continuous fun p : (ℝ × ℝ) × ℝ => g p.1.1 p.1.2 p.2)
    (hD : Continuous fun p : (ℝ × ℝ) × ℝ => D p.1.1 p.1.2 p.2) {U : Set ℝ} (hU : IsOpen U)
    (h : ∀ τ ∈ U, ∀ r s, HasDerivAt (fun τ => g τ r s) (D τ r s) τ) {τ : ℝ} (hτ : τ ∈ U)
    (a b : ℝ) :
    HasDerivAt (fun τ => ∫ r in (0 : ℝ)..a, ∫ s in (0 : ℝ)..b, g τ r s)
      (∫ r in (0 : ℝ)..a, ∫ s in (0 : ℝ)..b, D τ r s) τ := by
  refine hasDerivAt_single (g := fun τ r => ∫ s in (0 : ℝ)..b, g τ r s)
    (D := fun τ r => ∫ s in (0 : ℝ)..b, D τ r s) ?_ ?_ hU (fun τ' hτ' r => ?_) hτ a
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 b
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hD 0 b
  · refine hasDerivAt_single (g := fun τ s => g τ r s) (D := fun τ s => D τ r s) ?_ ?_ hU
      (fun τ'' hτ'' s => h τ'' hτ'' r s) hτ' b
    · exact hg.comp (by fun_prop : Continuous fun p : ℝ × ℝ => ((p.1, r), p.2))
    · exact hD.comp (by fun_prop : Continuous fun p : ℝ × ℝ => ((p.1, r), p.2))

/-- The correlation, cut off at `±t`. -/
def clampRho (t τ : ℝ) : ℝ := max (-t) (min τ t)

theorem clampRho_continuous (t : ℝ) : Continuous (clampRho t) := by unfold clampRho; fun_prop

theorem clampRho_abs_le {t : ℝ} (ht : 0 ≤ t) (τ : ℝ) : |clampRho t τ| ≤ t := by
  unfold clampRho
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clampRho_eq {t τ : ℝ} (h : |τ| ≤ t) : clampRho t τ = τ := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold clampRho
  rw [min_eq_left h2, max_eq_right h1]

theorem clampRho_pos {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) (τ : ℝ) : 0 < 1 - clampRho t τ ^ 2 := by
  have h := abs_le.1 (clampRho_abs_le ht τ)
  nlinarith [h.1, h.2]

variable {t : ℝ}

theorem kernels_clamped_continuous {d : ℕ} [NeZero d] (ht : 0 ≤ t) (ht1 : t < 1) :
    (Continuous fun p : (ℝ × ℝ) × ℝ => radialKernel d (clampRho t p.1.1) p.1.2 p.2) ∧
    (∀ n, Continuous fun p : (ℝ × ℝ) × ℝ => sphereMoment d n
      (clampRho t p.1.1 * p.1.2 * p.2 / (1 - clampRho t p.1.1 ^ 2))) := by
  have hc : Continuous fun p : (ℝ × ℝ) × ℝ => clampRho t p.1.1 :=
    (clampRho_continuous t).comp (by fun_prop)
  have hw : ∀ p : (ℝ × ℝ) × ℝ, 1 - clampRho t p.1.1 ^ 2 ≠ 0 := fun p =>
    (clampRho_pos ht ht1 _).ne'
  have hwc : Continuous fun p : (ℝ × ℝ) × ℝ => 1 - clampRho t p.1.1 ^ 2 := by fun_prop
  constructor
  · unfold radialKernel
    refine Continuous.mul (Continuous.mul (by fun_prop) ?_) ?_
    · exact hwc.rpow_const fun p => Or.inl (hw p)
    · refine Real.continuous_exp.comp (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_)
      exact mul_ne_zero two_ne_zero (hw p)
  · intro n
    exact (sphereMoment_continuous n).comp (Continuous.div (by fun_prop) hwc hw)

theorem kernD_clamped_continuous {d : ℕ} [NeZero d] (ht : 0 ≤ t) (ht1 : t < 1) :
    Continuous fun p : (ℝ × ℝ) × ℝ => kernD d (clampRho t p.1.1) p.1.2 p.2 := by
  obtain ⟨h1, h2⟩ := kernels_clamped_continuous (d := d) ht ht1
  have hc : Continuous fun p : (ℝ × ℝ) × ℝ => clampRho t p.1.1 :=
    (clampRho_continuous t).comp (by fun_prop)
  have hw : ∀ p : (ℝ × ℝ) × ℝ, 1 - clampRho t p.1.1 ^ 2 ≠ 0 := fun p =>
    (clampRho_pos ht ht1 _).ne'
  have hwc : Continuous fun p : (ℝ × ℝ) × ℝ => 1 - clampRho t p.1.1 ^ 2 := by fun_prop
  unfold kernD
  refine h1.mul (((Continuous.sub ?_ ?_).mul (h2 0)).add (Continuous.mul ?_ (h2 1)))
  · exact Continuous.div (by fun_prop) hwc hw
  · exact Continuous.div (by fun_prop) (hwc.pow 2) fun p => pow_ne_zero 2 (hw p)
  · exact Continuous.div (by fun_prop) (hwc.pow 2) fun p => pow_ne_zero 2 (hw p)

/-- The density of `(‖u‖, ‖v‖)`, with the correlation cut off. -/
def densC (d : ℕ) [NeZero d] (t τ r s : ℝ) : ℝ :=
  radialKernel d (clampRho t τ) r s *
    sphereMoment d 0 (clampRho t τ * r * s / (1 - clampRho t τ ^ 2))

theorem densC_continuous {d : ℕ} [NeZero d] (ht : 0 ≤ t) (ht1 : t < 1) :
    Continuous fun p : (ℝ × ℝ) × ℝ => densC d t p.1.1 p.1.2 p.2 := by
  obtain ⟨h1, h2⟩ := kernels_clamped_continuous (d := d) ht ht1
  exact h1.mul (h2 0)

/-- The double integral of the density. -/
def wedgeC (d : ℕ) [NeZero d] (t τ a b : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..a, ∫ s in (0 : ℝ)..b, densC d t τ r s

theorem wedgeGauss_eq_wedgeC {d : ℕ} [NeZero d] {a b τ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hτ : |τ| ≤ t) (ht1 : t < 1) : wedgeGauss d a b τ = wedgeC d t τ a b := by
  rw [wedgeGauss_eq_integral ha hb (lt_of_le_of_lt hτ ht1), wedgeC]
  simp only [densC, clampRho_eq hτ]

theorem wedgeC_hasDerivAt {d : ℕ} [NeZero d] {a b τ : ℝ} (hτ : |τ| < t) (ht1 : t < 1) :
    HasDerivAt (fun τ => wedgeC d t τ a b) (kernH d τ a b) τ := by
  have ht : 0 ≤ t := (abs_nonneg _).trans hτ.le
  have hU : IsOpen {τ : ℝ | |τ| < t} := isOpen_lt continuous_abs continuous_const
  have h := hasDerivAt_double (g := densC d t) (D := fun τ r s => kernD d (clampRho t τ) r s)
    (densC_continuous ht ht1) (kernD_clamped_continuous ht ht1) hU (fun τ' hτ' r s => ?_) hτ a b
  · rw [clampRho_eq hτ.le, integral_kernD] at h
    exact h
  · have hτ1 : |τ'| < t := hτ'
    rw [clampRho_eq hτ1.le]
    refine (kernT_hasDerivAt (d := d) (hτ1.trans ht1) r s).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hτ'] with τ'' hτ''
    have hτ2 : |τ''| < t := hτ''
    rw [densC, clampRho_eq hτ2.le]

/-- The derivative of the wedge probability in the correlation. -/
public theorem wedgeGauss_hasDerivAt {d : ℕ} [NeZero d] {a b τ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hτ : |τ| < 1) :
    HasDerivAt (wedgeGauss d a b)
      (radialKernel d τ a b * sphereMoment d 1 (τ * a * b / (1 - τ ^ 2))) τ := by
  obtain ⟨t, h1, h2⟩ := exists_between hτ
  have hU : IsOpen {τ : ℝ | |τ| < t} := isOpen_lt continuous_abs continuous_const
  refine (wedgeC_hasDerivAt (d := d) (a := a) (b := b) h1 h2).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds h1] with τ' hτ'
  have hτ1 : |τ'| < t := hτ'
  exact wedgeGauss_eq_wedgeC ha.le hb.le hτ1.le h2

/-- The three partial derivatives. -/
def partA (d : ℕ) [NeZero d] (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..p.2.1, densC d t p.2.2 p.1 s

def partB (d : ℕ) [NeZero d] (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..p.1, densC d t p.2.2 r p.2.1

def partR (d : ℕ) [NeZero d] (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ := kernH d (clampRho t p.2.2) p.1 p.2.1

theorem partA_continuous {d : ℕ} [NeZero d] (ht : 0 ≤ t) (ht1 : t < 1) :
    Continuous (partA d t) := by
  have h : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => densC d t q.1.2.2 q.1.1 q.2 :=
    (densC_continuous (d := d) ht ht1).comp
      (by fun_prop : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => ((q.1.2.2, q.1.1), q.2))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ × ℝ × ℝ) s => densC d t p.2.2 p.1 s) h
    (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => p.2.1)

theorem partB_continuous {d : ℕ} [NeZero d] (ht : 0 ≤ t) (ht1 : t < 1) :
    Continuous (partB d t) := by
  have h : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => densC d t q.1.2.2 q.2 q.1.2.1 :=
    (densC_continuous (d := d) ht ht1).comp
      (by fun_prop : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => ((q.1.2.2, q.2), q.1.2.1))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ × ℝ × ℝ) r => densC d t p.2.2 r p.2.1) h
    (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => p.1)

theorem partR_continuous {d : ℕ} [NeZero d] (ht : 0 ≤ t) (ht1 : t < 1) :
    Continuous (partR d t) := by
  obtain ⟨h1, h2⟩ := kernels_clamped_continuous (d := d) ht ht1
  have hq : Continuous fun p : ℝ × ℝ × ℝ => ((p.2.2, p.1), p.2.1) := by fun_prop
  exact (h1.comp hq).mul ((h2 1).comp hq)

theorem wedgeC_hasDerivAt_left {d : ℕ} [NeZero d] (ht : 0 ≤ t) (ht1 : t < 1) (a b τ : ℝ) :
    HasDerivAt (fun a => wedgeC d t τ a b) (partA d t (a, b, τ)) a := by
  have h : Continuous fun r => ∫ s in (0 : ℝ)..b, densC d t τ r s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r s => densC d t τ r s) ((densC_continuous (d := d) ht ht1).comp
        (by fun_prop : Continuous fun q : ℝ × ℝ => ((τ, q.1), q.2))) 0 b
  exact (h.integral_hasStrictDerivAt 0 a).hasDerivAt

theorem wedgeC_hasDerivAt_right {d : ℕ} [NeZero d] (ht : 0 ≤ t) (ht1 : t < 1) (a b τ : ℝ) :
    HasDerivAt (fun b => wedgeC d t τ a b) (partB d t (a, b, τ)) b := by
  have hd := densC_continuous (d := d) ht ht1
  refine hasDerivAt_single (g := fun b r => ∫ s in (0 : ℝ)..b, densC d t τ r s)
    (D := fun b r => densC d t τ r b) ?_ ?_ isOpen_univ (fun b' _ r => ?_) (mem_univ b) a
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × ℝ) s => densC d t τ p.2 s)
      (hd.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => ((τ, q.1.2), q.2)))
      (by fun_prop : Continuous fun p : ℝ × ℝ => p.1)
  · exact hd.comp (by fun_prop : Continuous fun p : ℝ × ℝ => ((τ, p.2), p.1))
  · have hc : Continuous fun s => densC d t τ r s :=
      hd.comp (by fun_prop : Continuous fun s : ℝ => ((τ, r), s))
    exact (hc.integral_hasStrictDerivAt 0 b').hasDerivAt

/-- The differential in `(b, τ)`. -/
def diffBR (d : ℕ) [NeZero d] (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.toSpanSingleton ℝ (partB d t p)).coprod
    (ContinuousLinearMap.toSpanSingleton ℝ (partR d t p))

/-- The differential in `(a, b, τ)`. -/
def diffABR (d : ℕ) [NeZero d] (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.toSpanSingleton ℝ (partA d t p)).coprod (diffBR d t p)

theorem continuous_toSpanSingleton :
    Continuous fun x : ℝ => ContinuousLinearMap.toSpanSingleton ℝ x := by
  have h : (fun x : ℝ => ContinuousLinearMap.toSpanSingleton ℝ x) =
      fun x : ℝ => x • (ContinuousLinearMap.id ℝ ℝ) := by
    funext x; ext; simp
  rw [h]
  fun_prop

theorem continuous_coprod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X : Type*} [TopologicalSpace X]
    {f : X → E →L[ℝ] ℝ} {g : X → F →L[ℝ] ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => (f x).coprod (g x) := by
  have h : (fun x => (f x).coprod (g x)) = fun x =>
      (f x).comp (ContinuousLinearMap.fst ℝ E F) + (g x).comp (ContinuousLinearMap.snd ℝ E F) := by
    funext x; ext <;> simp
  rw [h]
  exact (hf.clm_comp continuous_const).add (hg.clm_comp continuous_const)

theorem diffBR_continuous {d : ℕ} [NeZero d] (ht : 0 ≤ t) (ht1 : t < 1) :
    Continuous (diffBR d t) :=
  continuous_coprod (continuous_toSpanSingleton.comp (partB_continuous ht ht1))
    (continuous_toSpanSingleton.comp (partR_continuous ht ht1))

theorem diffABR_continuous {d : ℕ} [NeZero d] (ht : 0 ≤ t) (ht1 : t < 1) :
    Continuous (diffABR d t) :=
  continuous_coprod (continuous_toSpanSingleton.comp (partA_continuous ht ht1))
    (diffBR_continuous ht ht1)

theorem wedgeC_hasFDerivAt_BR {d : ℕ} [NeZero d] (ht : 0 ≤ t) (ht1 : t < 1) (a : ℝ) {q : ℝ × ℝ}
    (hq : |q.2| < t) :
    HasFDerivAt (fun q : ℝ × ℝ => wedgeC d t q.2 a q.1) (diffBR d t (a, q)) q := by
  have hU : IsOpen {q : ℝ × ℝ | |q.2| < t} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  have hemb : Continuous fun q : ℝ × ℝ => ((a, q) : ℝ × ℝ × ℝ) := by fun_prop
  exact (hasStrictFDerivAt_uncurry_coprod (f := fun b τ => wedgeC d t τ a b)
    (f₁ := fun b τ => ContinuousLinearMap.toSpanSingleton ℝ (partB d t (a, b, τ)))
    (f₂ := fun b τ => ContinuousLinearMap.toSpanSingleton ℝ (partR d t (a, b, τ)))
    (.of_forall fun v => (wedgeC_hasDerivAt_right ht ht1 a v.1 v.2).hasFDerivAt)
    (by
      filter_upwards [hU.mem_nhds hq] with v hv
      have hv' : |v.2| < t := hv
      have h := (wedgeC_hasDerivAt (d := d) (a := a) (b := v.1) hv' ht1).hasFDerivAt
      have e : partR d t (a, v.1, v.2) = kernH d v.2 a v.1 := by
        simp only [partR]; rw [clampRho_eq hv'.le]
      change HasFDerivAt (fun τ => wedgeC d t τ a v.1)
        (ContinuousLinearMap.toSpanSingleton ℝ (partR d t (a, v.1, v.2))) v.2
      rw [e]; exact h)
    ((continuous_toSpanSingleton.comp ((partB_continuous ht ht1).comp hemb)).continuousAt)
    ((continuous_toSpanSingleton.comp ((partR_continuous ht ht1).comp hemb)).continuousAt)).hasFDerivAt

theorem wedgeC_hasFDerivAt {d : ℕ} [NeZero d] (ht : 0 ≤ t) (ht1 : t < 1) {p : ℝ × ℝ × ℝ}
    (hp : |p.2.2| < t) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ => wedgeC d t p.2.2 p.1 p.2.1) (diffABR d t p) p := by
  have hU : IsOpen {q : ℝ × ℝ × ℝ | |q.2.2| < t} :=
    isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd)) continuous_const
  exact (hasStrictFDerivAt_uncurry_coprod (f := fun a (q : ℝ × ℝ) => wedgeC d t q.2 a q.1)
    (f₁ := fun a q => ContinuousLinearMap.toSpanSingleton ℝ (partA d t (a, q)))
    (f₂ := fun a q => diffBR d t (a, q))
    (.of_forall fun v => (wedgeC_hasDerivAt_left ht ht1 v.1 v.2.1 v.2.2).hasFDerivAt)
    (by
      filter_upwards [hU.mem_nhds hp] with v hv
      exact wedgeC_hasFDerivAt_BR ht ht1 v.1 hv)
    ((continuous_toSpanSingleton.comp (partA_continuous ht ht1)).continuousAt)
    ((diffBR_continuous ht ht1).continuousAt)).hasFDerivAt

/-- The wedge probability is continuously differentiable in `(a, b, ρ)`. -/
public theorem wedgeGauss_contDiffOn {d : ℕ} [NeZero d] :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => wedgeGauss d p.1 p.2.1 p.2.2)
      {p | 0 < p.1 ∧ 0 < p.2.1 ∧ |p.2.2| < 1} := by
  rintro p ⟨hp1, hp2, hp3⟩
  obtain ⟨t, h1, h2⟩ := exists_between hp3
  have ht : 0 ≤ t := (abs_nonneg _).trans h1.le
  refine ContDiffAt.contDiffWithinAt (contDiffAt_one_iff.2 ⟨diffABR d t,
    {q : ℝ × ℝ × ℝ | 0 < q.1 ∧ 0 < q.2.1 ∧ |q.2.2| < t}, ?_,
    (diffABR_continuous ht h2).continuousOn, fun q hq => ?_⟩)
  · exact (((isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
        (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd))
          continuous_const))).mem_nhds ⟨hp1, hp2, h1⟩)
  · refine (wedgeC_hasFDerivAt (d := d) ht h2 hq.2.2).congr_of_eventuallyEq ?_
    have hU : IsOpen {q : ℝ × ℝ × ℝ | 0 < q.1 ∧ 0 < q.2.1 ∧ |q.2.2| < t} :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
          (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd)) continuous_const))
    filter_upwards [hU.mem_nhds hq] with v hv
    exact wedgeGauss_eq_wedgeC hv.1.le hv.2.1.le hv.2.2.le h2

end ChromatinGCI
