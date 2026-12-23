-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Proofs.ChiSq
public import ChromatinGCI.Main.PolarA
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Polar coordinates for a pair of correlated Gaussian vectors -/

open MeasureTheory ProbabilityTheory Set Filter Topology

noncomputable section
namespace ChromatinGCI

/-- The moment functions of the first coordinate on the unit sphere:
`M_n(κ) = ∫_{S^{d-1}} θ_0^n e^{κ θ_0} dσ(θ)`. -/
@[expose] public def sphereMoment (d : ℕ) [NeZero d] (n : ℕ) (κ : ℝ) : ℝ :=
  ∫ θ : Metric.sphere (0 : Space d) 1, ((θ : Space d) 0) ^ n * Real.exp (κ * (θ : Space d) 0)
    ∂(volume : Measure (Space d)).toSphere

/-- The joint density of `(‖u‖, ‖v‖)` without its angular factor. -/
@[expose] public def radialKernel (d : ℕ) (ρ r s : ℝ) : ℝ :=
  sphereArea d / (2 * Real.pi) ^ d * r ^ (d - 1) * s ^ (d - 1) * (1 - ρ ^ 2) ^ (-(d : ℝ) / 2) *
    Real.exp (-(r ^ 2 + s ^ 2) / (2 * (1 - ρ ^ 2)))

/-- The conditional density of `v` given `‖u‖ = r`, in terms of `s = ‖v‖` and `q = ⟪u, v⟫`. -/
def condKernel (d : ℕ) (ρ r s q : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) *
    Real.exp (-(s ^ 2 - 2 * ρ * q + ρ ^ 2 * r ^ 2) / (2 * (1 - ρ ^ 2)))

theorem gaussDensity_shift {d : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) (u v : Space d) :
    gaussDensity d ‖(√(1 - ρ ^ 2))⁻¹ • (v - ρ • u)‖ = condKernel d ρ ‖u‖ ‖v‖ (inner ℝ u v) := by
  have hw : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ |>.1, abs_lt.1 hρ |>.2]
  unfold gaussDensity condKernel
  congr 2
  rw [norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hw.le,
    norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
    real_inner_comm]
  field_simp

theorem kernel_identity {d : ℕ} {ρ r s z : ℝ} (hρ : |ρ| < 1) :
    r ^ (d - 1) * (gaussDensity d r * ((√(1 - ρ ^ 2) ^ d)⁻¹ * (s ^ (d - 1) *
      condKernel d ρ r s (r * (s * z)))) * sphereArea d) =
      radialKernel d ρ r s * Real.exp (ρ * r * s / (1 - ρ ^ 2) * z) := by
  have hw : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ |>.1, abs_lt.1 hρ |>.2]
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : (√(1 - ρ ^ 2) ^ d)⁻¹ = (1 - ρ ^ 2) ^ (-(d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hw.le, ← Real.rpow_neg hw.le]
    congr 1; ring
  have h2 : (2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) =
      ((2 * Real.pi) ^ d)⁻¹ := by
    rw [← Real.rpow_add hπ, ← Real.rpow_natCast, ← Real.rpow_neg hπ.le]
    congr 1; ring
  have h3 : Real.exp (-r ^ 2 / 2) *
      Real.exp (-(s ^ 2 - 2 * ρ * (r * (s * z)) + ρ ^ 2 * r ^ 2) / (2 * (1 - ρ ^ 2))) =
      Real.exp (-(r ^ 2 + s ^ 2) / (2 * (1 - ρ ^ 2))) *
        Real.exp (ρ * r * s / (1 - ρ ^ 2) * z) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  unfold gaussDensity condKernel radialKernel
  rw [h1]
  calc _ = (((2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2))) *
        (Real.exp (-r ^ 2 / 2) * Real.exp (-(s ^ 2 - 2 * ρ * (r * (s * z)) + ρ ^ 2 * r ^ 2) /
          (2 * (1 - ρ ^ 2)))) * (sphereArea d * r ^ (d - 1) * s ^ (d - 1) *
            (1 - ρ ^ 2) ^ (-(d : ℝ) / 2)) := by ring
    _ = _ := by rw [h2, h3]; ring

/-- The integral over `v` given `‖u‖ = r`, in polar coordinates. -/
def condInt (d : ℕ) [NeZero d] (ρ : ℝ) (f : ℝ × ℝ × ℝ → ENNReal) (r : ℝ) : ENNReal :=
  ENNReal.ofReal ((√(1 - ρ ^ 2) ^ d)⁻¹) *
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (d - 1)) *
      ∫⁻ θ : Metric.sphere (0 : Space d) 1,
        ENNReal.ofReal (condKernel d ρ r s (r * (s * (θ : Space d) 0))) *
          f (r, s, r * (s * (θ : Space d) 0) / (r * s))
        ∂(volume : Measure (Space d)).toSphere

theorem condKernel_continuous (d : ℕ) (ρ : ℝ) :
    Continuous fun p : ℝ × ℝ × ℝ => condKernel d ρ p.1 p.2.1 p.2.2 := by
  unfold condKernel; fun_prop

public theorem measurable_sphere_coord {d : ℕ} [NeZero d] :
    Measurable fun θ : Metric.sphere (0 : Space d) 1 => (θ : Space d) 0 := by
  have h : Continuous fun θ : Metric.sphere (0 : Space d) 1 => (θ : Space d) 0 := by fun_prop
  exact h.measurable

theorem measurable_condInt {d : ℕ} [NeZero d] (ρ : ℝ) {f : ℝ × ℝ × ℝ → ENNReal}
    (hf : Measurable f) : Measurable (condInt d ρ f) := by
  have hz : Measurable fun q : (ℝ × ℝ) × Metric.sphere (0 : Space d) 1 =>
      q.1.1 * (q.1.2 * (q.2 : Space d) 0) :=
    (measurable_fst.comp measurable_fst).mul ((measurable_snd.comp measurable_fst).mul
      (measurable_sphere_coord.comp measurable_snd))
  have h1 : Measurable fun q : (ℝ × ℝ) × Metric.sphere (0 : Space d) 1 =>
      ENNReal.ofReal (condKernel d ρ q.1.1 q.1.2 (q.1.1 * (q.1.2 * (q.2 : Space d) 0))) *
        f (q.1.1, q.1.2, q.1.1 * (q.1.2 * (q.2 : Space d) 0) / (q.1.1 * q.1.2)) := by
    refine Measurable.mul ?_ (hf.comp ?_)
    · exact ((condKernel_continuous d ρ).measurable.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk hz))).ennreal_ofReal
    · exact (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk
        (hz.div ((measurable_fst.comp measurable_fst).mul (measurable_snd.comp measurable_fst))))
  have h2 := h1.lintegral_prod_right' (ν := (volume : Measure (Space d)).toSphere)
  have h3 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ (d - 1)) *
      ∫⁻ θ : Metric.sphere (0 : Space d) 1,
        ENNReal.ofReal (condKernel d ρ p.1 p.2 (p.1 * (p.2 * (θ : Space d) 0))) *
          f (p.1, p.2, p.1 * (p.2 * (θ : Space d) 0) / (p.1 * p.2))
        ∂(volume : Measure (Space d)).toSphere :=
    ((measurable_snd.pow_const _).ennreal_ofReal).mul h2
  exact (h3.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).const_mul _

theorem measurable_inner_pair {d : ℕ} :
    Measurable fun p : Space d × Space d => (inner ℝ p.1 p.2 : ℝ) := by
  have h : Continuous fun p : Space d × Space d => (inner ℝ p.1 p.2 : ℝ) :=
    continuous_fst.inner continuous_snd
  exact h.measurable

theorem measurable_pairArg {d : ℕ} : Measurable fun p : Space d × Space d =>
    (‖p.1‖, ‖p.2‖, (inner ℝ p.1 p.2 : ℝ) / (‖p.1‖ * ‖p.2‖)) := by
  have h1 : Measurable fun p : Space d × Space d => ‖p.1‖ := measurable_fst.norm
  have h2 : Measurable fun p : Space d × Space d => ‖p.2‖ := measurable_snd.norm
  exact h1.prodMk (h2.prodMk (measurable_inner_pair.div (h1.mul h2)))

theorem measurable_pairFun {d : ℕ} {f : ℝ × ℝ × ℝ → ENNReal} (hf : Measurable f) :
    Measurable fun p : Space d × Space d =>
      f (‖p.1‖, ‖p.2‖, (inner ℝ p.1 p.2 : ℝ) / (‖p.1‖ * ‖p.2‖)) :=
  hf.comp measurable_pairArg

theorem measurable_rotArg {d : ℕ} [NeZero d] (ρ r : ℝ) {f : ℝ × ℝ × ℝ → ENNReal}
    (hf : Measurable f) : Measurable fun v : Space d =>
      ENNReal.ofReal (condKernel d ρ r ‖v‖ (r * v 0)) * f (r, ‖v‖, r * v 0 / (r * ‖v‖)) := by
  have hv : Measurable fun v : Space d => r * v 0 := by
    have : Continuous fun v : Space d => r * v 0 := by fun_prop
    exact this.measurable
  have hn : Measurable fun v : Space d => ‖v‖ := measurable_norm
  have h1 : Measurable fun v : Space d => (r, ‖v‖, r * v 0) :=
    measurable_const.prodMk (hn.prodMk hv)
  have h2 : Measurable fun v : Space d => (r, ‖v‖, r * v 0 / (r * ‖v‖)) :=
    measurable_const.prodMk (hn.prodMk (hv.div (measurable_const.mul hn)))
  exact (((condKernel_continuous d ρ).measurable.comp h1).ennreal_ofReal).mul (hf.comp h2)

public theorem norm_smul_sphere {d : ℕ} {s : ℝ} (hs : 0 < s) (θ : Metric.sphere (0 : Space d) 1) :
    ‖s • (θ : Space d)‖ = s := by
  have hθ : ‖(θ : Space d)‖ = 1 := by simp
  rw [norm_smul, hθ, Real.norm_of_nonneg hs.le, mul_one]

/-- The integrand over `v` after the affine substitution. -/
def shiftFun {d : ℕ} (ρ : ℝ) (f : ℝ × ℝ × ℝ → ENNReal) (u v : Space d) : ENNReal :=
  ENNReal.ofReal (condKernel d ρ ‖u‖ ‖v‖ (inner ℝ u v)) *
    f (‖u‖, ‖v‖, (inner ℝ u v : ℝ) / (‖u‖ * ‖v‖))

theorem measurable_pairFun_right {d : ℕ} {f : ℝ × ℝ × ℝ → ENNReal} (hf : Measurable f)
    (u : Space d) :
    Measurable fun v : Space d => f (‖u‖, ‖v‖, (inner ℝ u v : ℝ) / (‖u‖ * ‖v‖)) := by
  have h1 : Continuous fun v : Space d => (inner ℝ u v : ℝ) := by fun_prop
  have hn : Measurable fun v : Space d => ‖v‖ := measurable_norm
  have h2 : Measurable fun v : Space d => (‖u‖, ‖v‖, (inner ℝ u v : ℝ) / (‖u‖ * ‖v‖)) :=
    measurable_const.prodMk (hn.prodMk (h1.measurable.div (measurable_const.mul hn)))
  exact hf.comp h2

theorem measurable_condKernel_right {d : ℕ} (ρ : ℝ) (u : Space d) :
    Measurable fun v : Space d => condKernel d ρ ‖u‖ ‖v‖ (inner ℝ u v) := by
  have hin : Continuous fun v : Space d => (‖u‖, ‖v‖, (inner ℝ u v : ℝ)) := by fun_prop
  exact ((condKernel_continuous d ρ).comp hin).measurable

theorem measurable_shiftFun {d : ℕ} (ρ : ℝ) {f : ℝ × ℝ × ℝ → ENNReal} (hf : Measurable f)
    (u : Space d) : Measurable (shiftFun ρ f u) :=
  (measurable_condKernel_right ρ u).ennreal_ofReal.mul (measurable_pairFun_right hf u)

theorem shifted_kernel {d : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) {f : ℝ × ℝ × ℝ → ENNReal}
    (hf : Measurable f) (u : Space d) :
    ∫⁻ y, f (‖u‖, ‖ρ • u + √(1 - ρ ^ 2) • y‖,
        (inner ℝ u (ρ • u + √(1 - ρ ^ 2) • y) : ℝ) / (‖u‖ * ‖ρ • u + √(1 - ρ ^ 2) • y‖))
        ∂(stdGaussian (Space d)) =
      ∫⁻ y, shiftFun ρ f u (ρ • u + √(1 - ρ ^ 2) • y) := by
  have hw : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ |>.1, abs_lt.1 hρ |>.2]
  have hc0 : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 hw
  have haffc : Continuous fun y : Space d => ρ • u + √(1 - ρ ^ 2) • y := by fun_prop
  refine (lintegral_stdGaussian _
    ((measurable_pairFun_right hf u).comp haffc.measurable)).trans ?_
  refine lintegral_congr fun y => ?_
  have h := gaussDensity_shift hρ u (ρ • u + √(1 - ρ ^ 2) • y)
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul] at h
  simp only [h, shiftFun, Function.comp_apply]

theorem lintegral_condInt {d : ℕ} [NeZero d] {ρ : ℝ} (hρ : |ρ| < 1) {f : ℝ × ℝ × ℝ → ENNReal}
    (hf : Measurable f) (u : Space d) :
    ∫⁻ y, f (‖u‖, ‖ρ • u + √(1 - ρ ^ 2) • y‖,
        (inner ℝ u (ρ • u + √(1 - ρ ^ 2) • y) : ℝ) / (‖u‖ * ‖ρ • u + √(1 - ρ ^ 2) • y‖))
        ∂(stdGaussian (Space d)) = condInt d ρ f ‖u‖ := by
  have hw : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ |>.1, abs_lt.1 hρ |>.2]
  have hc0 : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 hw
  rw [shifted_kernel hρ hf u, lintegral_affine hc0 _ _ (measurable_shiftFun ρ hf u)]
  unfold shiftFun
  rw [lintegral_rotate u
    (fun s q => ENNReal.ofReal (condKernel d ρ ‖u‖ s q) * f (‖u‖, s, q / (‖u‖ * s))),
    lintegral_polar _ (measurable_rotArg ρ ‖u‖ hf)]
  unfold condInt
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  simp only [norm_smul_sphere hs, PiLp.smul_apply, smul_eq_mul]

theorem radial_step {d : ℕ} [NeZero d] {ρ : ℝ} (hρ : |ρ| < 1) {f : ℝ × ℝ × ℝ → ENNReal}
    {r : ℝ} (hr0 : 0 < r) :
    ENNReal.ofReal (r ^ (d - 1)) * ∫⁻ θ : Metric.sphere (0 : Space d) 1,
      ENNReal.ofReal (gaussDensity d ‖r • (θ : Space d)‖) * condInt d ρ f ‖r • (θ : Space d)‖
        ∂(volume : Measure (Space d)).toSphere =
      ∫⁻ s in Ioi (0 : ℝ),
        ∫⁻ θ : Metric.sphere (0 : Space d) 1, f (r, s, (θ : Space d) 0) *
          ENNReal.ofReal (radialKernel d ρ r s *
            Real.exp (ρ * r * s / (1 - ρ ^ 2) * (θ : Space d) 0))
          ∂(volume : Measure (Space d)).toSphere := by
  have hσ : (volume : Measure (Space d)).toSphere univ = ENNReal.ofReal (sphereArea d) := by
    rw [sphereArea, ofReal_measureReal]
  simp only [norm_smul_sphere hr0, lintegral_const, hσ, condInt]
  rw [show ∀ a b c e x : ENNReal, a * (b * (c * x) * e) = (a * b * c * e) * x by
    intros; ring, ← lintegral_const_mul' _ _ (by finiteness)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs0 : (0 : ℝ) < s := hs
  rw [← mul_assoc, ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_congr fun θ => ?_
  have hz : r * (s * (θ : Space d) 0) / (r * s) = (θ : Space d) 0 := by field_simp
  rw [hz, ← kernel_identity hρ, ← mul_assoc, mul_comm (f _)]
  congr 1
  have hk : 0 ≤ condKernel d ρ r s (r * (s * (θ : Space d) 0)) := by unfold condKernel; positivity
  have hg := (gaussDensity_pos d r).le
  have hA : 0 ≤ sphereArea d := measureReal_nonneg
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Polar coordinates for the pair `(u, v)`, `v = ρ u + √(1-ρ²) w`: the law of `‖u‖`, `‖v‖` and the
cosine of their angle. -/
public theorem lintegral_pair_polar {d : ℕ} [NeZero d] {ρ : ℝ} (hρ : |ρ| < 1)
    (f : ℝ × ℝ × ℝ → ENNReal) (hf : Measurable f) :
    ∫⁻ p, f (‖p.1‖, ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖,
        inner ℝ p.1 (ρ • p.1 + √(1 - ρ ^ 2) • p.2) /
          (‖p.1‖ * ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖))
        ∂((stdGaussian (Space d)).prod (stdGaussian (Space d))) =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        ∫⁻ θ : Metric.sphere (0 : Space d) 1, f (r, s, (θ : Space d) 0) *
          ENNReal.ofReal (radialKernel d ρ r s *
            Real.exp (ρ * r * s / (1 - ρ ^ 2) * (θ : Space d) 0))
          ∂(volume : Measure (Space d)).toSphere := by
  have hw : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ |>.1, abs_lt.1 hρ |>.2]
  have haffc : Continuous fun p : Space d × Space d => (p.1, ρ • p.1 + √(1 - ρ ^ 2) • p.2) := by
    fun_prop
  have hmn : Measurable fun u : Space d => condInt d ρ f ‖u‖ :=
    (measurable_condInt (d := d) ρ hf).comp measurable_norm
  have hgn : Measurable fun u : Space d => ENNReal.ofReal (gaussDensity d ‖u‖) :=
    ((gaussDensity_continuous d).measurable.comp measurable_norm).ennreal_ofReal
  have hall := (measurable_pairFun hf).comp haffc.measurable
  refine (lintegral_prod _ hall.aemeasurable).trans ?_
  refine (lintegral_congr (lintegral_condInt hρ hf)).trans ?_
  rw [lintegral_stdGaussian _ hmn]
  refine (lintegral_polar _ (hgn.mul hmn)).trans ?_
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  exact radial_step hρ hr

theorem sphere_integrand_continuous {d : ℕ} [NeZero d] (n : ℕ) :
    Continuous fun p : ℝ × Metric.sphere (0 : Space d) 1 =>
      ((p.2 : Space d) 0) ^ n * Real.exp (p.1 * (p.2 : Space d) 0) := by
  fun_prop

/-- The moment functions are continuous. -/
public theorem sphereMoment_continuous {d : ℕ} [NeZero d] (n : ℕ) :
    Continuous (sphereMoment d n) := by
  have h := continuous_parametric_integral_of_continuous
    (μ := (volume : Measure (Space d)).toSphere) (s := univ)
    (f := fun (κ : ℝ) (θ : Metric.sphere (0 : Space d) 1) =>
      ((θ : Space d) 0) ^ n * Real.exp (κ * (θ : Space d) 0))
    (sphere_integrand_continuous n) isCompact_univ
  rw [Measure.restrict_univ] at h
  exact h

/-- The integrand of a moment function is integrable. -/
public theorem sphereMoment_integrable {d : ℕ} [NeZero d] (n : ℕ) (κ : ℝ) :
    Integrable (fun θ : Metric.sphere (0 : Space d) 1 =>
      ((θ : Space d) 0) ^ n * Real.exp (κ * (θ : Space d) 0))
      (volume : Measure (Space d)).toSphere := by
  have h : Continuous fun θ : Metric.sphere (0 : Space d) 1 =>
      ((θ : Space d) 0) ^ n * Real.exp (κ * (θ : Space d) 0) := by fun_prop
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

public theorem sphereMoment_zero_nonneg {d : ℕ} [NeZero d] (κ : ℝ) : 0 ≤ sphereMoment d 0 κ :=
  integral_nonneg fun θ => by positivity

public theorem radialKernel_nonneg {d : ℕ} {ρ r s : ℝ} (hρ : |ρ| < 1) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ radialKernel d ρ r s := by
  have hw : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ |>.1, abs_lt.1 hρ |>.2]
  have hA : 0 ≤ sphereArea d := measureReal_nonneg
  unfold radialKernel
  positivity

public theorem wedgeDensity_continuous {d : ℕ} [NeZero d] (ρ : ℝ) :
    Continuous fun p : ℝ × ℝ => radialKernel d ρ p.1 p.2 *
      sphereMoment d 0 (ρ * p.1 * p.2 / (1 - ρ ^ 2)) := by
  refine Continuous.mul ?_ ((sphereMoment_continuous 0).comp (by fun_prop))
  unfold radialKernel
  fun_prop

theorem ofReal_interval {h : ℝ → ℝ} (hc : Continuous h) {b : ℝ} (hb : 0 ≤ b)
    (h0 : ∀ s, 0 ≤ s → 0 ≤ h s) :
    ENNReal.ofReal (∫ s in (0 : ℝ)..b, h s) = ∫⁻ s in Ioc 0 b, ENNReal.ofReal (h s) := by
  rw [intervalIntegral.integral_of_le hb]
  refine ofReal_integral_eq_lintegral_ofReal ?_ ?_
  · exact (hc.integrableOn_Icc (a := 0) (b := b)).mono_set Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact h0 s hs.1.le

/-- The wedge probability as a double integral over the two radii. -/
public theorem wedgeGauss_eq_integral {d : ℕ} [NeZero d] {a b ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hρ : |ρ| < 1) :
    wedgeGauss d a b ρ = ∫ r in (0 : ℝ)..a, ∫ s in (0 : ℝ)..b,
      radialKernel d ρ r s * sphereMoment d 0 (ρ * r * s / (1 - ρ ^ 2)) := by
  have hc := wedgeDensity_continuous (d := d) ρ
  have h0 : ∀ r s, 0 ≤ r → 0 ≤ s → 0 ≤ radialKernel d ρ r s *
      sphereMoment d 0 (ρ * r * s / (1 - ρ ^ 2)) := fun r s hr hs =>
    mul_nonneg (radialKernel_nonneg hρ hr hs) (sphereMoment_zero_nonneg _)
  have hin : Continuous fun r => ∫ s in (0 : ℝ)..b, radialKernel d ρ r s *
      sphereMoment d 0 (ρ * r * s / (1 - ρ ^ 2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 b
  have hin0 : ∀ r, 0 ≤ r → 0 ≤ ∫ s in (0 : ℝ)..b, radialKernel d ρ r s *
      sphereMoment d 0 (ρ * r * s / (1 - ρ ^ 2)) := fun r hr =>
    intervalIntegral.integral_nonneg hb fun s hs => h0 r s hr hs.1
  have key : (((stdGaussian (Space d)).prod (stdGaussian (Space d)))
      {p | ‖p.1‖ ≤ a ∧ ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ ≤ b}) =
      ENNReal.ofReal (∫ r in (0 : ℝ)..a, ∫ s in (0 : ℝ)..b,
        radialKernel d ρ r s * sphereMoment d 0 (ρ * r * s / (1 - ρ ^ 2))) := by
    have hS : MeasurableSet {q : ℝ × ℝ × ℝ | q.1 ≤ a ∧ q.2.1 ≤ b} :=
      (measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const)
    have hSp : MeasurableSet {p : Space d × Space d |
        ‖p.1‖ ≤ a ∧ ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ ≤ b} := by
      have h1 : Continuous fun p : Space d × Space d => ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ := by
        fun_prop
      exact (measurableSet_le measurable_fst.norm measurable_const).inter
        (measurableSet_le h1.measurable measurable_const)
    have h := lintegral_pair_polar (d := d) hρ
      ({q : ℝ × ℝ × ℝ | q.1 ≤ a ∧ q.2.1 ≤ b}.indicator fun _ => 1)
      (measurable_const.indicator hS)
    rw [← lintegral_indicator_one hSp]
    refine Eq.trans ?_ (h.trans ?_)
    · rfl
    · rw [ofReal_interval hin ha hin0, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun r => ?_
      by_cases hr : r ∈ Ioc 0 a
      · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr.1), indicator_of_mem hr,
          ofReal_interval (h := fun s => radialKernel d ρ r s *
            sphereMoment d 0 (ρ * r * s / (1 - ρ ^ 2)))
            (hc.comp (Continuous.prodMk_right r)) hb fun s hs => h0 r s hr.1.le hs,
          ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr fun s => ?_
        by_cases hs : s ∈ Ioc 0 b
        · rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs.1), indicator_of_mem hs]
          have e : ∀ θ : Metric.sphere (0 : Space d) 1,
              ({q : ℝ × ℝ × ℝ | q.1 ≤ a ∧ q.2.1 ≤ b}.indicator (fun _ => (1 : ENNReal)))
                (r, s, (θ : Space d) 0) = 1 := fun θ => indicator_of_mem (by exact ⟨hr.2, hs.2⟩) _
          simp only [e, one_mul]
          rw [← ofReal_integral_eq_lintegral_ofReal, integral_const_mul]
          · simp [sphereMoment]
          · have := (sphereMoment_integrable (d := d) 0 (ρ * r * s / (1 - ρ ^ 2))).const_mul
              (radialKernel d ρ r s)
            simpa using this
          · exact .of_forall fun θ => mul_nonneg (radialKernel_nonneg hρ hr.1.le hs.1.le)
              (Real.exp_pos _).le
        · rw [indicator_of_notMem hs]
          by_cases hs1 : 0 < s
          · rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs1)]
            have hsb : ¬ s ≤ b := fun h => hs ⟨hs1, h⟩
            simp [indicator, hsb]
          · rw [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs1)]
      · rw [indicator_of_notMem hr]
        by_cases hr1 : 0 < r
        · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr1)]
          have hra : ¬ r ≤ a := fun h => hr ⟨hr1, h⟩
          simp [indicator, hra]
        · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr1)]
  rw [wedgeGauss, measureReal_def, key, ENNReal.toReal_ofReal]
  exact intervalIntegral.integral_nonneg ha fun r hr => hin0 r hr.1

/-- The area of the unit sphere is `2 π^{d/2} / Γ(d/2)`. -/
public theorem sphereArea_eq {d : ℕ} (hd : 1 ≤ d) :
    sphereArea d = 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sphereArea, Measure.toSphere_real_apply_univ, finrank_euclideanSpace, Fintype.card_fin,
    measureReal_def, EuclideanSpace.volume_ball, Fintype.card_fin]
  rw [ENNReal.toReal_mul, ← ENNReal.ofReal_pow zero_le_one, one_pow, ENNReal.ofReal_one,
    ENNReal.toReal_one, one_mul, ENNReal.toReal_ofReal (by positivity),
    Real.Gamma_add_one (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul Real.pi_pos.le]
  have h1 : (1 / 2 : ℝ) * d = d / 2 := by ring
  rw [h1]
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (d : ℝ) / 2 by positivity)
  field_simp

/-- Split off the first coordinate. -/
theorem lintegral_split {n : ℕ} (G : ℝ × ℝ → ENNReal) (hG : Measurable G) :
    ∫⁻ x : Space (n + 1), G (x 0, ‖x‖) = ∫⁻ t : ℝ, ∫⁻ y : Space n, G (t, √(t ^ 2 + ‖y‖ ^ 2)) := by
  have hF : Measurable fun x : Space (n + 1) => G (x 0, ‖x‖) := by
    have h : Continuous fun x : Space (n + 1) => (x 0, ‖x‖) := by fun_prop
    exact hG.comp h.measurable
  have e1 := (PiLp.volume_preserving_toLp (Fin (n + 1))).lintegral_comp hF
  have e2 := ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm _).lintegral_comp
    (hF.comp (PiLp.volume_preserving_toLp (Fin (n + 1))).measurable)
  rw [← e1]
  refine e2.symm.trans ?_
  have hnorm : ∀ (t : ℝ) (w : Fin n → ℝ),
      ‖(WithLp.toLp 2 (Fin.cons t w : Fin (n + 1) → ℝ) : Space (n + 1))‖ =
        √(t ^ 2 + ‖(WithLp.toLp 2 w : Space n)‖ ^ 2) := by
    intro t w
    rw [EuclideanSpace.norm_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    simp
  have hcons : ∀ p : ℝ × (Fin n → ℝ),
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p) =
        (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ) := by
    intro p
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hm : Measurable fun p : ℝ × (Fin n → ℝ) =>
      G (p.1, √(p.1 ^ 2 + ‖(WithLp.toLp 2 p.2 : Space n)‖ ^ 2)) := by
    have h : Continuous fun p : ℝ × (Fin n → ℝ) =>
        (p.1, √(p.1 ^ 2 + ‖(WithLp.toLp 2 p.2 : Space n)‖ ^ 2)) := by fun_prop
    exact hG.comp h.measurable
  calc _ = ∫⁻ p : ℝ × (Fin n → ℝ), G (p.1, √(p.1 ^ 2 + ‖(WithLp.toLp 2 p.2 : Space n)‖ ^ 2)) := by
        refine lintegral_congr fun p => ?_
        simp only [Function.comp_apply, hcons, hnorm]
        simp
    _ = _ := by
        rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
        refine lintegral_congr fun t => ?_
        have hmt : Measurable fun y : Space n => G (t, √(t ^ 2 + ‖y‖ ^ 2)) := by
          have h : Continuous fun y : Space n => (t, √(t ^ 2 + ‖y‖ ^ 2)) := by fun_prop
          exact hG.comp h.measurable
        exact (PiLp.volume_preserving_toLp (Fin n)).lintegral_comp hmt

/-- The radial weight of the standard Gaussian law in polar coordinates. -/
@[expose] public def radialMass (n : ℕ) : ENNReal :=
  ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) * ENNReal.ofReal (Real.exp (-r ^ 2 / 2))

public theorem radialMass_ne_zero (n : ℕ) : radialMass n ≠ 0 := by
  have hm : Measurable fun r : ℝ => ENNReal.ofReal (r ^ n) * ENNReal.ofReal (Real.exp (-r ^ 2 / 2)) := by
    fun_prop
  rw [radialMass, ne_eq, lintegral_eq_zero_iff hm]
  intro h
  have h1 : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), False := by
    filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with r hr hr0
    have hr0' : (0 : ℝ) < r := hr0
    have : 0 < ENNReal.ofReal (r ^ n) * ENNReal.ofReal (Real.exp (-r ^ 2 / 2)) :=
      ENNReal.mul_pos (by positivity) (by positivity)
    exact this.ne' hr
  rw [ae_iff] at h1
  simp at h1

public theorem radialMass_ne_top (n : ℕ) : radialMass n ≠ ⊤ := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := (n : ℝ))
    (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)).integrableOn (s := Ioi (0 : ℝ))
  have h2 := h.lintegral_lt_top
  refine (lt_of_le_of_lt (le_of_eq ?_) h2).ne
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : (0 : ℝ) < r := hr
  rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_natCast]
  congr 3
  ring

public theorem sphere_side {n : ℕ} (g : ℝ → ENNReal) (hg : Measurable g) :
    ∫⁻ x : Space (n + 1), g (x 0 / ‖x‖) * ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2)) =
      radialMass n * ∫⁻ θ : Metric.sphere (0 : Space (n + 1)) 1, g ((θ : Space (n + 1)) 0)
        ∂(volume : Measure (Space (n + 1))).toSphere := by
  have hm : Measurable fun x : Space (n + 1) =>
      g (x 0 / ‖x‖) * ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2)) := by
    have h0 : Continuous fun x : Space (n + 1) => x 0 := by fun_prop
    exact (hg.comp (h0.measurable.div measurable_norm)).mul
      ((by fun_prop : Continuous fun x : Space (n + 1) => Real.exp (-‖x‖ ^ 2 / 2)).measurable
        |>.ennreal_ofReal)
  have hgθ : Measurable fun θ : Metric.sphere (0 : Space (n + 1)) 1 => g ((θ : Space (n + 1)) 0) :=
    hg.comp measurable_sphere_coord
  have hr : Measurable fun r : ℝ => ENNReal.ofReal (r ^ n) * ENNReal.ofReal (Real.exp (-r ^ 2 / 2)) := by
    fun_prop
  rw [lintegral_polar _ hm, radialMass, ← lintegral_mul_const _ hr]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : (0 : ℝ) < r := hr
  have e : ∀ θ : Metric.sphere (0 : Space (n + 1)) 1,
      (r • (θ : Space (n + 1))) 0 / r = (θ : Space (n + 1)) 0 := by
    intro θ
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp
  simp only [norm_smul_sphere hr0, e, Nat.add_sub_cancel]
  rw [lintegral_mul_const _ hgθ]
  ring

theorem plane_side {n : ℕ} [NeZero n] (g : ℝ → ENNReal) (hg : Measurable g) :
    ∫⁻ x : Space (n + 1), g (x 0 / ‖x‖) * ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2)) =
      radialMass n * (ENNReal.ofReal (sphereArea n) *
        ∫⁻ φ in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin φ ^ (n - 1)) * g (Real.cos φ)) := by
  have hσ : (volume : Measure (Space n)).toSphere univ = ENNReal.ofReal (sphereArea n) := by
    rw [sphereArea, ofReal_measureReal]
  have hG : Measurable fun q : ℝ × ℝ => g (q.1 / q.2) * ENNReal.ofReal (Real.exp (-q.2 ^ 2 / 2)) :=
    (hg.comp (measurable_fst.div measurable_snd)).mul (by fun_prop)
  rw [lintegral_split (fun q : ℝ × ℝ => g (q.1 / q.2) * ENNReal.ofReal (Real.exp (-q.2 ^ 2 / 2))) hG]
  -- polar coordinates in the last `n` coordinates
  set F : ℝ × ℝ → ENNReal := fun p => (Ioi (0 : ℝ)).indicator (fun q => ENNReal.ofReal (q ^ (n - 1)) *
    (g (p.1 / √(p.1 ^ 2 + q ^ 2)) * ENNReal.ofReal (Real.exp (-√(p.1 ^ 2 + q ^ 2) ^ 2 / 2)) *
      ENNReal.ofReal (sphereArea n))) p.2 with hF
  have hFm : Measurable F := by
    have hs : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioi (0 : ℝ)} := measurable_snd measurableSet_Ioi
    have hsq : Measurable fun p : ℝ × ℝ => √(p.1 ^ 2 + p.2 ^ 2) := by fun_prop
    have hb : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ (n - 1)) *
        (g (p.1 / √(p.1 ^ 2 + p.2 ^ 2)) * ENNReal.ofReal (Real.exp (-√(p.1 ^ 2 + p.2 ^ 2) ^ 2 / 2)) *
          ENNReal.ofReal (sphereArea n)) := by
      refine Measurable.mul (by fun_prop) (Measurable.mul (Measurable.mul ?_ (by fun_prop))
        measurable_const)
      exact hg.comp (measurable_fst.div hsq)
    exact hb.indicator hs
  have e1 : ∀ t : ℝ, ∫⁻ y : Space n, g (t / √(t ^ 2 + ‖y‖ ^ 2)) *
      ENNReal.ofReal (Real.exp (-√(t ^ 2 + ‖y‖ ^ 2) ^ 2 / 2)) = ∫⁻ q, F (t, q) := by
    intro t
    have hmy : Measurable fun y : Space n => g (t / √(t ^ 2 + ‖y‖ ^ 2)) *
        ENNReal.ofReal (Real.exp (-√(t ^ 2 + ‖y‖ ^ 2) ^ 2 / 2)) := by
      have h : Continuous fun y : Space n => (t, √(t ^ 2 + ‖y‖ ^ 2)) := by fun_prop
      exact hG.comp h.measurable
    rw [lintegral_polar _ hmy, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun q => ?_
    simp only [hF, indicator]
    split_ifs with hq
    · simp only [norm_smul_sphere hq, lintegral_const, hσ]
    · rfl
  simp only
  rw [lintegral_congr e1, ← lintegral_prod _ hFm.aemeasurable, ← Measure.volume_eq_prod,
    ← lintegral_comp_polarCoord_symm]
  have hset : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  have hsymm : ∀ p : ℝ × ℝ, polarCoord.symm p = (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := fun _ => rfl
  set W : ℝ → ENNReal := fun φ => (Ioo 0 Real.pi).indicator
    (fun φ => ENNReal.ofReal (Real.sin φ ^ (n - 1)) * g (Real.cos φ)) φ with hW
  have hWm : Measurable W := by
    refine Measurable.indicator ?_ measurableSet_Ioo
    exact Measurable.mul (by fun_prop) (hg.comp Real.measurable_cos)
  have e2 : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • F (polarCoord.symm p) =
      (ENNReal.ofReal (p.1 ^ n) * ENNReal.ofReal (Real.exp (-p.1 ^ 2 / 2))) *
        (ENNReal.ofReal (sphereArea n) * W p.2) := by
    rintro ⟨r, φ⟩ hp
    rw [hset] at hp
    obtain ⟨hr, hφ1, hφ2⟩ := hp
    have hr0 : (0 : ℝ) < r := hr
    have hsq : √((r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2) = r := by
      rw [show (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 by
        nlinarith [Real.sin_sq_add_cos_sq φ], Real.sqrt_sq hr0.le]
    simp only [hsymm, hF, hW, indicator, smul_eq_mul, hsq]
    simp only at hφ1 hφ2
    by_cases hφ : 0 < φ
    · have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ hφ2
      have h1 : r * Real.sin φ ∈ Ioi (0 : ℝ) := mul_pos hr0 hsin
      have h2 : r * Real.cos φ / r = Real.cos φ := by field_simp
      rw [if_pos h1, if_pos ⟨hφ, hφ2⟩, h2, mul_pow, ENNReal.ofReal_mul (by positivity)]
      have h3 : ENNReal.ofReal (r ^ n) = ENNReal.ofReal r * ENNReal.ofReal (r ^ (n - 1)) := by
        rw [← ENNReal.ofReal_mul hr0.le, mul_comm, pow_sub_one_mul (NeZero.ne n)]
      rw [h3]
      ring
    · have hsin : Real.sin φ ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hφ) hφ1.le
      have h1 : r * Real.sin φ ∉ Ioi (0 : ℝ) :=
        not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hr0.le hsin)
      rw [if_neg h1, if_neg (fun h : φ ∈ Ioo 0 Real.pi => hφ h.1)]
      simp
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet e2, hset, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod_mul
      (f := fun r : ℝ => ENNReal.ofReal (r ^ n) * ENNReal.ofReal (Real.exp (-r ^ 2 / 2)))
      (g := fun φ : ℝ => ENNReal.ofReal (sphereArea n) * W φ)
      (by fun_prop) (hWm.const_mul _).aemeasurable, lintegral_const_mul _ hWm]
  congr 2
  rw [hW, setLIntegral_indicator measurableSet_Ioo]
  congr 2
  exact inter_eq_left.2 (Ioo_subset_Ioo_left (by linarith [Real.pi_pos]))

theorem cos_substitution {n : ℕ} [NeZero n] (g : ℝ → ENNReal) :
    ∫⁻ z in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - z ^ 2) ^ (((n + 1 : ℕ) - 3 : ℝ) / 2)) * g z =
      ∫⁻ φ in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin φ ^ (n - 1)) * g (Real.cos φ) := by
  have hinj : InjOn Real.cos (Ioo 0 Real.pi) := Real.injOn_cos.mono Ioo_subset_Icc_self
  have hpi := Real.pi_pos
  have him : Real.cos '' Ioo 0 Real.pi = Ioo (-1) 1 := by
    ext z
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      have h1 := Real.strictAntiOn_cos (left_mem_Icc.2 hpi.le) ⟨hφ.1.le, hφ.2.le⟩ hφ.1
      have h2 := Real.strictAntiOn_cos ⟨hφ.1.le, hφ.2.le⟩ (right_mem_Icc.2 hpi.le) hφ.2
      rw [Real.cos_zero] at h1
      rw [Real.cos_pi] at h2
      exact ⟨h2, h1⟩
    · intro hz
      exact ⟨Real.arccos z, ⟨Real.arccos_pos.2 hz.2, Real.arccos_lt_pi.2 hz.1⟩,
        Real.cos_arccos hz.1.le hz.2.le⟩
  rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun φ _ => (Real.hasDerivAt_cos φ).hasDerivWithinAt) hinj]
  refine setLIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_neg, abs_of_pos hsin]
  congr 2
  rw [← Real.sin_sq, ← Real.rpow_natCast (Real.sin φ) 2, ← Real.rpow_mul hsin.le]
  nth_rewrite 1 [← Real.rpow_one (Real.sin φ)]
  rw [← Real.rpow_add hsin, ← Real.rpow_natCast]
  congr 1
  rw [Nat.cast_pred (Nat.pos_of_ne_zero (NeZero.ne n))]
  push_cast
  ring

/-- The law of the first coordinate on the unit sphere of `ℝ^d`, `d ≥ 2`, has the density
`ω_{d-1} (1 - z²)^{(d-3)/2}` on `(-1, 1)`. -/
public theorem sphere_coord_law {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    ((volume : Measure (Space d)).toSphere).map
        (fun θ : Metric.sphere (0 : Space d) 1 => (θ : Space d) 0) =
      (volume.restrict (Ioo (-1 : ℝ) 1)).withDensity fun z =>
        ENNReal.ofReal (sphereArea (d - 1) * (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  haveI : NeZero n := ⟨by omega⟩
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg measurable_sphere_coord, lintegral_withDensity_eq_lintegral_mul _
    (by fun_prop) hg]
  have h := (sphere_side (n := n) g hg).symm.trans (plane_side g hg)
  have h2 := (ENNReal.mul_right_inj (radialMass_ne_zero n) (radialMass_ne_top n)).1 h
  refine h2.trans ?_
  rw [← cos_substitution, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply, Nat.add_sub_cancel]
  have hA : 0 ≤ sphereArea n := measureReal_nonneg
  rw [ENNReal.ofReal_mul hA, mul_assoc]

public theorem sphereArea_pos {d : ℕ} (hd : 1 ≤ d) : 0 < sphereArea d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (d : ℝ) / 2 by positivity)
  rw [sphereArea_eq hd]
  positivity

public theorem sphereArea_one : sphereArea 1 = 2 := by
  rw [sphereArea_eq le_rfl, Nat.cast_one, Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  have : (0 : ℝ) < Real.pi ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos Real.pi_pos _
  field_simp

public theorem sphereArea_two : sphereArea 2 = 2 * Real.pi := by
  rw [sphereArea_eq (by norm_num)]
  norm_num [Real.Gamma_one]

public theorem sphereArea_three : sphereArea 3 = 4 * Real.pi := by
  have h : ((3 : ℕ) : ℝ) / 2 = 1 / 2 + 1 := by norm_num
  rw [sphereArea_eq (by norm_num), h, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  have : (0 : ℝ) < Real.pi ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos Real.pi_pos _
  field_simp
  norm_num

end ChromatinGCI
