-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Main.Resample
public import ChromatinGCI.Main.ClipCount
public import ChromatinGCI.Main.NestedSampling
public import ChromatinGCI.Main.Quantile
public import ChromatinGCI.Proofs.Realizable
public import ChromatinGCI.Proofs.Spectral
public import ChromatinGCI.Proofs.ThreeLoci
public import ChromatinGCI.Proofs.ChiSq

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Theorem 3(3): a negative plug-in eigenvalue is no evidence against a Gaussian polymer -/

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped BoundedContinuousFunction ContDiff

noncomputable section
namespace ChromatinGCI

/-- The rank-one covariance corresponding to the coefficients `(-1, 0, 1)`. -/
private def negativeExampleCov : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, -1; 0, 0, 0; -1, 0, 1]

private lemma negativeExampleCov_posSemidef :
    negativeExampleCov.PosSemidef := by
  classical
  constructor
  · change Matrix.conjTranspose negativeExampleCov = negativeExampleCov
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [negativeExampleCov, Matrix.conjTranspose_apply]
  · intro x
    simp [Finsupp.sum_fintype, negativeExampleCov, Fin.sum_univ_succ] <;>
      nlinarith [sq_nonneg (x 0 - x 2)]

private lemma negativeExampleCov_pairVar_pos (i j : Fin 3) (hij : i ≠ j) :
    0 < pairVar negativeExampleCov i j := by
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact (hij rfl).elim
    | norm_num [negativeExampleCov, pairVar]

private lemma negativeExample_chiSqCDF_mem {d : ℕ} (hd : 1 ≤ d)
    {t : ℝ} (ht : 0 < t) :
    chiSqCDF d t ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · have h := chiSqCDF_lt hd (le_refl (0 : ℝ)) ht
    rw [chiSqCDF_eq_zero_of_nonpos hd (le_refl (0 : ℝ))] at h
    exact h
  · exact lt_of_lt_of_le
      (chiSqCDF_lt hd ht.le (by linarith : t < t + 1))
      (chiSqCDF_le_one (t + 1))

private lemma negativeExample_pairProb_mem {d : ℕ} (hd : 1 ≤ d)
    (R : ℝ) (hR : 0 < R) {μ : Measure (Config 3 d)}
    (hμ : IsIsoGaussian μ negativeExampleCov) (i j : Fin 3) (hij : i ≠ j) :
    pairProb μ i j R ∈ Ioo (0 : ℝ) 1 := by
  have hv := negativeExampleCov_pairVar_pos i j hij
  rw [pairProb_eq_chiSqCDF hμ hR hv]
  exact negativeExample_chiSqCDF_mem hd (div_pos (sq_pos_of_pos hR) hv)

/-- There is strictly positive probability between the two contact thresholds. -/
private lemma negativeExample_pairProb_far_lt_near {d : ℕ} (hd : 1 ≤ d)
    (R : ℝ) (hR : 0 < R) {μ : Measure (Config 3 d)}
    (hμ : IsIsoGaussian μ negativeExampleCov) :
    pairProb μ 0 2 R < pairProb μ 0 1 R := by
  rw [pairProb_eq_chiSqCDF hμ hR
      (negativeExampleCov_pairVar_pos 0 2 (by decide)),
    pairProb_eq_chiSqCDF hμ hR
      (negativeExampleCov_pairVar_pos 0 1 (by decide))]
  norm_num [negativeExampleCov, pairVar]
  exact chiSqCDF_lt hd (by nlinarith [sq_nonneg R])
    (by nlinarith [sq_pos_of_pos hR])

private lemma negativeExample_quantile {d : ℕ} (hd : 1 ≤ d)
    (R : ℝ) (hR : 0 < R) {μ : Measure (Config 3 d)}
    (hμ : IsIsoGaussian μ negativeExampleCov) (i j : Fin 3) (hij : i ≠ j) :
    chiSqInv d (pairProb μ i j R) = R ^ 2 / pairVar negativeExampleCov i j := by
  have hP := negativeExample_pairProb_mem hd R hR hμ i j hij
  have hq := chiSq_quantile_spec hd hP
  exact (quantile_eq hd hμ hR hP.2 hq.1 hq.2.1).2

/-- The population value of the scalar contrast used in the delta method is zero. -/
private lemma negativeExample_population_contrast {d : ℕ} (hd : 1 ≤ d)
    (R : ℝ) (hR : 0 < R) {μ : Measure (Config 3 d)}
    (hμ : IsIsoGaussian μ negativeExampleCov) :
    4 * (chiSqInv d (pairProb μ 0 1 R))⁻¹ -
      (chiSqInv d (pairProb μ 0 2 R))⁻¹ = 0 := by
  have h01 := negativeExample_quantile hd R hR hμ 0 1 (by decide)
  have h02 := negativeExample_quantile hd R hR hμ 0 2 (by decide)
  norm_num [negativeExampleCov, pairVar] at h01 h02
  rw [h01, h02]
  simp [inv_div, div_eq_mul_inv]

/-- Derivative of the reciprocal quantile on the interior probability interval. -/
private def negativeExample_distSlope (d : ℕ) (p : ℝ) : ℝ :=
  -((chiSqInv d p) ^ 2)⁻¹ * (chiSqPDF d (chiSqInv d p))⁻¹

set_option backward.isDefEq.respectTransparency false in
private lemma negativeExample_invQuantile_strictDeriv {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasStrictDerivAt (fun t => (chiSqInv d t)⁻¹)
      (negativeExample_distSlope d p) p := by
  have hspec := chiSq_quantile_spec hd hp
  have hqcd : ContDiffAt ℝ ∞ (chiSqInv d) p :=
    (chiSqInv_contDiffOn hd).contDiffAt (isOpen_Ioo.mem_nhds hp)
  have hqder : HasDerivAt (chiSqInv d) (deriv (chiSqInv d) p) p :=
    (hqcd.differentiableAt (by simp)).hasDerivAt
  have heq :
      (fun t => chiSqCDF d (chiSqInv d t)) =ᶠ[𝓝 p] (fun t : ℝ => t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with t ht
    exact (chiSq_quantile_spec hd ht).2.1
  have hidentity :
      HasDerivAt (fun t => chiSqCDF d (chiSqInv d t)) 1 p := by
    first
    | exact (hasDerivAt_id p).congr_of_eventuallyEq heq
    | exact (hasDerivAt_id p).congr_of_eventuallyEq heq.symm
  have hchain := (chiSqCDF_hasDerivAt hd hspec.1).comp p hqder
  have hmul :
      chiSqPDF d (chiSqInv d p) * deriv (chiSqInv d) p = 1 :=
    hchain.unique hidentity
  have hfpos : 0 < chiSqPDF d (chiSqInv d p) :=
    chiSqPDF_pos hd hspec.1
  have hderiv :
      deriv (chiSqInv d) p = (chiSqPDF d (chiSqInv d p))⁻¹ := by
    apply mul_left_cancel₀ hfpos.ne'
    rw [mul_inv_cancel₀ hfpos.ne']
    exact hmul
  have hstrict :
      HasStrictDerivAt (chiSqInv d) (deriv (chiSqInv d) p) p :=
    hqcd.hasStrictDerivAt (by simp)
  rw [hderiv] at hstrict
  simpa only [negativeExample_distSlope, Function.comp_def] using
    (hasStrictDerivAt_inv hspec.1.ne').comp p hstrict

private lemma negativeExample_distSlope_neg {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    negativeExample_distSlope d p < 0 := by
  have hq := (chiSq_quantile_spec hd hp).1
  have hf := chiSqPDF_pos hd hq
  unfold negativeExample_distSlope
  rw [neg_mul]
  exact neg_lt_zero.mpr
    (mul_pos (inv_pos.mpr (sq_pos_of_pos hq)) (inv_pos.mpr hf))

/-- The middle locus is almost surely the midpoint of the two outer loci. -/
private lemma negativeExample_midpoint_ae {d : ℕ}
    {μ : Measure (Config 3 d)} (hμ : IsIsoGaussian μ negativeExampleCov) :
    ∀ᵐ r ∂μ, r 0 - r 1 = r 1 - r 2 := by
  classical
  letI : IsGaussian μ := hμ.1
  let w : Fin 3 → ℝ := ![1, -2, 1]
  have hw : w ⬝ᵥ negativeExampleCov *ᵥ w = 0 := by
    norm_num [w, negativeExampleCov, dotProduct, Matrix.mulVec,
      Fin.sum_univ_succ]
  have hc (a : Fin d) :
      ∀ᵐ r ∂μ, linF w (Pi.single a 1) r = 0 := by
    have hint :
        Integrable (fun r => (linF w (Pi.single a 1) r) ^ 2) μ := by
      simpa only [pow_two] using
        (integrable_linF_mul μ w w (Pi.single a 1) (Pi.single a 1))
    have hz :
        ∫ r, (linF w (Pi.single a 1) r) ^ 2 ∂μ = 0 := by
      simpa only [pow_two, hw, mul_zero] using
        (integral_linF_mul hμ w w (Pi.single a 1) (Pi.single a 1))
    have hae :
        (fun r => (linF w (Pi.single a 1) r) ^ 2) =ᵐ[μ]
          (fun _ => (0 : ℝ)) := by
      exact (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun r =>
          sq_nonneg (linF w (Pi.single a 1) r)) hint).mp hz
    filter_upwards [hae] with r hr
    exact sq_eq_zero_iff.mp hr
  have hall :
      ∀ᵐ r ∂μ, ∀ a : Fin d, linF w (Pi.single a 1) r = 0 :=
    ae_all_iff.2 hc
  filter_upwards [hall] with r hr
  ext a
  have hlin :
      linF w (Pi.single a 1) r =
        r 0 a - 2 * r 1 a + r 2 a := by
    simp [linF, w, Pi.single_apply, Fin.sum_univ_succ] <;> ring
  have ha := hr a
  rw [hlin] at ha
  change r 0 a - r 1 a = r 1 a - r 2 a
  linarith

/-- The far contact event is contained in the near contact event almost surely. -/
private lemma negativeExample_far_subset_near_ae {d : ℕ}
    (R : ℝ) {μ : Measure (Config 3 d)}
    (hμ : IsIsoGaussian μ negativeExampleCov) :
    ∀ᵐ r ∂μ, r ∈ ballEvent 0 2 R → r ∈ ballEvent 0 1 R := by
  filter_upwards [negativeExample_midpoint_ae hμ] with r hr hfar
  have hdiff : r 0 - r 2 = (2 : ℝ) • (r 0 - r 1) := by
    calc
      r 0 - r 2 = (r 0 - r 1) + (r 1 - r 2) :=
        (sub_add_sub_cancel (r 0) (r 1) (r 2)).symm
      _ = (2 : ℝ) • (r 0 - r 1) := by rw [← hr, two_smul]
  change ‖r 0 - r 2‖ ≤ R at hfar
  rw [hdiff, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hfar
  change ‖r 0 - r 1‖ ≤ R
  linarith [norm_nonneg (r 0 - r 1)]

/-- Every finite sample has equal adjacent contact counts almost surely. -/
private lemma negativeExample_counts_ae {d M : ℕ}
    (R : ℝ) {μ : Measure (Config 3 d)}
    (hμ : IsIsoGaussian μ negativeExampleCov) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin M => μ),
      count x (ballEvent 1 2 R) = count x (ballEvent 0 1 R) := by
  classical
  letI : IsGaussian μ := hμ.1
  have heval (m : Fin M) :
      ∀ᵐ x ∂(Measure.pi fun _ : Fin M => μ),
        x m 0 - x m 1 = x m 1 - x m 2 :=
    (measurePreserving_eval (fun _ : Fin M => μ) m).quasiMeasurePreserving.ae
      (negativeExample_midpoint_ae hμ)
  have hall :
      ∀ᵐ x ∂(Measure.pi fun _ : Fin M => μ),
        ∀ m : Fin M, x m 0 - x m 1 = x m 1 - x m 2 :=
    ae_all_iff.2 heval
  filter_upwards [hall] with x hx
  unfold count
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro m _
  change (‖x m 1 - x m 2‖ ≤ R) ↔ (‖x m 0 - x m 1‖ ≤ R)
  rw [hx m]

/-- The Rayleigh bound for a three-point distance matrix with equal adjacent entries. -/
private lemma negativeExample_rayleigh (a b : ℝ) :
    lamMinPerp (doubleCenter !![0, a, b; a, 0, a; b, a, 0]) ≤
      (4 * a - b) / 6 := by
  let s : ℝ := Real.sqrt ((1 : ℝ) / 6)
  have hs : s ^ 2 = (1 : ℝ) / 6 := by
    dsimp [s]
    exact Real.sq_sqrt (by norm_num)
  let u : PerpUnit 3 :=
    ⟨![s, -(2 * s), s], by
      constructor
      · norm_num [Fin.sum_univ_succ] <;> ring
      · norm_num [Fin.sum_univ_succ] <;> nlinarith [hs]⟩
  have hquad :
      u.1 ⬝ᵥ (doubleCenter !![0, a, b; a, 0, a; b, a, 0]).mulVec u.1 =
        (4 * a - b) / 6 := by
    change
      (![s, -(2 * s), s] : Fin 3 → ℝ) ⬝ᵥ
          (doubleCenter !![0, a, b; a, 0, a; b, a, 0]).mulVec
            ![s, -(2 * s), s] =
        (4 * a - b) / 6
    calc
      _ = (4 * a - b) * s ^ 2 := by
        norm_num [doubleCenter, centering, Matrix.mul_apply, Matrix.mulVec,
          dotProduct, Fin.sum_univ_succ] <;> ring
      _ = (4 * a - b) / 6 := by
        rw [hs]
        ring
  calc
    lamMinPerp (doubleCenter !![0, a, b; a, 0, a; b, a, 0]) ≤
        u.1 ⬝ᵥ (doubleCenter !![0, a, b; a, 0, a; b, a, 0]).mulVec u.1 :=
      lamMinPerp_le _ u
    _ = (4 * a - b) / 6 := hquad

private lemma negativeExample_negative_of_contrast (a b : ℝ) (h : 4 * a - b < 0) :
    lamMinPerp (doubleCenter !![0, a, b; a, 0, a; b, a, 0]) < 0 := by
  exact lt_of_le_of_lt (negativeExample_rayleigh a b)
    (div_neg_of_neg_of_pos h (by norm_num))

/-- The scalar empirical contrast, retaining the clipping used by the estimator. -/
private def negativeExample_contrast (d : ℕ) (R δ : ℝ) {M : ℕ}
    (x : Fin M → Config 3 d) : ℝ :=
  4 * (chiSqInv d (clippedFreq R δ x 0 1))⁻¹ -
    (chiSqInv d (clippedFreq R δ x 0 2))⁻¹

private lemma negativeExample_clippedFreq_symm {N d M : ℕ}
    (R δ : ℝ) (x : Fin M → Config N d) (i j : Fin N) :
    clippedFreq R δ x i j = clippedFreq R δ x j i := by
  have hset :
      ballEvent (d := d) i j R = ballEvent j i R := by
    ext r
    change (‖r i - r j‖ ≤ R) ↔ (‖r j - r i‖ ≤ R)
    rw [norm_sub_rev]
  have hc :
      count x (ballEvent i j R) = count x (ballEvent j i R) :=
    congrArg (fun A : Set (Config N d) => count x A) hset
  change
    max δ (min ((count x (ballEvent i j R) : ℝ) / (M : ℝ)) (1 - δ)) =
      max δ (min ((count x (ballEvent j i R) : ℝ) / (M : ℝ)) (1 - δ))
  rw [hc]

/-- Once adjacent contact counts agree, negativity of the scalar contrast implies
negativity of the plug-in spectral diagnostic. No restriction on the clipping level
or sample size is needed for this deterministic implication. -/
private lemma negativeExample_empirical_negative {d M : ℕ}
    (R δ : ℝ) (x : Fin M → Config 3 d)
    (hcount : count x (ballEvent 1 2 R) = count x (ballEvent 0 1 R))
    (hcontrast : negativeExample_contrast d R δ x < 0) :
    lamMinPerp (edmGram d (clippedFreq R δ x)) < 0 := by
  have hnear : clippedFreq R δ x 1 2 = clippedFreq R δ x 0 1 := by
    change
      max δ (min ((count x (ballEvent 1 2 R) : ℝ) / (M : ℝ)) (1 - δ)) =
        max δ (min ((count x (ballEvent 0 1 R) : ℝ) / (M : ℝ)) (1 - δ))
    rw [hcount]
  have h10 := negativeExample_clippedFreq_symm R δ x 1 0
  have h20 := negativeExample_clippedFreq_symm R δ x 2 0
  have h21 := negativeExample_clippedFreq_symm R δ x 2 1
  let a : ℝ := (chiSqInv d (clippedFreq R δ x 0 1))⁻¹
  let b : ℝ := (chiSqInv d (clippedFreq R δ x 0 2))⁻¹
  have hD :
      quantileDist (fun i j => chiSqInv d (clippedFreq R δ x i j)) =
        !![0, a, b; a, 0, a; b, a, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quantileDist, a, b, h10, h20, h21, hnear]
  change lamMinPerp
    (doubleCenter
      (quantileDist fun i j => chiSqInv d (clippedFreq R δ x i j))) < 0
  rw [hD]
  change 4 * a - b < 0 at hcontrast
  exact negativeExample_negative_of_contrast a b hcontrast

/-- Variance positivity for a variable taking values `0`, `a`, and `a + b`
with probabilities `1 - p`, `p - q`, and `q`. -/
private lemma negativeExample_threeState_variance_pos
    {p q a : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hgap : q < p)
    (ha : a ≠ 0) (b : ℝ) :
    0 < q * (a + b) ^ 2 + (p - q) * a ^ 2 - (p * a + q * b) ^ 2 := by
  have hmain : 0 < (p - q) * (1 - p) * a ^ 2 :=
    mul_pos (mul_pos (sub_pos.mpr hgap) (sub_pos.mpr hp.2))
      (sq_pos_of_ne_zero ha)
  have hrest₁ : 0 ≤ q * (p - q) * b ^ 2 :=
    mul_nonneg (mul_nonneg hq.1.le (sub_nonneg.mpr hgap.le)) (sq_nonneg b)
  have hrest₂ : 0 ≤ q * (1 - p) * (a + b) ^ 2 :=
    mul_nonneg (mul_nonneg hq.1.le (sub_nonneg.mpr hp.2.le))
      (sq_nonneg (a + b))
  have hid :
      q * (a + b) ^ 2 + (p - q) * a ^ 2 - (p * a + q * b) ^ 2 =
        q * (p - q) * b ^ 2 + q * (1 - p) * (a + b) ^ 2 +
          (p - q) * (1 - p) * a ^ 2 := by
    ring
  rw [hid]
  linarith

/-- Remaining probability-theoretic step: apply the bivariate delta method to
nested contact indicators, remove clipping, and use the open negative half-line.
The derivatives, population cancellation, and positive limiting variance are
explicit hypotheses, so this step contains no quantile-specific analysis. -/
private lemma negativeExample_smooth_sampling {d : ℕ}
    (R : ℝ) (μ : Measure (Config 3 d)) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (a b : ℝ)
    (hp : pairProb μ 0 1 R ∈ Ioo (0 : ℝ) 1)
    (hq : pairProb μ 0 2 R ∈ Ioo (0 : ℝ) 1)
    (hgap : pairProb μ 0 2 R < pairProb μ 0 1 R)
    (hnested : ∀ᵐ r ∂μ, r ∈ ballEvent 0 2 R → r ∈ ballEvent 0 1 R)
    (hfnear : HasStrictDerivAt f a (pairProb μ 0 1 R))
    (hffar : HasStrictDerivAt f b (pairProb μ 0 2 R))
    (hpopulation : 4 * f (pairProb μ 0 1 R) - f (pairProb μ 0 2 R) = 0)
    (hvariance :
      0 < pairProb μ 0 2 R * (4 * a - b) ^ 2 +
        (pairProb μ 0 1 R - pairProb μ 0 2 R) * (4 * a) ^ 2 -
        (pairProb μ 0 1 R * (4 * a) - pairProb μ 0 2 R * b) ^ 2) :
    ∀ δ : ℕ → ℝ, (∀ M, 0 < δ M) → Tendsto δ atTop (𝓝 0) →
      ∀ᶠ M : ℕ in atTop, (1 / 4 : ℝ) ≤ (Measure.pi fun _ : Fin M => μ).real
        {x | 4 * f (clippedFreq R (δ M) x 0 1) -
          f (clippedFreq R (δ M) x 0 2) < 0} := by
  intro δ hδ hδlim
  have hballs : ∀ i j : Fin 3, MeasurableSet (ballEvent (d := d) i j R) := fun i j => by
    have hc : Continuous fun r : Config 3 d => ‖r i - r j‖ := by fun_prop
    exact (isClosed_le hc continuous_const).measurableSet
  have hA := hballs 0 1
  have hB := hballs 0 2
  set A := ballEvent (d := d) (0 : Fin 3) 1 R with hAdef
  set B := ballEvent (d := d) (0 : Fin 3) 2 R with hBdef
  have hpA : pairProb μ 0 1 R = μ.real A := rfl
  have hqB : pairProb μ 0 2 R = μ.real B := rfl
  rw [hpA] at hp hgap hfnear hpopulation hvariance
  rw [hqB] at hq hgap hffar hpopulation hvariance
  obtain ⟨γ, hγ, h2p, h2p', h2q, h2q'⟩ : ∃ γ : ℝ, 0 < γ ∧ 2 * γ ≤ μ.real A ∧
      2 * γ ≤ 1 - μ.real A ∧ 2 * γ ≤ μ.real B ∧ 2 * γ ≤ 1 - μ.real B := by
    have h1 : 0 < min (min (μ.real A) (1 - μ.real A)) (min (μ.real B) (1 - μ.real B)) :=
      lt_min (lt_min hp.1 (sub_pos.2 hp.2)) (lt_min hq.1 (sub_pos.2 hq.2))
    refine ⟨min (min (μ.real A) (1 - μ.real A)) (min (μ.real B) (1 - μ.real B)) / 2,
      half_pos h1, ?_, ?_, ?_, ?_⟩ <;> rw [mul_div_cancel₀ _ (two_ne_zero)]
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have h1 := nested_contrast_negative μ hA hB hnested hfnear hffar hpopulation hvariance
    (η := 1 / 8) (by norm_num)
  have h2 : ∀ᶠ M : ℕ in atTop, 2 * Real.exp (-2 * M * γ ^ 2) < 1 / 16 := by
    have h3 : Tendsto (fun M : ℕ => 2 * γ ^ 2 * (M : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    have h4 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h3).const_mul 2
    rw [mul_zero] at h4
    filter_upwards [h4.eventually_lt_const (show (0 : ℝ) < 1 / 16 by norm_num)] with M hM
    refine lt_of_eq_of_lt ?_ hM
    simp only [Function.comp_apply]
    congr 2
    ring
  filter_upwards [h1, h2, hδlim.eventually_lt_const hγ, eventually_ge_atTop 1] with M hM1 hM2 hM3 hM4
  have h5 := count_hoeffding μ hA hM4 hγ
  have h6 := count_hoeffding μ hB hM4 hγ
  have hclip : ∀ (C : Set (Config 3 d)) (x : Fin M → Config 3 d), 2 * γ ≤ μ.real C →
      2 * γ ≤ 1 - μ.real C → ¬ γ ≤ |(count x C : ℝ) / M - μ.real C| →
      max (δ M) (min ((count x C : ℝ) / M) (1 - δ M)) = (count x C : ℝ) / M := by
    intro C x h7 h8 h9
    obtain ⟨h10, h11⟩ := abs_lt.1 (not_le.1 h9)
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  have hsub : {x : Fin M → Config 3 d | 4 * f ((count x A : ℝ) / M) - f ((count x B : ℝ) / M) < 0} ⊆
      {x | 4 * f (clippedFreq R (δ M) x 0 1) - f (clippedFreq R (δ M) x 0 2) < 0} ∪
        ({x | γ ≤ |(count x A : ℝ) / M - μ.real A|} ∪
          {x | γ ≤ |(count x B : ℝ) / M - μ.real B|}) := by
    intro x hx
    by_cases h7 : γ ≤ |(count x A : ℝ) / M - μ.real A|
    · exact Or.inr (Or.inl h7)
    by_cases h8 : γ ≤ |(count x B : ℝ) / M - μ.real B|
    · exact Or.inr (Or.inr h8)
    left
    have h9 : clippedFreq R (δ M) x 0 1 = (count x A : ℝ) / M := hclip A x h2p h2p' h7
    have h10 : clippedFreq R (δ M) x 0 2 = (count x B : ℝ) / M := hclip B x h2q h2q' h8
    rw [mem_ofPred_eq, h9, h10]
    exact hx
  have h12 := (measureReal_mono (μ := Measure.pi fun _ : Fin M => μ) hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _))
  linarith

/-- The quantile-specific inputs to the scalar delta-method estimate:
strict derivatives, cancellation, nesting, and nondegenerate variance. -/
private lemma negativeExample_contrast_sampling {d : ℕ} (hd : 1 ≤ d)
    (R : ℝ) (hR : 0 < R) (μ : Measure (Config 3 d))
    (hμ : IsIsoGaussian μ negativeExampleCov) :
    ∀ δ : ℕ → ℝ, (∀ M, 0 < δ M) → Tendsto δ atTop (𝓝 0) →
      ∀ᶠ M : ℕ in atTop, (1 / 4 : ℝ) ≤ (Measure.pi fun _ : Fin M => μ).real
        {x | negativeExample_contrast d R (δ M) x < 0} := by
  intro δ hδ hδlim
  letI : IsGaussian μ := hμ.1
  have hP01 := negativeExample_pairProb_mem hd R hR hμ 0 1 (by decide)
  have hP02 := negativeExample_pairProb_mem hd R hR hμ 0 2 (by decide)
  have hgap := negativeExample_pairProb_far_lt_near hd R hR hμ
  have hpopulation := negativeExample_population_contrast hd R hR hμ
  have hnear := negativeExample_invQuantile_strictDeriv hd hP01
  have hfar := negativeExample_invQuantile_strictDeriv hd hP02
  have hslope := negativeExample_distSlope_neg hd hP01
  have ha : 4 * negativeExample_distSlope d (pairProb μ 0 1 R) ≠ 0 :=
    mul_ne_zero (by norm_num) (ne_of_lt hslope)
  have hvariance :
      0 < pairProb μ 0 2 R *
          (4 * negativeExample_distSlope d (pairProb μ 0 1 R) -
            negativeExample_distSlope d (pairProb μ 0 2 R)) ^ 2 +
        (pairProb μ 0 1 R - pairProb μ 0 2 R) *
          (4 * negativeExample_distSlope d (pairProb μ 0 1 R)) ^ 2 -
        (pairProb μ 0 1 R *
            (4 * negativeExample_distSlope d (pairProb μ 0 1 R)) -
          pairProb μ 0 2 R *
            negativeExample_distSlope d (pairProb μ 0 2 R)) ^ 2 := by
    simpa only [mul_neg, sub_eq_add_neg] using
      negativeExample_threeState_variance_pos hP01 hP02 hgap ha
        (-negativeExample_distSlope d (pairProb μ 0 2 R))
  simpa only [negativeExample_contrast] using
    negativeExample_smooth_sampling R μ (fun p => (chiSqInv d p)⁻¹)
      (negativeExample_distSlope d (pairProb μ 0 1 R))
      (negativeExample_distSlope d (pairProb μ 0 2 R))
      hP01 hP02 hgap (negativeExample_far_subset_near_ae R hμ)
      hnear hfar hpopulation hvariance δ hδ hδlim

/-- The adjacent-count constraint has probability one, so it does not change the
probability appearing in the scalar limit estimate. -/
private lemma negativeExample_scalar_sampling {d : ℕ} (hd : 1 ≤ d)
    (R : ℝ) (hR : 0 < R) (μ : Measure (Config 3 d))
    (hμ : IsIsoGaussian μ negativeExampleCov) :
    ∀ δ : ℕ → ℝ, (∀ M, 0 < δ M) → Tendsto δ atTop (𝓝 0) →
      ∀ᶠ M : ℕ in atTop, (1 / 4 : ℝ) ≤ (Measure.pi fun _ : Fin M => μ).real
        {x | count x (ballEvent 1 2 R) = count x (ballEvent 0 1 R) ∧
          negativeExample_contrast d R (δ M) x < 0} := by
  intro δ hδ hδlim
  have hcore := negativeExample_contrast_sampling hd R hR μ hμ δ hδ hδlim
  filter_upwards [hcore] with M hM
  have hsets :
      {x | count x (ballEvent 1 2 R) = count x (ballEvent 0 1 R) ∧
          negativeExample_contrast d R (δ M) x < 0} =ᵐ[Measure.pi fun _ : Fin M => μ]
        {x | negativeExample_contrast d R (δ M) x < 0} := by
    filter_upwards [negativeExample_counts_ae (M := M) R hμ] with x hx
    simp only [Set.mem_setOf_eq, hx, true_and]
  change (1 / 4 : ℝ) ≤
    ((Measure.pi fun _ : Fin M => μ)
      {x | count x (ballEvent 1 2 R) = count x (ballEvent 0 1 R) ∧
        negativeExample_contrast d R (δ M) x < 0}).toReal
  rw [measure_congr hsets]
  exact hM

/-- Remaining probabilistic step for the explicit rank-one covariance. -/
private lemma negativeExample_sampling {d : ℕ} (hd : 1 ≤ d)
    (R : ℝ) (hR : 0 < R) (μ : Measure (Config 3 d))
    (hμ : IsIsoGaussian μ negativeExampleCov) :
    ∀ δ : ℕ → ℝ, (∀ M, 0 < δ M) → Tendsto δ atTop (𝓝 0) →
      ∀ᶠ M : ℕ in atTop, (1 / 4 : ℝ) ≤ (Measure.pi fun _ : Fin M => μ).real
        {x | lamMinPerp (edmGram d (clippedFreq R (δ M) x)) < 0} := by
  intro δ hδ hδlim
  letI : IsGaussian μ := hμ.1
  have hcore := negativeExample_scalar_sampling hd R hR μ hμ δ hδ hδlim
  filter_upwards [hcore] with M hM
  refine le_trans hM ?_
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro x hx
  exact negativeExample_empirical_negative R (δ M) x hx.1 hx.2

/-- For every `d ≥ 1` there is an isotropic Gaussian polymer of three loci, with all pair
probabilities strictly between `0` and `1`, for which `λ_min^⊥(Ĝ) < 0` has probability at least
`1/4` for every large number `M` of cells, whatever clipping levels `δ_M → 0` are used. -/
public theorem negative_eigenvalue_proof {d : ℕ} (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R) :
    ∃ (S : Matrix (Fin 3) (Fin 3) ℝ) (μ : Measure (Config 3 d)), IsProbabilityMeasure μ ∧
      IsIsoGaussian μ S ∧ (∀ i j, i ≠ j → pairProb μ i j R ∈ Ioo (0 : ℝ) 1) ∧
      ∀ δ : ℕ → ℝ, (∀ M, 0 < δ M) → Tendsto δ atTop (𝓝 0) →
        ∀ᶠ M : ℕ in atTop, (1 / 4 : ℝ) ≤ (Measure.pi fun _ : Fin M => μ).real
          {x | lamMinPerp (edmGram d (clippedFreq R (δ M) x)) < 0} := by
  obtain ⟨μ, hμ⟩ :=
    exists_isIsoGaussian (d := d) negativeExampleCov_posSemidef
  letI : IsGaussian μ := hμ.1
  refine ⟨negativeExampleCov, μ, inferInstance, hμ, ?_, ?_⟩
  · exact negativeExample_pairProb_mem hd R hR hμ
  · exact negativeExample_sampling hd R hR μ hμ

end ChromatinGCI
