-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Proofs.Bridge
public import ChromatinGCI.Proofs.Realizable
public import ChromatinGCI.Proofs.ChiSq
public import ChromatinGCI.Main.GaussianSplit
public import ChromatinGCI.Main.PolymerWedge
public import ChromatinGCI.Main.WedgeShape
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Tactic.Abel

/-! # Theorem 2(3): scalar pair differences do not fix the wedge probability -/

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix

noncomputable section
namespace ChromatinGCI

/-- The isotropic comparison covariance: the hinge is fixed at zero. -/
private def skewS : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 0, 1]]

private theorem skewS_posSemidef : skewS.PosSemidef := by
  have hdiag : skewS = Matrix.diagonal (![1, 0, 1] : Fin 3 → ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [skewS, Matrix.diagonal]
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

private theorem skewS_symm (i j : Fin 3) :
    skewS i j = skewS j i := by
  fin_cases i <;> fin_cases j <;> norm_num [skewS]

/-- The spatial skew block, written using values so no `NeZero d` instance is needed. -/
private def skewK {d : ℕ} (x y : Fin d) : ℝ :=
  if x.val = 0 ∧ y.val = 1 then 1
  else if x.val = 1 ∧ y.val = 0 then -1
  else 0

private theorem skewK_skew {d : ℕ} (x y : Fin d) :
    skewK x y = -skewK y x := by
  unfold skewK
  split_ifs <;> norm_num at * <;> omega

/-- The skew block occurs only between the two flanking loci. -/
private def skewLocus : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]]

private theorem skewLocus_diag (i : Fin 3) :
    skewLocus i i = 0 := by
  fin_cases i <;> norm_num [skewLocus]

private theorem skewLocus_swap (i j : Fin 3) :
    skewLocus i j = -skewLocus j i := by
  fin_cases i <;> fin_cases j <;> norm_num [skewLocus]

/-- Proposed coordinate second moments of the constructed Gaussian configuration. -/
private def skewSecond {d : ℕ} (i j : Fin 3) (x y : Fin d) : ℝ :=
  (if x = y then skewS i j else 0) + skewLocus i j * skewK x y

/-- The skew terms cancel from every single pair-difference covariance. -/
private theorem skewSecond_pair {d : ℕ} (i j : Fin 3) (x y : Fin d) :
    skewSecond i i x y - skewSecond i j x y -
        skewSecond j i x y + skewSecond j j x y =
      if x = y then pairVar skewS i j else 0 := by
  simp only [skewSecond, skewLocus_diag, zero_mul, add_zero]
  rw [skewLocus_swap j i, skewS_symm j i]
  by_cases hxy : x = y <;> simp [hxy, pairVar] <;> ring

private theorem skewSecond_cross {d : ℕ} (x y : Fin d) :
    skewSecond 0 2 x y - skewSecond 0 1 x y -
        skewSecond 1 2 x y + skewSecond 1 1 x y =
      skewK x y := by
  simp [skewSecond, skewS, skewLocus]

/-- Rotate the first two coordinates of `u`, and use independent coordinates of `w`
for the remaining coordinates of the other flank. -/
private def skewConfig {d : ℕ} (hd : 2 ≤ d)
    (p : Space d × Space d) : Config 3 d :=
  ![p.1, 0,
    WithLp.toLp 2 (fun x : Fin d =>
      if x.val = 0 then -(p.1 ⟨1, by omega⟩)
      else if x.val = 1 then p.1 ⟨0, by omega⟩
      else p.2 x)]

private def skewModel {d : ℕ} (hd : 2 ≤ d) : Measure (Config 3 d) :=
  ((stdGaussian (Space d)).prod (stdGaussian (Space d))).map (skewConfig hd)

/-- The explicit configuration map is linear. -/
private def skewConfigLin {d : ℕ} (hd : 2 ≤ d) :
    (Space d × Space d) →ₗ[ℝ] Config 3 d where
  toFun := skewConfig hd
  map_add' p q := by
    funext i
    fin_cases i
    · rfl
    · simp [skewConfig]
    · ext x
      by_cases h0 : x.val = 0 <;>
        by_cases h1 : x.val = 1 <;>
          simp [skewConfig, h0, h1, neg_add, add_comm]
  map_smul' c p := by
    funext i
    fin_cases i
    · rfl
    · simp [skewConfig]
    · ext x
      by_cases h0 : x.val = 0 <;>
        by_cases h1 : x.val = 1 <;>
          simp [skewConfig, h0, h1, smul_neg]

private def skewConfigCLM {d : ℕ} (hd : 2 ≤ d) :
    (Space d × Space d) →L[ℝ] Config 3 d :=
  LinearMap.toContinuousLinearMap (skewConfigLin hd)

/-- Gaussianity follows from the continuous linear representation. -/
private theorem skewModel_gaussian {d : ℕ} (hd : 2 ≤ d) :
    IsGaussian (skewModel hd) := by
  change IsGaussian
    (((stdGaussian (Space d)).prod (stdGaussian (Space d))).map
      (skewConfigCLM hd))
  infer_instance

/-- The product standard Gaussian, and hence its linear image, has zero mean. -/
private theorem skewModel_centered {d : ℕ} (hd : 2 ≤ d) :
    IsCenteredGaussian (skewModel hd) := by
  let γ : Measure (Space d) := stdGaussian (Space d)
  have hI :
      Integrable (fun p : Space d × Space d => p) (γ.prod γ) :=
    IsGaussian.integrable_id
  have hmean :
      (∫ p : Space d × Space d, p ∂γ.prod γ) = 0 := by
    apply Prod.ext
    · change
        (ContinuousLinearMap.fst ℝ (Space d) (Space d))
          (∫ p : Space d × Space d, p ∂γ.prod γ) = 0
      rw [← (ContinuousLinearMap.fst ℝ (Space d) (Space d)).integral_comp_id_comm hI]
      change (∫ p : Space d × Space d, p.1 ∂γ.prod γ) = 0
      rw [integral_prod _ hI.fst]
      simp [γ, integral_id_stdGaussian]
    · change
        (ContinuousLinearMap.snd ℝ (Space d) (Space d))
          (∫ p : Space d × Space d, p ∂γ.prod γ) = 0
      rw [← (ContinuousLinearMap.snd ℝ (Space d) (Space d)).integral_comp_id_comm hI]
      change (∫ p : Space d × Space d, p.2 ∂γ.prod γ) = 0
      rw [integral_prod _ hI.snd]
      simp [γ, integral_id_stdGaussian]
  refine ⟨skewModel_gaussian hd, ?_⟩
  change
    (∫ r : Config 3 d, r ∂((γ.prod γ).map (skewConfigCLM hd))) = 0
  rw [integral_map (by fun_prop) (by fun_prop),
    (skewConfigCLM hd).integral_comp_id_comm hI, hmean, map_zero]

/-- Coordinate products are integrable under the Gaussian image law. -/
private theorem skewModel_integrable_coords {d : ℕ} (hd : 2 ≤ d)
    (i j : Fin 3) (x y : Fin d) :
    Integrable (fun r : Config 3 d => r i x * r j y) (skewModel hd) := by
  letI : IsGaussian (skewModel hd) := skewModel_gaussian hd
  exact (memLp_coord (skewModel hd) i x).integrable_mul
    (memLp_coord (skewModel hd) j y)

/-- Expand the covariance of two differences using integrable coordinate products. -/
private theorem integral_pair_coords {d : ℕ} {ν : Measure (Config 3 d)}
    (hI : ∀ (i j : Fin 3) (x y : Fin d),
      Integrable (fun r : Config 3 d => r i x * r j y) ν)
    (i j k l : Fin 3) (x y : Fin d) :
    ∫ r, (r i - r j) x * (r k - r l) y ∂ν =
      (∫ r, r i x * r k y ∂ν) - (∫ r, r i x * r l y ∂ν) -
        (∫ r, r j x * r k y ∂ν) + (∫ r, r j x * r l y ∂ν) := by
  have hfun :
      (fun r : Config 3 d => (r i - r j) x * (r k - r l) y) =
        (fun r : Config 3 d =>
          (r i x * r k y - r i x * r l y) -
            (r j x * r k y - r j x * r l y)) := by
    funext r
    change (r i x - r j x) * (r k y - r l y) = _
    ring
  have h₁ := integral_sub (hI i k x y) (hI i l x y)
  have h₂ := integral_sub (hI j k x y) (hI j l x y)
  have h₃ := integral_sub
    ((hI i k x y).sub (hI i l x y))
    ((hI j k x y).sub (hI j l x y))
  simp only [Pi.sub_apply] at h₁ h₂ h₃
  rw [hfun, h₃, h₁, h₂]
  ring

/-- Recover standard Gaussian coordinate moments from the established isotropic
realization and pair-difference bridge. -/
private theorem skew_stdGaussian_second {d : ℕ} (x y : Fin d) :
    (∫ z : Space d, z x * z y ∂stdGaussian (Space d)) =
      if x = y then 1 else 0 := by
  obtain ⟨ν, hν⟩ := exists_isIsoGaussian (d := d) skewS_posSemidef
  letI : IsGaussian ν := hν.1
  have hI (i j : Fin 3) (a b : Fin d) :
      Integrable (fun r : Config 3 d => r i a * r j b) ν :=
    (memLp_coord ν i a).integrable_mul (memLp_coord ν j b)
  have hmap :
      ν.map (fun r => r 0 - r 1) = stdGaussian (Space d) := by
    simpa [pairVar, skewS] using
      (map_sub_eq_smul_stdGaussian hν (0 : Fin 3) 1)
  rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
  rw [integral_pair_coords hI 0 1 0 1 x y,
    hν.2.2 0 0 x y, hν.2.2 0 1 x y,
    hν.2.2 1 0 x y, hν.2.2 1 1 x y]
  by_cases hxy : x = y <;> simp [hxy, skewS]

/-- Remaining second-moment calculation for the explicit Gaussian linear image. -/
private theorem skewModel_secondMoments {d : ℕ} (hd : 2 ≤ d) :
    ∀ (i j : Fin 3) (x y : Fin d),
      ∫ r, r i x * r j y ∂skewModel hd = skewSecond i j x y := by
  let γ : Measure (Space d) := stdGaussian (Space d)
  have hmean (x : Fin d) : (∫ z : Space d, z x ∂γ) = 0 := by
    change (∫ z : Space d, (EuclideanSpace.proj x) z
      ∂stdGaussian (Space d)) = 0
    exact integral_strongDual_stdGaussian (EuclideanSpace.proj x)
  have hUU (x y : Fin d) :
      (∫ p : Space d × Space d, p.1 x * p.1 y ∂γ.prod γ) =
        if x = y then 1 else 0 := by
    simpa [γ, skew_stdGaussian_second] using
      (integral_prod_mul (μ := γ) (ν := γ)
        (fun u : Space d => u x * u y)
        (fun _ : Space d => (1 : ℝ)))
  have hWW (x y : Fin d) :
      (∫ p : Space d × Space d, p.2 x * p.2 y ∂γ.prod γ) =
        if x = y then 1 else 0 := by
    simpa [γ, skew_stdGaussian_second] using
      (integral_prod_mul (μ := γ) (ν := γ)
        (fun _ : Space d => (1 : ℝ))
        (fun w : Space d => w x * w y))
  have hUW (x y : Fin d) :
      (∫ p : Space d × Space d, p.1 x * p.2 y ∂γ.prod γ) = 0 := by
    simpa [hmean] using
      (integral_prod_mul (μ := γ) (ν := γ)
        (fun u : Space d => u x)
        (fun w : Space d => w y))
  have hWU (x y : Fin d) :
      (∫ p : Space d × Space d, p.2 x * p.1 y ∂γ.prod γ) = 0 := by
    simpa only [mul_comm] using hUW y x
  intro i j x y
  change
    (∫ r : Config 3 d, r i x * r j y
      ∂((γ.prod γ).map (skewConfigCLM hd))) = skewSecond i j x y
  rw [integral_map (by fun_prop) (by fun_prop)]
  change
    (∫ p : Space d × Space d,
      (skewConfig hd p) i x * (skewConfig hd p) j y ∂γ.prod γ) =
        skewSecond i j x y
  fin_cases i <;> fin_cases j <;>
    try simp [skewConfig, skewSecond, skewS, skewLocus, hUU]
  all_goals
    by_cases hx0 : x.val = 0 <;>
      by_cases hx1 : x.val = 1 <;>
      by_cases hy0 : y.val = 0 <;>
      by_cases hy1 : y.val = 1 <;>
      simp [skewConfig, skewSecond, skewS, skewLocus, skewK,
        hx0, hx1, hy0, hy1, mul_neg, neg_mul, integral_neg,
        hUU, hWW, hUW, hWU, Fin.ext_iff] <;>
      omega

/-- Analytic construction step: Gaussianity, centering, and coordinate second moments
of the explicit linear image of two independent standard Gaussian vectors. -/
private theorem skewModel_moments {d : ℕ} (hd : 2 ≤ d) :
    IsCenteredGaussian (skewModel hd) ∧
      (∀ (i j : Fin 3) (x y : Fin d),
        Integrable (fun r : Config 3 d => r i x * r j y) (skewModel hd)) ∧
      ∀ (i j : Fin 3) (x y : Fin d),
        ∫ r, r i x * r j y ∂skewModel hd = skewSecond i j x y := by
  exact ⟨skewModel_centered hd, skewModel_integrable_coords hd,
    skewModel_secondMoments hd⟩

/-- Place a single pair difference at locus zero and fix the other loci at zero. -/
private def pairAnchorLin {d : ℕ} (i j : Fin 3) :
    Config 3 d →ₗ[ℝ] Config 3 d where
  toFun r := ![r i - r j, 0, 0]
  map_add' r s := by
    funext k
    fin_cases k <;> simp <;> abel
  map_smul' c r := by
    funext k
    fin_cases k <;> simp [smul_sub]

/-- Each pair difference can be isolated as an isotropic Gaussian polymer, even though
the full skew model is not isotropic. Consequently all pair contact probabilities agree. -/
private theorem skewModel_pairProb {d : ℕ} (hd : 2 ≤ d)
    {μ' : Measure (Config 3 d)} (hμ' : IsIsoGaussian μ' skewS)
    (i j : Fin 3) (R : ℝ) :
    pairProb (skewModel hd) i j R = pairProb μ' i j R := by
  obtain ⟨hcenter, hInt, hMom⟩ := skewModel_moments hd
  letI : IsGaussian (skewModel hd) := hcenter.1
  have hdiff (x y : Fin d) :
      ∫ r, (r i - r j) x * (r i - r j) y ∂skewModel hd =
        if x = y then pairVar skewS i j else 0 := by
    rw [integral_pair_coords hInt i j i j x y,
      hMom i i x y, hMom i j x y, hMom j i x y, hMom j j x y]
    exact skewSecond_pair i j x y
  let T : Config 3 d →L[ℝ] Config 3 d :=
    LinearMap.toContinuousLinearMap (pairAnchorLin (d := d) i j)
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.diagonal (![pairVar skewS i j, 0, 0] : Fin 3 → ℝ)
  have haux : IsIsoGaussian ((skewModel hd).map T) A := by
    refine ⟨inferInstance, ?_, ?_⟩
    · rw [integral_map (by fun_prop) (by fun_prop),
        T.integral_comp_id_comm IsGaussian.integrable_id, hcenter.2, map_zero]
    · intro k l x y
      rw [integral_map (by fun_prop) (by fun_prop)]
      change
        (∫ r : Config 3 d,
          (![r i - r j, 0, 0] k) x * (![r i - r j, 0, 0] l) y
          ∂skewModel hd) = if x = y then A k l else 0
      fin_cases k <;> fin_cases l <;> simp [A, Matrix.diagonal, hdiff]
      simpa using hdiff x y
  have hv : pairVar A 0 1 = pairVar skewS i j := by
    simp [A, pairVar, Matrix.diagonal]
  have hB : MeasurableSet (ballEvent (N := 3) (d := d) 0 1 R) := by
    change MeasurableSet {r : Config 3 d | ‖r 0 - r 1‖ ≤ R}
    exact measurableSet_le (by fun_prop) measurable_const
  have hpre : T ⁻¹' ballEvent 0 1 R = ballEvent i j R := by
    ext r
    change ‖(r i - r j) - 0‖ ≤ R ↔ ‖r i - r j‖ ≤ R
    simp only [sub_zero]
  have hpair :
      pairProb ((skewModel hd).map T) 0 1 R = pairProb (skewModel hd) i j R := by
    change (((skewModel hd).map T) (ballEvent 0 1 R)).toReal =
      ((skewModel hd) (ballEvent i j R)).toReal
    rw [Measure.map_apply (by fun_prop) hB, hpre]
  calc
    pairProb (skewModel hd) i j R =
        pairProb ((skewModel hd).map T) 0 1 R := hpair.symm
    _ = (stdGaussian (Space d)).real
        {z | Real.sqrt (pairVar A 0 1) * ‖z‖ ≤ R} :=
      pairProb_eq_std haux 0 1 R
    _ = pairProb μ' i j R := by
      rw [hv]
      exact (pairProb_eq_std hμ' i j R).symm

/-- Negative thresholds have zero probability, including in dimension zero. -/
private theorem skew_chiSqCDF_eq_zero_of_neg (n : ℕ) {t : ℝ} (ht : t < 0) :
    chiSqCDF n t = 0 := by
  have hset : {z : Space n | ‖z‖ ^ 2 ≤ t} = ∅ := by
    ext z
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hz
    nlinarith [sq_nonneg ‖z‖]
  simp [chiSqCDF, hset]

/-- Positive thresholds have positive probability, including in dimension zero. -/
private theorem skew_chiSqCDF_pos (n : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < chiSqCDF n t := by
  by_cases hn : 1 ≤ n
  · have hlt := chiSqCDF_lt hn (x := 0) (y := t) (by norm_num) ht
    rw [chiSqCDF_eq_zero_of_nonpos hn (by norm_num : (0 : ℝ) ≤ 0)] at hlt
    exact hlt
  · have hn0 : n = 0 := by omega
    subst n
    have hset : {z : Space 0 | ‖z‖ ^ 2 ≤ t} = univ := by
      ext z
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      have hz : z = 0 := Subsingleton.elim _ _
      simpa [hz] using le_of_lt ht
    simp [chiSqCDF, hset]

/-- Conditional contact probability after fixing the first two coordinates. -/
private def skewContactProfile (d : ℕ) (R : ℝ) (z : Space 2) : ℝ :=
  chiSqCDF (d - 2) (R ^ 2 - ‖z‖ ^ 2)

private theorem skewContactProfile_memLp (d : ℕ) (R : ℝ) :
    MemLp (skewContactProfile d R) 2 (stdGaussian (Space 2)) := by
  have hm : Measurable (skewContactProfile d R) := by
    unfold skewContactProfile
    exact (chiSqCDF_monotone (d := d - 2)).measurable.comp (by fun_prop)
  apply MemLp.of_bound hm.aestronglyMeasurable 1
  filter_upwards [] with z
  change ‖chiSqCDF (d - 2) (R ^ 2 - ‖z‖ ^ 2)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (chiSqCDF_nonneg _)]
  exact chiSqCDF_le_one _

/-- The profile vanishes outside the radius and is positive inside it. Both regions
have positive Gaussian measure, so the profile is not almost everywhere constant. -/
private theorem skewContactProfile_not_ae_constant (d : ℕ) (R : ℝ) (hR : 0 < R) :
    ∀ c : ℝ, ¬ skewContactProfile d R =ᵐ[stdGaussian (Space 2)] (fun _ => c) := by
  have hzero (z : Space 2) (hz : R < ‖z‖) :
      skewContactProfile d R z = 0 := by
    apply skew_chiSqCDF_eq_zero_of_neg
    nlinarith [norm_nonneg z]
  have hpos (z : Space 2) (hz : ‖z‖ < R) :
      0 < skewContactProfile d R z := by
    apply skew_chiSqCDF_pos
    nlinarith [norm_nonneg z]
  have hinpos :
      0 < stdGaussian (Space 2) {z : Space 2 | ‖z‖ < R} := by
    apply stdGaussian_pos_of_isOpen (isOpen_lt continuous_norm continuous_const)
    exact ⟨0, by simpa using hR⟩
  have houtpos :
      0 < stdGaussian (Space 2) {z : Space 2 | R < ‖z‖} := by
    apply stdGaussian_pos_of_isOpen (isOpen_lt continuous_const continuous_norm)
    refine ⟨EuclideanSpace.single (0 : Fin 2) (R + 1), ?_⟩
    change R < ‖PiLp.single (β := fun _ : Fin 2 => ℝ) 2
      (0 : Fin 2) (R + 1 : ℝ)‖
    simpa only [PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < R + 1)] using (lt_add_one R)
  intro c hc
  have hexc :
      stdGaussian (Space 2) {z | skewContactProfile d R z ≠ c} = 0 :=
    ae_iff.mp hc
  have hc0 : c = 0 := by
    by_contra hc0
    have hz :
        stdGaussian (Space 2) {z : Space 2 | R < ‖z‖} = 0 := by
      apply measure_mono_null ?_ hexc
      intro z hz
      change skewContactProfile d R z ≠ c
      rw [hzero z hz]
      exact Ne.symm hc0
    exact (ne_of_gt houtpos) hz
  subst c
  have hz :
      stdGaussian (Space 2) {z : Space 2 | ‖z‖ < R} = 0 := by
    apply measure_mono_null ?_ hexc
    intro z hz
    exact ne_of_gt (hpos z hz)
  exact (ne_of_gt hinpos) hz

/-- Strict second-moment inequality for a nonconstant square-integrable real variable. -/
private theorem skew_integral_sq_gt_sq_integral
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf : MemLp f 2 ν)
    (hne : ∀ c : ℝ, ¬ f =ᵐ[ν] (fun _ => c)) :
    (∫ z, f z ∂ν) ^ 2 < ∫ z, f z * f z ∂ν := by
  have hI : Integrable f ν := hf.integrable (by norm_num)
  have hI2 : Integrable (fun z => f z * f z) ν :=
    hf.integrable_mul hf
  let m : ℝ := ∫ z, f z ∂ν
  have hIL : Integrable (fun z => (2 * m) * f z) ν :=
    hI.const_mul (2 * m)
  have hformula :
      Var[f; ν] = (∫ z, f z * f z ∂ν) - (∫ z, f z ∂ν) ^ 2 := by
    rw [variance_eq_integral hf.aestronglyMeasurable.aemeasurable]
    have hfun :
        (fun z => (f z - ∫ x, f x ∂ν) ^ 2) =
          (fun z => (f z * f z - (2 * m) * f z) + m * m) := by
      funext z
      dsimp [m]
      ring
    have hadd := integral_add (hI2.sub hIL) (integrable_const (m * m))
    have hsub := integral_sub hI2 hIL
    simp only [Pi.sub_apply] at hadd hsub
    rw [hfun, hadd, hsub, integral_const_mul]
    simp [m] <;> ring
  have hvnonneg : 0 ≤ Var[f; ν] := by
    rw [variance_eq_integral hf.aestronglyMeasurable.aemeasurable]
    exact integral_nonneg (fun z => sq_nonneg _)
  have hvne : Var[f; ν] ≠ 0 := by
    intro hv
    exact hne (∫ z, f z ∂ν) (ae_eq_integral_of_variance_eq_zero hf hv)
  have hvpos : 0 < Var[f; ν] :=
    lt_of_le_of_ne hvnonneg (Ne.symm hvne)
  rw [hformula] at hvpos
  linarith

/-- The squared contribution of the two coordinates shared by the flanks. -/
private def skewHeadSq {d : ℕ} (hd : 2 ≤ d) (u : Space d) : ℝ :=
  u ⟨0, by omega⟩ ^ 2 + u ⟨1, by omega⟩ ^ 2

/-- The squared contribution of the remaining coordinates. -/
private def skewTailSq {d : ℕ} (u : Space d) : ℝ :=
  ∑ x : Fin d, if 2 ≤ x.val then u x ^ 2 else 0

/-- Separate the first two squared coordinates from the remaining squared norm. -/
private theorem skew_norm_sq_eq_head_add_tail {d : ℕ} (hd : 2 ≤ d)
    (u : Space d) :
    ‖u‖ ^ 2 = skewHeadSq hd u + skewTailSq u := by
  classical
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  have hpoint (x : Fin d) :
      u x ^ 2 =
        (if x = a then u a ^ 2 else 0) +
          (if x = b then u b ^ 2 else 0) +
          (if 2 ≤ x.val then u x ^ 2 else 0) := by
    by_cases hxa : x = a
    · subst x
      simp [a, b]
    · by_cases hxb : x = b
      · subst x
        simp [a, b]
      · have hx0 : x.val ≠ 0 := by
          intro hx
          apply hxa
          exact Fin.ext hx
        have hx1 : x.val ≠ 1 := by
          intro hx
          apply hxb
          exact Fin.ext hx
        have htail : 2 ≤ x.val := by omega
        simp [hxa, hxb, htail]
  calc
    ‖u‖ ^ 2 = ∑ x : Fin d, u x ^ 2 :=
      EuclideanSpace.real_norm_sq_eq u
    _ = (∑ x : Fin d,
        ((if x = a then u a ^ 2 else 0) +
          (if x = b then u b ^ 2 else 0) +
          (if 2 ≤ x.val then u x ^ 2 else 0))) := by
      apply Finset.sum_congr rfl
      intro x _
      exact hpoint x
    _ = skewHeadSq hd u + skewTailSq u := by
      simp [Finset.sum_add_distrib, skewHeadSq, skewTailSq, a, b]

/-- Rotation preserves the shared squared contribution, while the other
coordinates of the second flank come from the independent vector. -/
private theorem skew_flank_norm_sq {d : ℕ} (hd : 2 ≤ d)
    (p : Space d × Space d) :
    ‖(skewConfig hd p) 2‖ ^ 2 =
      skewHeadSq hd p.1 + skewTailSq p.2 := by
  calc
    ‖(skewConfig hd p) 2‖ ^ 2 =
        skewHeadSq hd ((skewConfig hd p) 2) +
          skewTailSq ((skewConfig hd p) 2) :=
      skew_norm_sq_eq_head_add_tail hd _
    _ = skewHeadSq hd p.1 + skewTailSq p.2 := by
      congr 1
      · simp [skewHeadSq, skewConfig, add_comm]
      · unfold skewTailSq
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : 2 ≤ x.val
        · have hx0 : x.val ≠ 0 := by omega
          have hx1 : x.val ≠ 1 := by omega
          simp [skewConfig, hx, hx0, hx1]
        · simp [hx]

/-- Pull the wedge event back to the two independent standard Gaussian vectors.
The resulting event has exactly the shared-energy form used in conditioning. -/
private theorem skewModel_wedge_eq_energy {d : ℕ} (hd : 2 ≤ d)
    (R : ℝ) (hR : 0 ≤ R) :
    wedgeProb (skewModel hd) 0 1 2 R R =
      ((stdGaussian (Space d)).prod (stdGaussian (Space d))).real
        {p : Space d × Space d |
          skewHeadSq hd p.1 + skewTailSq p.1 ≤ R ^ 2 ∧
          skewHeadSq hd p.1 + skewTailSq p.2 ≤ R ^ 2} := by
  have hB (i j : Fin 3) :
      MeasurableSet (ballEvent (N := 3) (d := d) i j R) := by
    change MeasurableSet {r : Config 3 d | ‖r i - r j‖ ≤ R}
    exact measurableSet_le (by fun_prop) measurable_const
  have hpre :
      skewConfig hd ⁻¹'
          (ballEvent 0 1 R ∩ ballEvent 1 2 R) =
        {p : Space d × Space d |
          skewHeadSq hd p.1 + skewTailSq p.1 ≤ R ^ 2 ∧
          skewHeadSq hd p.1 + skewTailSq p.2 ≤ R ^ 2} := by
    ext p
    change
      (‖(skewConfig hd p) 0 - (skewConfig hd p) 1‖ ≤ R ∧
        ‖(skewConfig hd p) 1 - (skewConfig hd p) 2‖ ≤ R) ↔
      (skewHeadSq hd p.1 + skewTailSq p.1 ≤ R ^ 2 ∧
        skewHeadSq hd p.1 + skewTailSq p.2 ≤ R ^ 2)
    have hsq (v : Space d) : ‖v‖ ≤ R ↔ ‖v‖ ^ 2 ≤ R ^ 2 := by
      constructor <;> intro h <;> nlinarith [norm_nonneg v]
    have hleft :
        ‖(skewConfig hd p) 0 - (skewConfig hd p) 1‖ ^ 2 =
          skewHeadSq hd p.1 + skewTailSq p.1 := by
      simpa [skewConfig] using
        (skew_norm_sq_eq_head_add_tail hd p.1)
    have hright :
        ‖(skewConfig hd p) 1 - (skewConfig hd p) 2‖ ^ 2 =
          skewHeadSq hd p.1 + skewTailSq p.2 := by
      simpa [skewConfig] using (skew_flank_norm_sq hd p)
    rw [hsq, hsq, hleft, hright]
  have hm : Measurable (skewConfig hd) :=
    (skewConfigCLM hd).measurable
  change
    ((((stdGaussian (Space d)).prod (stdGaussian (Space d))).map
      (skewConfig hd)) (ballEvent 0 1 R ∩ ballEvent 1 2 R)).toReal = _
  rw [Measure.map_apply hm ((hB 0 1).inter (hB 1 2)), hpre]
  rfl

private theorem skewHeadSq_measurable {d : ℕ} (hd : 2 ≤ d) : Measurable (skewHeadSq hd) := by
  unfold skewHeadSq
  exact (by fun_prop : Continuous fun u : Space d =>
    u ⟨0, by omega⟩ ^ 2 + u ⟨1, by omega⟩ ^ 2).measurable

private theorem skewTailSq_measurable {d : ℕ} : Measurable (skewTailSq (d := d)) := by
  unfold skewTailSq
  refine Finset.measurable_fun_sum _ fun x _ => ?_
  split_ifs
  · exact (by fun_prop : Continuous fun u : Space d => u x ^ 2).measurable
  · exact measurable_const

private theorem skewHeadSq_glue {n : ℕ} (hd : 2 ≤ 2 + n) (p : Space 2 × Space n) :
    skewHeadSq hd (glue p) = ‖p.1‖ ^ 2 := by
  have h0 : glue p ⟨0, by omega⟩ = p.1 0 := glue_left p 0
  have h1 : glue p ⟨1, by omega⟩ = p.1 1 := glue_left p 1
  rw [skewHeadSq, h0, h1, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem skewTailSq_glue {n : ℕ} (p : Space 2 × Space n) :
    skewTailSq (glue p) = ‖p.2‖ ^ 2 := by
  rw [skewTailSq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  have h1 : ∀ i : Fin 2, ¬ 2 ≤ (Fin.castAdd n i).val := fun i => by
    rw [Fin.val_castAdd]
    omega
  have h2 : ∀ i : Fin n, 2 ≤ (Fin.natAdd 2 i).val := fun i => by
    rw [Fin.val_natAdd]
    omega
  simp only [h1, h2, ite_true, ite_false, Finset.sum_const_zero, zero_add, glue_right]

/-- With independent flanks the wedge probability is the square of the pair probability. -/
private theorem skew_iso_wedge {d : ℕ} {μ' : Measure (Config 3 d)}
    (hμ' : IsIsoGaussian μ' skewS) (R : ℝ) (hR : 0 ≤ R) :
    wedgeProb μ' 0 1 2 R R = chiSqCDF d (R ^ 2) ^ 2 := by
  have hlaw := pair_law hμ' 0 1 2 (σ := 1) (τ := 1) (ρ := 0) (by norm_num)
    (by
      simp [skewS, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply])
    (by
      simp [skewS, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply])
    (by
      simp [skewS, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply])
  set T : Set (Space d × Space d) := {x | ‖x‖ ≤ R} ×ˢ {x | ‖x‖ ≤ R} with hT
  have hb : MeasurableSet {x : Space d | ‖x‖ ≤ R} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hTm : MeasurableSet T := hb.prod hb
  have h1 : (fun r : Config 3 d => (r 0 - r 1, r 2 - r 1)) ⁻¹' T =
      ballEvent 0 1 R ∩ ballEvent 1 2 R := by
    ext r
    change (‖r 0 - r 1‖ ≤ R ∧ ‖r 2 - r 1‖ ≤ R) ↔ (‖r 0 - r 1‖ ≤ R ∧ ‖r 1 - r 2‖ ≤ R)
    rw [norm_sub_rev (r 2) (r 1)]
  have h2 : (fun p : Space d × Space d => ((1 : ℝ) • p.1,
      (1 : ℝ) • ((0 : ℝ) • p.1 + √(1 - (0 : ℝ) ^ 2) • p.2))) ⁻¹' T = T := by
    ext p
    simp [hT]
  have hm1 : Measurable fun r : Config 3 d => (r 0 - r 1, r 2 - r 1) :=
    (by fun_prop : Continuous fun r : Config 3 d => (r 0 - r 1, r 2 - r 1)).measurable
  have hm2 : Measurable fun p : Space d × Space d => ((1 : ℝ) • p.1,
      (1 : ℝ) • ((0 : ℝ) • p.1 + √(1 - (0 : ℝ) ^ 2) • p.2)) :=
    (by fun_prop : Continuous fun p : Space d × Space d => ((1 : ℝ) • p.1,
      (1 : ℝ) • ((0 : ℝ) • p.1 + √(1 - (0 : ℝ) ^ 2) • p.2))).measurable
  rw [wedgeProb, ← h1, ← map_measureReal_apply hm1 hTm, hlaw, map_measureReal_apply hm2 hTm, h2, hT,
    measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, chiSqCDF_sq hR, sq]
  rfl

/-- Split a standard Gaussian vector into its first two coordinates and the rest. -/
private theorem skewModel_wedge_representation {d : ℕ} (hd : 2 ≤ d)
    {μ' : Measure (Config 3 d)} (hμ' : IsIsoGaussian μ' skewS)
    (R : ℝ) (hR : 0 < R) :
    wedgeProb μ' 0 1 2 R R =
        (∫ z : Space 2, skewContactProfile d R z ∂stdGaussian (Space 2)) ^ 2 ∧
      wedgeProb (skewModel hd) 0 1 2 R R =
        ∫ z : Space 2,
          skewContactProfile d R z * skewContactProfile d R z
          ∂stdGaussian (Space 2) := by
  rw [skewModel_wedge_eq_energy hd R hR.le, skew_iso_wedge hμ' R hR.le]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hprof : ∀ z : Space 2, skewContactProfile (2 + n) R z = chiSqCDF n (R ^ 2 - ‖z‖ ^ 2) := by
    intro z
    rw [skewContactProfile, Nat.add_sub_cancel_left]
  simp only [hprof]
  exact ⟨by rw [chiSqCDF_split], shared_split n (R ^ 2) (skewHeadSq hd) skewTailSq
    (skewHeadSq_measurable hd) skewTailSq_measurable (skewHeadSq_glue hd) skewTailSq_glue⟩

/-- The remaining strict comparison comes from the positive variance of the
conditional contact probability given the first two squared coordinates. -/
private theorem skewModel_wedge_lt {d : ℕ} (hd : 2 ≤ d)
    {μ' : Measure (Config 3 d)} (hμ' : IsIsoGaussian μ' skewS)
    (R : ℝ) (hR : 0 < R) :
    wedgeProb μ' 0 1 2 R R < wedgeProb (skewModel hd) 0 1 2 R R := by
  obtain ⟨hiso, hskew⟩ := skewModel_wedge_representation hd hμ' R hR
  rw [hiso, hskew]
  exact skew_integral_sq_gt_sq_integral
    (skewContactProfile_memLp d R)
    (skewContactProfile_not_ae_constant d R hR)

/-- Remaining probability step: identify all pair laws, then obtain the strict wedge
comparison from the variance of the conditional contact probability. -/
private theorem skewModel_probabilities {d : ℕ} (hd : 2 ≤ d)
    {μ' : Measure (Config 3 d)} (hμ' : IsIsoGaussian μ' skewS)
    (R : ℝ) (hR : 0 < R) :
    (∀ i j, pairProb (skewModel hd) i j R = pairProb μ' i j R) ∧
      wedgeProb μ' 0 1 2 R R < wedgeProb (skewModel hd) 0 1 2 R R := by
  exact ⟨fun i j => skewModel_pairProb hd hμ' i j R,
    skewModel_wedge_lt hd hμ' R hR⟩

/-- For every `d ≥ 2` a centered Gaussian polymer with scalar covariances of all pair differences,
the same as those of an isotropic Gaussian polymer, can have a nonzero skew-symmetric cross block
between `𝐫_1 - 𝐫_2` and `𝐫_3 - 𝐫_2`. All pair probabilities then agree, but the wedge probability at
locus `2` is strictly larger, at every positive cutoff. -/
public theorem skew_block_proof {d : ℕ} (hd : 2 ≤ d) :
    ∃ (μ μ' : Measure (Config 3 d)) (S : Matrix (Fin 3) (Fin 3) ℝ), IsCenteredGaussian μ ∧
      IsIsoGaussian μ' S ∧
      (∀ (i j : Fin 3) (x y : Fin d), ∫ r, (r i - r j) x * (r i - r j) y ∂μ =
        if x = y then pairVar S i j else 0) ∧
      (∀ x y : Fin d, ∫ r, (r 0 - r 1) x * (r 2 - r 1) y ∂μ =
        -∫ r, (r 0 - r 1) y * (r 2 - r 1) x ∂μ) ∧
      (∃ x y : Fin d, ∫ r, (r 0 - r 1) x * (r 2 - r 1) y ∂μ ≠ 0) ∧
      ∀ R : ℝ, 0 < R → (∀ i j, pairProb μ i j R = pairProb μ' i j R) ∧
        wedgeProb μ' 0 1 2 R R < wedgeProb μ 0 1 2 R R := by
  obtain ⟨hcenter, hInt, hMom⟩ := skewModel_moments hd
  have hcross (x y : Fin d) :
      ∫ r, (r 0 - r 1) x * (r 2 - r 1) y ∂skewModel hd = skewK x y := by
    rw [integral_pair_coords hInt 0 1 2 1 x y,
      hMom 0 2 x y, hMom 0 1 x y, hMom 1 2 x y, hMom 1 1 x y]
    exact skewSecond_cross x y
  obtain ⟨μ', hμ'⟩ := exists_isIsoGaussian (d := d) skewS_posSemidef
  refine ⟨skewModel hd, μ', skewS, hcenter, hμ', ?_, ?_, ?_, ?_⟩
  · intro i j x y
    rw [integral_pair_coords hInt i j i j x y,
      hMom i i x y, hMom i j x y, hMom j i x y, hMom j j x y]
    exact skewSecond_pair i j x y
  · intro x y
    rw [hcross x y, hcross y x]
    exact skewK_skew x y
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
    rw [hcross]
    norm_num [skewK]
  · intro R hR
    exact skewModel_probabilities hd hμ' R hR

end ChromatinGCI
