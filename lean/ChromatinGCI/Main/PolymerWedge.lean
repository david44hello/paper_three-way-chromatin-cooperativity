-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Main.Quantile
public import ChromatinGCI.Proofs.RhoCorr
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import ChromatinGCI.Proofs.Triangle
public import ChromatinGCI.Proofs.Realizable
public import ChromatinGCI.Proofs.Bridge

/-! # Theorem 2(3): from the polymer to the pair of Gaussian vectors -/

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix

noncomputable section
namespace ChromatinGCI

open scoped RealInnerProductSpace in
/-- The law of the pair `(𝐫_i - 𝐫_j, 𝐫_k - 𝐫_j)` of an isotropic Gaussian polymer. -/
public theorem pair_law {N d : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} {μ : Measure (Config N d)}
    (hμ : IsIsoGaussian μ S) (i j k : Fin N) {σ τ ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (h1 : (Pi.single i 1 - Pi.single j 1 : Fin N → ℝ) ⬝ᵥ S.mulVec (Pi.single i 1 - Pi.single j 1) =
      σ ^ 2)
    (h2 : (Pi.single k 1 - Pi.single j 1 : Fin N → ℝ) ⬝ᵥ S.mulVec (Pi.single k 1 - Pi.single j 1) =
      τ ^ 2)
    (h3 : (Pi.single i 1 - Pi.single j 1 : Fin N → ℝ) ⬝ᵥ S.mulVec (Pi.single k 1 - Pi.single j 1) =
      ρ * σ * τ) :
    μ.map (fun r => (r i - r j, r k - r j)) =
      ((stdGaussian (Space d)).prod (stdGaussian (Space d))).map
        fun p => (σ • p.1, τ • (ρ • p.1 + √(1 - ρ ^ 2) • p.2)) := by
  haveI := hμ.1
  have hw : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  let T : Config N d →L[ℝ] Space d × Space d :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Space d) i -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Space d) j).prod
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Space d) k -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Space d) j)
  let U : Space d × Space d →L[ℝ] Space d × Space d :=
    (σ • ContinuousLinearMap.fst ℝ (Space d) (Space d)).prod
      (τ • (ρ • ContinuousLinearMap.fst ℝ (Space d) (Space d) +
        √(1 - ρ ^ 2) • ContinuousLinearMap.snd ℝ (Space d) (Space d)))
  have hT : (fun r : Config N d => (r i - r j, r k - r j)) = ⇑T := by funext r; simp [T]
  have hU : (fun p : Space d × Space d => (σ • p.1, τ • (ρ • p.1 + √(1 - ρ ^ 2) • p.2))) = ⇑U := by
    funext p; simp [U]
  rw [hT, hU]
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  -- the two halves of the functional
  obtain ⟨s, hs⟩ : ∃ s : Space d, ∀ x, ⟪s, x⟫ = L (x, 0) :=
    ⟨(InnerProductSpace.toDual ℝ (Space d)).symm
      (L.comp (ContinuousLinearMap.inl ℝ (Space d) (Space d))), fun x => by
        rw [InnerProductSpace.toDual_symm_apply]; simp⟩
  obtain ⟨t, ht⟩ : ∃ t : Space d, ∀ y, ⟪t, y⟫ = L (0, y) :=
    ⟨(InnerProductSpace.toDual ℝ (Space d)).symm
      (L.comp (ContinuousLinearMap.inr ℝ (Space d) (Space d))), fun x => by
        rw [InnerProductSpace.toDual_symm_apply]; simp⟩
  have hL : ∀ x y : Space d, L (x, y) = ⟪s, x⟫ + ⟪t, y⟫ := by
    intro x y
    rw [hs, ht, ← map_add]; simp
  -- left side
  have hLT : ∀ r, L (T r) = linF (Pi.single i 1 - Pi.single j 1) (fun a => s a) r +
      linF (Pi.single k 1 - Pi.single j 1) (fun a => t a) r := by
    intro r
    have e : ∀ (v : Space d) (m l : Fin N), ⟪v, r m - r l⟫ =
        linF (Pi.single m 1 - Pi.single l 1) (fun a => v a) r := by
      intro v m l
      simp [linF, PiLp.inner_apply, Pi.single_apply, sub_mul, Finset.sum_sub_distrib, mul_sub,
        mul_comm]
    rw [← hT]
    simp only [hL, e]
  have hmean : ∫ r, L (T r) ∂μ = 0 := by
    have h := (L.comp T).integral_comp_id_comm (μ := μ) IsGaussian.integrable_id
    rw [hμ.2.1, map_zero] at h
    exact h
  have hvar : Var[fun r => L (T r); μ] = ‖s‖ ^ 2 * σ ^ 2 + 2 * ⟪s, t⟫ * (ρ * σ * τ) +
      ‖t‖ ^ 2 * τ ^ 2 := by
    rw [variance_eq_integral (by fun_prop), hmean]
    simp only [sub_zero, hLT]
    have m1 := integral_linF_mul hμ (Pi.single i 1 - Pi.single j 1) (Pi.single i 1 - Pi.single j 1)
      (fun a => s a) (fun a => s a)
    have m2 := integral_linF_mul hμ (Pi.single i 1 - Pi.single j 1) (Pi.single k 1 - Pi.single j 1)
      (fun a => s a) (fun a => t a)
    have m3 := integral_linF_mul hμ (Pi.single k 1 - Pi.single j 1) (Pi.single k 1 - Pi.single j 1)
      (fun a => t a) (fun a => t a)
    have i1 := integrable_linF_mul μ (Pi.single i 1 - Pi.single j 1) (Pi.single i 1 - Pi.single j 1)
      (fun a => s a) (fun a => s a)
    have i2 := integrable_linF_mul μ (Pi.single i 1 - Pi.single j 1) (Pi.single k 1 - Pi.single j 1)
      (fun a => s a) (fun a => t a)
    have i3 := integrable_linF_mul μ (Pi.single k 1 - Pi.single j 1) (Pi.single k 1 - Pi.single j 1)
      (fun a => t a) (fun a => t a)
    generalize linF (N := N) (Pi.single i 1 - Pi.single j 1) (fun a => s a) = F at *
    generalize linF (N := N) (Pi.single k 1 - Pi.single j 1) (fun a => t a) = G at *
    have e : ∀ r, (F r + G r) ^ 2 = F r * F r + (2 * (F r * G r) + G r * G r) := fun r => by ring
    simp only [e]
    have i4 : Integrable (fun r => 2 * (F r * G r) + G r * G r) μ := (i2.const_mul 2).add i3
    rw [integral_add i1 i4, integral_add (i2.const_mul 2) i3, integral_const_mul, m1, m2, m3,
      h1, h2, h3]
    have n1 : ∑ a, s a * s a = ‖s‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun a _ => by ring
    have n2 : ∑ a, t a * t a = ‖t‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun a _ => by ring
    have n3 : ∑ a, s a * t a = ⟪s, t⟫ := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun a _ => by simp [mul_comm]
    rw [n1, n2, n3]; ring
  have hleft : charFunDual (μ.map T) L = Complex.exp (-((‖s‖ ^ 2 * σ ^ 2 +
      2 * ⟪s, t⟫ * (ρ * σ * τ) + ‖t‖ ^ 2 * τ ^ 2 : ℝ) : ℂ) / 2) := by
    have h := IsGaussian.charFunDual_eq (μ := μ) (L.comp T)
    have e1 : charFunDual (μ.map T) L = charFunDual μ (L.comp T) := by rw [charFunDual_map]
    have e2 : ∫ x, (((L.comp T) x : ℝ) : ℂ) ∂μ = 0 := by
      rw [integral_complex_ofReal]
      exact_mod_cast hmean
    have e3 : Var[(L.comp T : Config N d → ℝ); μ] = _ := hvar
    rw [e1, h, e2, e3]
    congr 1; push_cast; ring
  -- right side
  have hinl : (L.comp U).comp (ContinuousLinearMap.inl ℝ (Space d) (Space d)) =
      InnerProductSpace.toDual ℝ (Space d) (σ • s + (τ * ρ) • t) := by
    ext x
    have : U (x, 0) = (σ • x, τ • (ρ • x + √(1 - ρ ^ 2) • (0 : Space d))) := by rw [← hU]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, this, hL,
      InnerProductSpace.toDual_apply_apply, smul_zero, add_zero, inner_add_left,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hinr : (L.comp U).comp (ContinuousLinearMap.inr ℝ (Space d) (Space d)) =
      InnerProductSpace.toDual ℝ (Space d) ((τ * √(1 - ρ ^ 2)) • t) := by
    ext x
    have : U (0, x) = (σ • (0 : Space d), τ • (ρ • (0 : Space d) + √(1 - ρ ^ 2) • x)) := by rw [← hU]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, this, hL,
      InnerProductSpace.toDual_apply_apply, smul_zero, zero_add, inner_zero_right,
      real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hleft, charFunDual_map, charFunDual_prod, hinl, hinr, charFunDual_stdGaussian,
    charFunDual_stdGaussian, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    ← Complex.exp_add]
  congr 1
  have n1 : ‖σ • s + (τ * ρ) • t‖ ^ 2 = ‖s‖ ^ 2 * σ ^ 2 + 2 * ⟪s, t⟫ * (ρ * σ * τ) +
      ‖t‖ ^ 2 * (τ * ρ) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have n2 : ‖(τ * √(1 - ρ ^ 2)) • t‖ ^ 2 = ‖t‖ ^ 2 * (τ ^ 2 * (1 - ρ ^ 2)) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hw]; ring
  have n3 : ‖s‖ ^ 2 * σ ^ 2 + 2 * ⟪s, t⟫ * (ρ * σ * τ) + ‖t‖ ^ 2 * τ ^ 2 =
      ‖σ • s + (τ * ρ) • t‖ ^ 2 + ‖(τ * √(1 - ρ ^ 2)) • t‖ ^ 2 := by rw [n1, n2]; ring
  rw [n3]
  push_cast
  ring

theorem pairRadius_spec {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    0 < pairRadius d p ∧ chiSqCDF d (pairRadius d p ^ 2) = p := by
  obtain ⟨h1, h2, -⟩ := chiSq_quantile_spec hd hp
  refine ⟨Real.sqrt_pos.2 h1, ?_⟩
  rw [pairRadius, Real.sq_sqrt h1.le, h2]

/-- In an isotropic Gaussian polymer the three pair probabilities of a triplet fix `ρ ∈ [-1, 1]`, and
the wedge and clique probabilities are `P^{Gauss}_{j;ik}(a, b; ρ)` and `P^{Gauss}_{ijk}(a, b, c)`. -/
public theorem polymer_manifold_proof {N d : ℕ} (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (S : Matrix (Fin N) (Fin N) ℝ) (μ : Measure (Config N d)) (hμ : IsIsoGaussian μ S)
    (i j k : Fin N) (h01 : pairProb μ i j R ∈ Ioo (0 : ℝ) 1 ∧ pairProb μ j k R ∈ Ioo (0 : ℝ) 1 ∧
      pairProb μ i k R ∈ Ioo (0 : ℝ) 1) :
    let a := pairRadius d (pairProb μ i j R)
    let b := pairRadius d (pairProb μ j k R)
    let ρ := pairRho d (pairProb μ i j R) (pairProb μ j k R) (pairProb μ i k R)
    ρ ∈ Icc (-1 : ℝ) 1 ∧
      (∀ x : Fin d, 0 < ∫ r, (r i - r j) x ^ 2 ∂μ ∧ 0 < ∫ r, (r k - r j) x ^ 2 ∂μ ∧
        ρ = (∫ r, (r i - r j) x * (r k - r j) x ∂μ) /
          (√(∫ r, (r i - r j) x ^ 2 ∂μ) * √(∫ r, (r k - r j) x ^ 2 ∂μ))) ∧
      wedgeProb μ i j k R R = wedgeGauss d a b ρ ∧
      cliqueProb μ i j k R R R = cliqueGauss d a b ρ := by
  intro a b ρ
  obtain ⟨ha, hqa⟩ := pairRadius_spec hd h01.1
  obtain ⟨hb, hqb⟩ := pairRadius_spec hd h01.2.1
  obtain ⟨hc, hqc⟩ := pairRadius_spec hd h01.2.2
  have hρ : ρ ∈ Icc (-1 : ℝ) 1 :=
    thm2_3_rho_mem_Icc_proof hd R hR S μ hμ i j k _ _ _ ha hb hc h01 hqa hqb hqc
  have hcorr := thm2_3_rho_eq_corr_proof hd R hR S μ hμ i j k _ _ _ ha hb hc h01 hqa hqb hqc
  obtain ⟨hv1, ia⟩ := inv_eq_sqrt_pairVar_div hd hμ hR h01.1.2 ha hqa
  obtain ⟨hv2, ib⟩ := inv_eq_sqrt_pairVar_div hd hμ hR h01.2.1.2 hb hqb
  have hsym := isoGaussian_symm hd hμ
  have hkj : pairVar S k j = pairVar S j k := by unfold pairVar; rw [hsym k j]; ring
  have hs1 : 0 < √(pairVar S i j) := Real.sqrt_pos.2 hv1
  have hs2 : 0 < √(pairVar S j k) := Real.sqrt_pos.2 hv2
  have hlaw := pair_law hμ i j k (σ := √(pairVar S i j)) (τ := √(pairVar S j k)) hρ
    (by rw [quad_single_sub, Real.sq_sqrt hv1.le, hsym j i]; unfold pairVar; ring)
    (by rw [quad_single_sub, Real.sq_sqrt hv2.le, hsym j k]; unfold pairVar; rw [hsym j k]; ring)
    (by
      have h := hcorr ⟨0, hd⟩
      rw [integral_coord_sub_mul hμ, integral_coord_sub_sq hd hμ, integral_coord_sub_sq hd hμ,
        hkj] at h
      have h' : ρ = (S i k - S i j - S j k + S j j) / (√(pairVar S i j) * √(pairVar S j k)) := h
      rw [bil_single_sub, h']
      field_simp)
  have hra : R / √(pairVar S i j) = a := by
    have : a = (a⁻¹)⁻¹ := (inv_inv a).symm
    rw [this, show a⁻¹ = √(pairVar S i j) / R from ia, inv_div]
  have hrb : R / √(pairVar S j k) = b := by
    have : b = (b⁻¹)⁻¹ := (inv_inv b).symm
    rw [this, show b⁻¹ = √(pairVar S j k) / R from ib, inv_div]
  have hm : Measurable fun r : Config N d => (r i - r j, r k - r j) :=
    (by fun_prop : Continuous fun r : Config N d => (r i - r j, r k - r j)).measurable
  have hmU : Measurable fun p : Space d × Space d => (√(pairVar S i j) • p.1,
      √(pairVar S j k) • (ρ • p.1 + √(1 - ρ ^ 2) • p.2)) :=
    (by fun_prop : Continuous fun p : Space d × Space d => (√(pairVar S i j) • p.1,
      √(pairVar S j k) • (ρ • p.1 + √(1 - ρ ^ 2) • p.2))).measurable
  have hn : ∀ {c : ℝ} (_ : 0 < c) (v : Space d), ‖c • v‖ ≤ R ↔ ‖v‖ ≤ R / c := by
    intro c hc v
    rw [norm_smul, Real.norm_of_nonneg hc.le, le_div_iff₀' hc]
  refine ⟨hρ, fun x => ⟨?_, ?_, hcorr x⟩, ?_, ?_⟩
  · rw [integral_coord_sub_sq hd hμ]; exact hv1
  · rw [integral_coord_sub_sq hd hμ, hkj]; exact hv2
  · have hS : MeasurableSet {q : Space d × Space d | ‖q.1‖ ≤ R ∧ ‖q.2‖ ≤ R} :=
      (measurableSet_le measurable_fst.norm measurable_const).inter
        (measurableSet_le measurable_snd.norm measurable_const)
    have h1 : wedgeProb μ i j k R R = (μ.map fun r => (r i - r j, r k - r j)).real
        {q | ‖q.1‖ ≤ R ∧ ‖q.2‖ ≤ R} := by
      rw [map_measureReal_apply hm hS, wedgeProb]
      congr 1
      ext r
      simp [ballEvent, norm_sub_rev (r j) (r k)]
    rw [h1, hlaw, map_measureReal_apply hmU hS, wedgeGauss]
    congr 1
    ext p
    simp only [mem_preimage, mem_ofPred_eq, hn hs1, hn hs2, hra, hrb]
  · have hS : MeasurableSet {q : Space d × Space d | ‖q.1‖ ≤ R ∧ ‖q.2‖ ≤ R ∧ ‖q.1 - q.2‖ ≤ R} := by
      have hc : Continuous fun q : Space d × Space d => ‖q.1 - q.2‖ := by fun_prop
      exact (measurableSet_le measurable_fst.norm measurable_const).inter
        ((measurableSet_le measurable_snd.norm measurable_const).inter
          (measurableSet_le hc.measurable measurable_const))
    have h1 : cliqueProb μ i j k R R R = (μ.map fun r => (r i - r j, r k - r j)).real
        {q | ‖q.1‖ ≤ R ∧ ‖q.2‖ ≤ R ∧ ‖q.1 - q.2‖ ≤ R} := by
      rw [map_measureReal_apply hm hS, cliqueProb]
      congr 1
      ext r
      simp [ballEvent, norm_sub_rev (r j) (r k), and_assoc]
    rw [h1, hlaw, map_measureReal_apply hmU hS, cliqueGauss]
    congr 1
    ext p
    have e : ‖√(pairVar S i j) • p.1 - √(pairVar S j k) • (ρ • p.1 + √(1 - ρ ^ 2) • p.2)‖ ≤ R ↔
        ‖a⁻¹ • p.1 - b⁻¹ • (ρ • p.1 + √(1 - ρ ^ 2) • p.2)‖ ≤ 1 := by
      have h2 : √(pairVar S i j) • p.1 - √(pairVar S j k) • (ρ • p.1 + √(1 - ρ ^ 2) • p.2) =
          R • (a⁻¹ • p.1 - b⁻¹ • (ρ • p.1 + √(1 - ρ ^ 2) • p.2)) := by
        rw [show a⁻¹ = √(pairVar S i j) / R from ia, show b⁻¹ = √(pairVar S j k) / R from ib,
          smul_sub, smul_smul, smul_smul, mul_div_cancel₀ _ hR.ne', mul_div_cancel₀ _ hR.ne']
      rw [h2, norm_smul, Real.norm_of_nonneg hR.le]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    simp only [mem_preimage, mem_ofPred_eq, hn hs1, hn hs2, hra, hrb, e]

end ChromatinGCI
