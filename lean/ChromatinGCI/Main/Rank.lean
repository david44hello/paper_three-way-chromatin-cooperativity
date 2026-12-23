-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Proofs.Realizable
public import ChromatinGCI.Proofs.ChiSq
public import ChromatinGCI.Main.Quantile
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic

/-! # Theorem 3(1): every rank up to `N - 1` occurs -/

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix

noncomputable section
namespace ChromatinGCI

private theorem rank_chiSqCDF_mem_Ioo {d : ℕ} (hd : 1 ≤ d) {x : ℝ}
    (hx : 0 < x) :
    chiSqCDF d x ∈ Ioo (0 : ℝ) 1 := by
  have hzero : chiSqCDF d 0 = 0 :=
    chiSqCDF_eq_zero_of_nonpos hd le_rfl
  constructor
  · simpa only [hzero] using
      (chiSqCDF_lt hd (show (0 : ℝ) ≤ 0 from le_rfl) hx)
  · exact
      (chiSqCDF_lt hd hx.le (lt_add_of_pos_right x zero_lt_one)).trans_le
        (chiSqCDF_le_one (x + 1))

private theorem rank_pairProb_mem_Ioo
    {N d : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
    {μ : Measure (Config N d)}
    (hd : 1 ≤ d) (hμ : IsIsoGaussian μ S)
    {R : ℝ} (hR : 0 < R) {i j : Fin N}
    (hv : 0 < pairVar S i j) :
    pairProb μ i j R ∈ Ioo (0 : ℝ) 1 := by
  rw [pairProb_eq_chiSqCDF hμ hR hv]
  exact rank_chiSqCDF_mem_Ioo hd (div_pos (sq_pos_of_pos hR) hv)

private theorem rank_doubleCenter_smul {N : ℕ} (c : ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) :
    doubleCenter (c • D) = c • doubleCenter D := by
  ext i j
  simp only [doubleCenter, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  ring

/-- Positive pair variances identify the quantile distance matrix and hence its
double centering, without any further probabilistic assumptions. -/
private theorem rank_edmGram_eq
    {N d : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
    {μ : Measure (Config N d)}
    (hd : 1 ≤ d) (hμ : IsIsoGaussian μ S)
    {R : ℝ} (hR : 0 < R)
    (hv : ∀ i j, i ≠ j → 0 < pairVar S i j) :
    edmGram d (Matrix.of fun i j => pairProb μ i j R) =
      (R ^ 2)⁻¹ • (centering N * S * centering N) := by
  have hD :
      quantileDist (fun i j => chiSqInv d (pairProb μ i j R)) =
        (R ^ 2)⁻¹ • (Matrix.of fun i j => pairVar S i j) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [quantileDist, pairVar, two_mul]
    · have hp : pairProb μ i j R ∈ Ioo (0 : ℝ) 1 :=
        rank_pairProb_mem_Ioo hd hμ hR (hv i j hij)
      have hq :
          chiSqInv d (pairProb μ i j R) = R ^ 2 / pairVar S i j :=
        ((chiSq_quantile_spec hd hp).2.2
          (R ^ 2 / pairVar S i j)
          (div_pos (sq_pos_of_pos hR) (hv i j hij))
          (pairProb_eq_chiSqCDF hμ hR (hv i j hij)).symm).symm
      change
        (if i = j then 0 else (chiSqInv d (pairProb μ i j R))⁻¹) =
          (R ^ 2)⁻¹ * pairVar S i j
      rw [if_neg hij, hq]
      simp [div_eq_mul_inv, mul_comm]
  change
    doubleCenter (quantileDist (fun i j => chiSqInv d (pairProb μ i j R))) =
      (R ^ 2)⁻¹ • (centering N * S * centering N)
  rw [hD, rank_doubleCenter_smul, doubleCenter_pairVar]

/-- A Gram matrix has pair variances equal to squared row distances. -/
private theorem rank_gram_pairVar {N r : ℕ}
    (X : Matrix (Fin N) (Fin r) ℝ) (i j : Fin N) :
    pairVar (X * Xᵀ) i j = ∑ k, (X i k - X j k) ^ 2 := by
  simp only [pairVar, Matrix.mul_apply, Matrix.transpose_apply]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

private theorem rank_gram_pairVar_pos {N r : ℕ}
    (X : Matrix (Fin N) (Fin r) ℝ) (i j : Fin N) (k : Fin r)
    (hne : X i k ≠ X j k) :
    0 < pairVar (X * Xᵀ) i j := by
  rw [rank_gram_pairVar]
  exact lt_of_lt_of_le
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    (Finset.single_le_sum
      (fun l _ => sq_nonneg (X i l - X j l))
      (Finset.mem_univ k))

/-- The first coordinate records the row index. The remaining coordinates
are coordinate indicators. Thus all rows are distinct, row zero is zero,
and rows `1, ..., r` detect every vector in the kernel. -/
private def rank_rowMatrix (N r : ℕ) : Matrix (Fin N) (Fin r) ℝ :=
  Matrix.of fun i k =>
    if k.val = 0 then (i.val : ℝ)
    else if i.val = k.val then 1 else 0

private theorem rank_rowMatrix_mulVec_injective {N r : ℕ}
    (hr : 1 ≤ r) (hrN : r + 1 ≤ N) :
    Function.Injective (rank_rowMatrix N r).mulVec := by
  classical
  let z : Fin r := ⟨0, by omega⟩
  let t : Fin N := ⟨r, by omega⟩
  have hker : ∀ v : Fin r → ℝ,
      (rank_rowMatrix N r).mulVec v = 0 → v = 0 := by
    intro v hv
    have ht :
        ((rank_rowMatrix N r).mulVec v) t = (r : ℝ) * v z := by
      change (∑ k, rank_rowMatrix N r t k * v k) = _
      rw [Finset.sum_eq_single z]
      · simp [rank_rowMatrix, t, z]
      · intro k hk hkz
        have hk0 : k.val ≠ 0 := by
          intro he
          apply hkz
          exact Fin.ext he
        have hkr : r ≠ k.val := by omega
        simp [rank_rowMatrix, t, hk0, hkr]
      · simp
    have hv0 : v z = 0 := by
      have he : (r : ℝ) * v z = 0 := by
        rw [← ht, hv]
        rfl
      exact (mul_eq_zero.mp he).resolve_left
        (by exact_mod_cast (by omega : r ≠ 0))
    funext k
    by_cases hk : k = z
    · subst k
      exact hv0
    · let i : Fin N := ⟨k.val, by omega⟩
      have hk0 : k.val ≠ 0 := by
        intro he
        apply hk
        exact Fin.ext he
      have hi :
          ((rank_rowMatrix N r).mulVec v) i = v k := by
        change (∑ l, rank_rowMatrix N r i l * v l) = _
        rw [Finset.sum_eq_single k]
        · simp [rank_rowMatrix, i, hk0]
        · intro l hl hlk
          by_cases hl0 : l.val = 0
          · have hlz : l = z := Fin.ext hl0
            subst l
            simp [hv0]
          · have hkl : k.val ≠ l.val := by
              intro he
              exact hlk (Fin.ext he.symm)
            simp [rank_rowMatrix, i, hl0, hkl]
        · simp
      have hvi := congrFun hv i
      rw [hi] at hvi
      exact hvi
  intro u v huv
  have hsub : (rank_rowMatrix N r).mulVec (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  exact sub_eq_zero.mp (hker (u - v) hsub)

private theorem rank_centering_mulVec_apply {N : ℕ}
    (w : Fin N → ℝ) (i : Fin N) :
    (centering N *ᵥ w) i =
      w i - ∑ j, ((1 : ℝ) / N) * w j := by
  rw [centering, Matrix.sub_mulVec, Matrix.one_mulVec]
  rfl

/-- The remaining rank algebra: an injective row matrix with a zero row
retains full column rank after centering. Gram formation and nonzero
scalar multiplication then preserve this rank. -/
private theorem rank_gram_centering_of_injective {N r : ℕ}
    (X : Matrix (Fin N) (Fin r) ℝ) (o : Fin N)
    (hzero : ∀ k, X o k = 0)
    (hinj : Function.Injective X.mulVec)
    (c : ℝ) (hc : c ≠ 0) :
    (X * Xᵀ).rank = r ∧
      (c • (centering N * (X * Xᵀ) * centering N)).rank = r := by
  classical
  have hker : ∀ v : Fin r → ℝ,
      (centering N * X).mulVec v = 0 → v = 0 := by
    intro v hv
    have hcent : centering N *ᵥ (X *ᵥ v) = 0 := by
      simpa only [Matrix.mulVec_mulVec] using hv
    have ho : (X *ᵥ v) o = 0 := by
      simp [Matrix.mulVec, dotProduct, hzero]
    have hsum : (∑ j, ((1 : ℝ) / N) * (X *ᵥ v) j) = 0 := by
      have hh := congrFun hcent o
      rw [rank_centering_mulVec_apply, ho] at hh
      simpa only [Pi.zero_apply, zero_sub, neg_eq_zero] using hh
    have hXv : X *ᵥ v = 0 := by
      funext i
      have hh := congrFun hcent i
      rw [rank_centering_mulVec_apply, hsum, sub_zero] at hh
      exact hh
    apply hinj
    simpa only [Matrix.mulVec_zero] using hXv
  have hHXinj : Function.Injective (centering N * X).mulVec := by
    intro u v huv
    have hsub : (centering N * X).mulVec (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    exact sub_eq_zero.mp (hker (u - v) hsub)
  have hXrank : X.rank = r := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin r)), Fintype.card_fin]
  have hHXrank : (centering N * X).rank = r := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hHXinj,
      Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin r)), Fintype.card_fin]
  have hgram :
      centering N * (X * Xᵀ) * centering N =
        (centering N * X) * (centering N * X)ᵀ := by
    rw [Matrix.transpose_mul, centering_transpose]
    simp only [Matrix.mul_assoc]
  constructor
  · rw [Matrix.rank_self_mul_transpose, hXrank]
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero hc),
      hgram, Matrix.rank_self_mul_transpose, hHXrank]

/-- A covariance of rank `r` with positive pair variances, whose centered
covariance still has rank `r`. -/
private theorem rank_covariance_witness {N r : ℕ}
    (hr : 1 ≤ r) (hrN : r + 1 ≤ N) (c : ℝ) (hc : c ≠ 0) :
    ∃ S : Matrix (Fin N) (Fin N) ℝ,
      S.PosSemidef ∧ S.rank = r ∧
      (∀ i j, i ≠ j → 0 < pairVar S i j) ∧
      (c • (centering N * S * centering N)).rank = r := by
  let X := rank_rowMatrix N r
  let o : Fin N := ⟨0, by omega⟩
  have hzero : ∀ k, X o k = 0 := by
    intro k
    by_cases hk : k.val = 0
    · simp [X, o, rank_rowMatrix, hk]
    · simp [X, o, rank_rowMatrix, hk, Ne.symm hk]
  have hinj : Function.Injective X.mulVec :=
    rank_rowMatrix_mulVec_injective hr hrN
  obtain ⟨hSrank, hCrank⟩ :=
    rank_gram_centering_of_injective X o hzero hinj c hc
  refine ⟨X * Xᵀ, ?_, hSrank, ?_, hCrank⟩
  · have htrans : Xᴴ = Xᵀ := by
      ext i j
      simp
    rw [← htrans]
    exact Matrix.posSemidef_self_mul_conjTranspose X
  · intro i j hij
    let z : Fin r := ⟨0, by omega⟩
    apply rank_gram_pairVar_pos X i j z
    have hne : (i.val : ℝ) ≠ (j.val : ℝ) := by
      intro he
      apply hij
      apply Fin.ext
      exact_mod_cast he
    simpa [X, rank_rowMatrix, z] using hne

/-- **Theorem 3(1), the rank.** For `d ≥ 1`, a cutoff `R > 0` and every `1 ≤ r ≤ N - 1` some isotropic Gaussian polymer of `N` loci
in `ℝ^d`, with all pair probabilities strictly between `0` and `1`, has a covariance matrix `Σ` and a
matrix `G(P)` of rank `r`: the rank is not limited by the dimension `d`. -/
public theorem rank_proof {N d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hrN : r + 1 ≤ N) (R : ℝ)
    (hR : 0 < R) :
    ∃ (S : Matrix (Fin N) (Fin N) ℝ) (μ : Measure (Config N d)), S.PosSemidef ∧
      S.rank = r ∧ IsIsoGaussian μ S ∧
      (∀ i j, i ≠ j → pairProb μ i j R ∈ Ioo (0 : ℝ) 1) ∧
      (edmGram d (Matrix.of fun i j => pairProb μ i j R)).rank = r := by
  obtain ⟨S, hS, hrank, hv, hcenterRank⟩ :=
    rank_covariance_witness (N := N) (r := r) hr hrN ((R ^ 2)⁻¹)
      (inv_ne_zero (ne_of_gt (sq_pos_of_pos hR)))
  obtain ⟨μ, hμ⟩ := exists_isIsoGaussian (d := d) hS
  refine ⟨S, μ, hS, hrank, hμ, ?_, ?_⟩
  · intro i j hij
    exact rank_pairProb_mem_Ioo hd hμ hR (hv i j hij)
  · rw [rank_edmGram_eq hd hμ hR hv]
    exact hcenterRank

end ChromatinGCI
