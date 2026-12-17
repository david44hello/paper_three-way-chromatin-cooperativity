-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Contact
public import ChromatinGCI.Defs.Polymer
public import ChromatinGCI.Defs.ExpFamily
public import ChromatinGCI.Defs.Models
public import ChromatinGCI.Proofs.GCI
public import ChromatinGCI.Proofs.ScaleMixture
public import ChromatinGCI.Proofs.PolymerGCI
public import ChromatinGCI.Proofs.Dropout
public import ChromatinGCI.Proofs.StickyEnd
public import ChromatinGCI.Proofs.Tether
public import ChromatinGCI.Proofs.Entropy
public import ChromatinGCI.Proofs.BinaryKL
public import ChromatinGCI.Proofs.Response
public import ChromatinGCI.Proofs.Interior
public import ChromatinGCI.Proofs.Remarks
public import ChromatinGCI.Proofs.Anchor
public import ChromatinGCI.Proofs.Selection
public import ChromatinGCI.Proofs.ThreeLoci
public import ChromatinGCI.Proofs.Spectral
public import ChromatinGCI.Proofs.Thm6Algebra
public import ChromatinGCI.Proofs.LoewnerPairVar
public import ChromatinGCI.Proofs.ScalarBlocks
public import ChromatinGCI.Proofs.Packing
public import ChromatinGCI.Proofs.Realizable
public import ChromatinGCI.Proofs.Loewner
public import ChromatinGCI.Proofs.Royen
public import ChromatinGCI.Proofs.RhoCorr
public import ChromatinGCI.Proofs.Glue
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Sym.Sym2

/-!
# Paper statements for "Cohesin Depletion Flips Three-Way Chromatin Cooperativity from Negative
to Positive"

One declaration per formalized claim, named by the theorem and part of the paper.

One cited result enters as a named hypothesis: `KissingThree` (the kissing number of `ℝ³` is
`12`, [SVW53]) in Theorem 5(1). Royen's Gaussian correlation inequality [Roy14; LM17], used in
Theorem 2(1)-(2), is proved here (`thm2_1_gaussian_correlation`). The pair-variance comparison
that the proof of Theorem 5(3a) draws from Löwner's inverse order [Loe34] and Csiszár's
Pythagorean identity [Csi75] are also proved here, not assumed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology InformationTheory

noncomputable section
namespace ChromatinGCI

/-! ## Standing setup -/

/-- The `χ²_d` quantile: for `d ≥ 1` every `p ∈ (0,1)` has exactly one positive quantile
`F_{χ²_d}^{-1}(p) > 0`. -/
theorem chiSq_quantile_existsUnique {d : ℕ} (hd : 1 ≤ d) (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃! q : ℝ, 0 < q ∧ chiSqCDF d q = p := by
  exact chiSq_quantile_existsUnique_proof hd p hp

/-! ## Theorem 1 (Interior pairwise Hi-C blindness) -/

/-- **Theorem 1(1).** For a contact map `P` in the relative interior of the realizable set,
there is a unique coupling vector `J* ∈ V` with `𝔼_{p_{J*}}[C] = P`. -/
theorem thm1_1_unique_twin {X : Type*} [MeasurableSpace X] {m : ℕ} (μ₀ : Measure X)
    [IsProbabilityMeasure μ₀] (C : X → Fin m → ℝ) (hC : Measurable C)
    (hC01 : ∀ x a, C x a ∈ Icc (0 : ℝ) 1) (P : Fin m → ℝ)
    (hP : P ∈ intrinsicInterior ℝ (realizable μ₀ C)) :
    ∃! J : Fin m → ℝ, J ∈ tangentSpace μ₀ C ∧ meanVec (pairFamily μ₀ C J) C = P := by
  exact interior_matching hC hC01 hP

/-- **Theorem 1(2).** Csiszár's Pythagorean identity: for every `μ ≪ μ₀` with `𝔼_μ[C] = P`
and `D_KL(μ ‖ μ₀) < ∞`, and every `p_J` in the family,
`D_KL(μ ‖ p_J) = D_KL(μ ‖ p_{J*}) + D_KL(p_{J*} ‖ p_J)`. -/
theorem thm1_2_pythagoras {X : Type*} [MeasurableSpace X] {m : ℕ} (μ₀ : Measure X)
    [IsProbabilityMeasure μ₀] (C : X → Fin m → ℝ) (hC : Measurable C)
    (hC01 : ∀ x a, C x a ∈ Icc (0 : ℝ) 1) (P Jstar : Fin m → ℝ)
    (hJ : meanVec (pairFamily μ₀ C Jstar) C = P) (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : μ ≪ μ₀) (hμP : meanVec μ C = P) (hKL : klDiv μ μ₀ ≠ ⊤) (J : Fin m → ℝ) :
    klDiv μ (pairFamily μ₀ C J) =
      klDiv μ (pairFamily μ₀ C Jstar) + klDiv (pairFamily μ₀ C Jstar) (pairFamily μ₀ C J) := by
  exact pair_pythagoras hC hC01 hKL (hμP.trans hJ.symm) J

/-- **Theorem 1(2), the minimizer.** `p_{J*}` uniquely minimizes `D_KL(μ ‖ μ₀)` among all
ensembles `μ ≪ μ₀` sharing the contact map `P` (competitors of infinite divergence included). -/
theorem thm1_2_unique_minimizer {X : Type*} [MeasurableSpace X] {m : ℕ} (μ₀ : Measure X)
    [IsProbabilityMeasure μ₀] (C : X → Fin m → ℝ) (hC : Measurable C)
    (hC01 : ∀ x a, C x a ∈ Icc (0 : ℝ) 1) (P Jstar : Fin m → ℝ)
    (hJ : meanVec (pairFamily μ₀ C Jstar) C = P) (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : μ ≪ μ₀) (hμP : meanVec μ C = P) :
    klDiv (pairFamily μ₀ C Jstar) μ₀ ≠ ⊤ ∧ klDiv (pairFamily μ₀ C Jstar) μ₀ ≤ klDiv μ μ₀ ∧
      (klDiv μ μ₀ = klDiv (pairFamily μ₀ C Jstar) μ₀ → μ = pairFamily μ₀ C Jstar) := by
  exact thm1_2_unique_minimizer_proof μ₀ C hC hC01 P Jstar hJ μ hμ hμP

/-- **Remark after Theorem 1.** `P ∈ relint 𝒫(μ₀)` holds whenever `μ` and `μ₀` are mutually
absolutely continuous. -/
theorem remark1_mutual_ac_relint {X : Type*} [MeasurableSpace X] {m : ℕ} (μ₀ : Measure X)
    [IsProbabilityMeasure μ₀] (C : X → Fin m → ℝ) (hC : Measurable C)
    (hC01 : ∀ x a, C x a ∈ Icc (0 : ℝ) 1) (μ : Measure X) [IsProbabilityMeasure μ]
    (h1 : μ ≪ μ₀) (h2 : μ₀ ≪ μ) :
    meanVec μ C ∈ intrinsicInterior ℝ (realizable μ₀ C) := by
  exact mutual_ac_interior hC hC01 h1 h2

/-- **Remark after Theorem 1.** When `V = {0}`, every contact is `μ₀`-a.s. constant and
`J* = 0 ∈ V`. -/
theorem remark1_V_trivial {X : Type*} [MeasurableSpace X] {m : ℕ} (μ₀ : Measure X)
    [IsProbabilityMeasure μ₀] (C : X → Fin m → ℝ) (hC : Measurable C)
    (hC01 : ∀ x a, C x a ∈ Icc (0 : ℝ) 1) (hV : tangentSpace μ₀ C = ⊥) :
    (∀ a, ∃ c : ℝ, ∀ᵐ x ∂μ₀, C x a = c) ∧
      ∀ P ∈ realizable μ₀ C, meanVec (pairFamily μ₀ C 0) C = P := by
  exact zero_tangent hC hC01 hV

/-! ## Theorem 2 (Universal Gaussian positive cooperativity) -/

/-- **Proof of Theorem 2(1): Royen's Gaussian correlation inequality** [Roy14; LM17]. For every
centered Gaussian measure `γ` on `ℝⁿ` and all nonempty closed symmetric convex sets `K, L`,
`γ(K ∩ L) ≥ γ(K) γ(L)`. -/
theorem thm2_1_gaussian_correlation : RoyenGCI := by
  exact royenGCI_proof

/-- **Theorem 2(1).** If the difference vector of the polymer is centered Gaussian, then for
nonempty closed convex symmetric contact sets and every partition `S = S₁ ⊔ S₂`,
`ℙ(⋂_S E_e) ≥ ℙ(⋂_{S₁} E_e) ℙ(⋂_{S₂} E_e) ≥ ∏_S ℙ(E_e)`. -/
theorem thm2_1_partition {N d : ℕ} [NeZero N] (μ : Measure (Config N d))
    [IsProbabilityMeasure μ] (hμ : IsCenteredGaussian (μ.map diffVec)) {ι : Type*}
    [DecidableEq ι] (edge : ι → Fin N × Fin N) (B : ι → Set (Space d))
    (hB : ∀ e, ContactBody (B e)) (S₁ S₂ : Finset ι) (hS : Disjoint S₁ S₂) :
    μ.real (⋂ e ∈ S₁, contactEvent (edge e).1 (edge e).2 (B e)) *
        μ.real (⋂ e ∈ S₂, contactEvent (edge e).1 (edge e).2 (B e)) ≤
      μ.real (⋂ e ∈ S₁ ∪ S₂, contactEvent (edge e).1 (edge e).2 (B e)) ∧
    ∏ e ∈ S₁ ∪ S₂, μ.real (contactEvent (edge e).1 (edge e).2 (B e)) ≤
      μ.real (⋂ e ∈ S₁, contactEvent (edge e).1 (edge e).2 (B e)) *
        μ.real (⋂ e ∈ S₂, contactEvent (edge e).1 (edge e).2 (B e)) := by
  exact diff_partition (hμ.correlated royenGCI_proof) (fun e => (edge e).1) (fun e => (edge e).2) B hB S₁ S₂ hS

/-- **Theorem 2(1), triplets.** Every triplet satisfies `𝒬_{j;ik} ≥ 1` and
`P_ijk ≥ P_ij P_jk P_ik`. -/
theorem thm2_1_triplet {N d : ℕ} [NeZero N] (μ : Measure (Config N d))
    [IsProbabilityMeasure μ] (hμ : IsCenteredGaussian (μ.map diffVec)) (i j k : Fin N)
    (Rij Rjk Rik : ℝ) (hij : 0 < Rij) (hjk : 0 < Rjk) (hik : 0 < Rik) :
    (0 < pairProb μ i j Rij → 0 < pairProb μ j k Rjk → 1 ≤ coop μ i j k Rij Rjk) ∧
      pairProb μ i j Rij * pairProb μ j k Rjk * pairProb μ i k Rik ≤
        cliqueProb μ i j k Rij Rjk Rik := by
  exact diff_triplet (hμ.correlated royenGCI_proof) i j k Rij Rjk Rik hij hjk hik

/-- **Theorem 2(2).** If the difference vector is `ξ · 𝐙` with `𝐙` centered Gaussian and
`ξ > 0` an independent random scale, then `ℙ(⋂_S E_e) ≥ ∏_S ℙ(E_e)` and `𝒬_{j;ik} ≥ 1`. -/
theorem thm2_2_scale_mixture {N d : ℕ} [NeZero N]
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ] (ν : Measure (Ioi (0 : ℝ)))
    [IsProbabilityMeasure ν] (γ : Measure (Config N d)) (hγ : IsCenteredGaussian γ)
    (hμ : μ.map diffVec = scaleMixture ν γ) {ι : Type*} [DecidableEq ι]
    (edge : ι → Fin N × Fin N) (B : ι → Set (Space d)) (hB : ∀ e, ContactBody (B e))
    (S : Finset ι) (i j k : Fin N) (Rij Rjk : ℝ) (hij : 0 < Rij) (hjk : 0 < Rjk) :
    ∏ e ∈ S, μ.real (contactEvent (edge e).1 (edge e).2 (B e)) ≤
        μ.real (⋂ e ∈ S, contactEvent (edge e).1 (edge e).2 (B e)) ∧
      (0 < pairProb μ i j Rij → 0 < pairProb μ j k Rjk → 1 ≤ coop μ i j k Rij Rjk) := by
  have hc := diff_scale_correlated royenGCI_proof ν γ hγ hμ
  refine ⟨?_, (diff_triplet hc i j k Rij Rjk Rjk hij hjk hjk).1⟩
  have h := (diff_partition hc (fun e => (edge e).1) (fun e => (edge e).2) B hB S ∅
    (Finset.disjoint_empty_right S)).2
  simpa using h

/-- **Theorem 2(3), scalar blocks.** Joint `O(d)`-rotational invariance of a Gaussian polymer
law forces scalar cross-covariance blocks `𝔼[(𝐫_i)_a (𝐫_j)_b] = c_ij δ_ab`. -/
theorem thm2_3_scalar_blocks {N d : ℕ} (μ : Measure (Config N d)) [IsGaussian μ]
    (hinv : ∀ A : Space d ≃ₗᵢ[ℝ] Space d, μ.map (fun r i => A (r i)) = μ) (i j : Fin N) :
    ∃ c : ℝ, ∀ a b : Fin d, ∫ r, (r i) a * (r j) b ∂μ = if a = b then c else 0 := by
  exact thm2_3_scalar_blocks_proof μ hinv i j

/-- **Theorem 2(3), realizable triplets.** For a jointly isotropic Gaussian polymer with common
cutoff `R_c`, the quantiles `a² = F^{-1}(P_ij)`, `b² = F^{-1}(P_jk)`, `c² = F^{-1}(P_ik)` give a
vertex-`j` Law-of-Cosines correlation `ρ = (a⁻² + b⁻² - c⁻²) / (2 a⁻¹ b⁻¹) ∈ [-1, 1]`. -/
theorem thm2_3_rho_mem_Icc {N d : ℕ} (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (S : Matrix (Fin N) (Fin N) ℝ) (μ : Measure (Config N d)) (hμ : IsIsoGaussian μ S)
    (i j k : Fin N) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h01 : pairProb μ i j R ∈ Ioo (0 : ℝ) 1 ∧ pairProb μ j k R ∈ Ioo (0 : ℝ) 1 ∧
      pairProb μ i k R ∈ Ioo (0 : ℝ) 1)
    (hqa : chiSqCDF d (a ^ 2) = pairProb μ i j R) (hqb : chiSqCDF d (b ^ 2) = pairProb μ j k R)
    (hqc : chiSqCDF d (c ^ 2) = pairProb μ i k R) :
    (a⁻¹ ^ 2 + b⁻¹ ^ 2 - c⁻¹ ^ 2) / (2 * a⁻¹ * b⁻¹) ∈ Icc (-1 : ℝ) 1 := by
  exact thm2_3_rho_mem_Icc_proof hd R hR S μ hμ i j k a b c ha hb hc h01 hqa hqb hqc

/-- **Theorem 2(3), the correlation.** The Law-of-Cosines `ρ` is the correlation of each
coordinate of `𝐫_i - 𝐫_j` with the same coordinate of `𝐫_k - 𝐫_j`:
`ρ = Cov((𝐫_i - 𝐫_j)_a, (𝐫_k - 𝐫_j)_a) / (σ_ij σ_jk)`. -/
theorem thm2_3_rho_eq_corr {N d : ℕ} (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (S : Matrix (Fin N) (Fin N) ℝ) (μ : Measure (Config N d)) (hμ : IsIsoGaussian μ S)
    (i j k : Fin N) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h01 : pairProb μ i j R ∈ Ioo (0 : ℝ) 1 ∧ pairProb μ j k R ∈ Ioo (0 : ℝ) 1 ∧
      pairProb μ i k R ∈ Ioo (0 : ℝ) 1)
    (hqa : chiSqCDF d (a ^ 2) = pairProb μ i j R) (hqb : chiSqCDF d (b ^ 2) = pairProb μ j k R)
    (hqc : chiSqCDF d (c ^ 2) = pairProb μ i k R) (t : Fin d) :
    (a⁻¹ ^ 2 + b⁻¹ ^ 2 - c⁻¹ ^ 2) / (2 * a⁻¹ * b⁻¹) =
      (∫ r, (r i - r j) t * (r k - r j) t ∂μ) /
        (Real.sqrt (∫ r, (r i - r j) t ^ 2 ∂μ) * Real.sqrt (∫ r, (r k - r j) t ^ 2 ∂μ)) := by
  exact thm2_3_rho_eq_corr_proof hd R hR S μ hμ i j k a b c ha hb hc h01 hqa hqb hqc t

/-- **Theorem 2(3), singular boundary.** At `|ρ| = 1`,
`P_{j;ik}^{Gauss} = min(P_ij, P_jk)`. -/
theorem thm2_3_boundary {N d : ℕ} (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (S : Matrix (Fin N) (Fin N) ℝ) (μ : Measure (Config N d)) (hμ : IsIsoGaussian μ S)
    (i j k : Fin N) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h01 : pairProb μ i j R ∈ Ioo (0 : ℝ) 1 ∧ pairProb μ j k R ∈ Ioo (0 : ℝ) 1 ∧
      pairProb μ i k R ∈ Ioo (0 : ℝ) 1)
    (hqa : chiSqCDF d (a ^ 2) = pairProb μ i j R) (hqb : chiSqCDF d (b ^ 2) = pairProb μ j k R)
    (hqc : chiSqCDF d (c ^ 2) = pairProb μ i k R)
    (hρ : |(a⁻¹ ^ 2 + b⁻¹ ^ 2 - c⁻¹ ^ 2) / (2 * a⁻¹ * b⁻¹)| = 1) :
    wedgeProb μ i j k R R = min (pairProb μ i j R) (pairProb μ j k R) := by
  exact thm2_3_boundary_proof hd R hR S μ hμ i j k a b c ha hb hc h01 hqa hqb hqc hρ

/-- **Theorem 2(4).** The centering hypothesis is sharp: for loci tethered to collinear
landmarks `(-L,0,0), 0, (L,0,0)` with i.i.d. standard Gaussian noise of size `ε` and cutoff
`R_c = L`, as `ε ↓ 0`: `P_12, P_23 → 1/2`, `P_{2;13} → 1/6`, and `𝒬_{2;13} → 2/3 < 1`; in
particular `𝒬_{2;13} < 1` for all small `ε`. -/
theorem thm2_4_tether (L : ℝ) (hL : 0 < L) :
    Tendsto (fun ε => pairProb (tetherLaw L ε) 0 1 L) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun ε => pairProb (tetherLaw L ε) 1 2 L) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun ε => wedgeProb (tetherLaw L ε) 0 1 2 L L) (𝓝[>] 0) (𝓝 (1 / 6)) ∧
      Tendsto (fun ε => coop (tetherLaw L ε) 0 1 2 L L) (𝓝[>] 0) (𝓝 (2 / 3)) ∧
      (2 / 3 : ℝ) < 1 ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), coop (tetherLaw L ε) 0 1 2 L L < 1 := by
  exact thm2_4_tether_proof L hL

/-! ## Theorem 3 (Pairwise Gaussian realizability and spectral diagnostic) -/

/-- **Theorem 3(1).** A centered isotropic `d`-dimensional Gaussian polymer `𝒩(0, Σ ⊗ I_d)`
(`Σ ⪰ 0`) with cutoff `R_c > 0` reproduces `P_ij` for every pair if and only if
`G(P) = -½ H D(P) H ⪰ 0`. -/
theorem thm3_1_realizable_iff {N d : ℕ} (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (P : Matrix (Fin N) (Fin N) ℝ) (hPsymm : P.IsSymm) (hPdiag : ∀ i, P i i = 1)
    (hP01 : ∀ i j, i ≠ j → P i j ∈ Ioo (0 : ℝ) 1) (q : Fin N → Fin N → ℝ)
    (hq : ∀ i j, i ≠ j → 0 < q i j ∧ chiSqCDF d (q i j) = P i j) :
    (∃ (S : Matrix (Fin N) (Fin N) ℝ) (μ : Measure (Config N d)), S.PosSemidef ∧
        IsIsoGaussian μ S ∧ ∀ i j, i ≠ j → pairProb μ i j R = P i j) ↔
      (doubleCenter (quantileDist q)).PosSemidef := by
  exact thm3_1_realizable_iff_proof hd R hR P hPsymm hPdiag hP01 q hq

/-- **Theorem 3(1), the `𝟏^⊥` form.** For a symmetric `G` with `G 𝟏 = 0`,
`G ⪰ 0 ⟺ λ_min^⊥(G) ≥ 0`. -/
theorem thm3_1_perp_iff {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm)
    (h1 : G.mulVec (fun _ => 1) = 0) :
    G.PosSemidef ↔ 0 ≤ lamMinPerp G := by
  exact thm3_1_perp_iff_proof G hG h1

/-- **Proof of Theorem 3(1), `N = 3`.** For three loci, `G(P) ⪰ 0` amounts to the
`ψ_d`-triangle inequalities, `ψ_d = q^{-1/2}`. -/
theorem thm3_1_three_loci (q : Fin 3 → Fin 3 → ℝ) (hq : ∀ i j, i ≠ j → 0 < q i j)
    (hsymm : ∀ i j, q i j = q j i) :
    (doubleCenter (quantileDist q)).PosSemidef ↔
      ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
        (Real.sqrt (q i k))⁻¹ ≤ (Real.sqrt (q i j))⁻¹ + (Real.sqrt (q j k))⁻¹ := by
  exact thm3_1_three_loci_proof q hq hsymm

/-- **Theorem 3(2).** Every isotropic `d`-dimensional Gaussian polymer obeys the
`ψ_d`-triangle inequality `ψ_d(P_ik) ≤ ψ_d(P_ij) + ψ_d(P_jk)`, where
`ψ_d(p) = [F^{-1}(p)]^{-1/2}`; equivalently `P_ik ≥ F([ψ_d(P_ij) + ψ_d(P_jk)]^{-2})`. -/
theorem thm3_2_psi_triangle {N d : ℕ} (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (S : Matrix (Fin N) (Fin N) ℝ) (μ : Measure (Config N d)) (hμ : IsIsoGaussian μ S)
    (i j k : Fin N) (qij qjk qik : ℝ)
    (h01 : pairProb μ i j R ∈ Ioo (0 : ℝ) 1 ∧ pairProb μ j k R ∈ Ioo (0 : ℝ) 1 ∧
      pairProb μ i k R ∈ Ioo (0 : ℝ) 1)
    (hij : 0 < qij ∧ chiSqCDF d qij = pairProb μ i j R)
    (hjk : 0 < qjk ∧ chiSqCDF d qjk = pairProb μ j k R)
    (hik : 0 < qik ∧ chiSqCDF d qik = pairProb μ i k R) :
    (Real.sqrt qik)⁻¹ ≤ (Real.sqrt qij)⁻¹ + (Real.sqrt qjk)⁻¹ ∧
      chiSqCDF d (((Real.sqrt qij)⁻¹ + (Real.sqrt qjk)⁻¹)⁻¹ ^ 2) ≤ pairProb μ i k R := by
  exact thm3_2_psi_triangle_proof hd R hR S μ hμ i j k qij qjk qik h01 hij hjk hik

/-- **Theorem 3(2), the case `P_ij = P_jk = 1/2` in `d = 3`.** Then
`P_ik ≥ F_{χ²_3}(F_{χ²_3}^{-1}(0.5)/4)`. -/
theorem thm3_2_half {N : ℕ} (R : ℝ) (hR : 0 < R) (S : Matrix (Fin N) (Fin N) ℝ)
    (μ : Measure (Config N 3)) (hμ : IsIsoGaussian μ S) (i j k : Fin N)
    (hik01 : pairProb μ i k R ∈ Ioo (0 : ℝ) 1)
    (hij : pairProb μ i j R = 1 / 2) (hjk : pairProb μ j k R = 1 / 2) (qh : ℝ)
    (hqh : 0 < qh ∧ chiSqCDF 3 qh = 1 / 2) :
    chiSqCDF 3 (qh / 4) ≤ pairProb μ i k R := by
  exact thm3_2_half_proof R hR S μ hμ i j k hik01 hij hjk qh hqh

/-- **Theorem 3(3).** `G(P) 𝟏 = 0`. -/
theorem thm3_3_kernel {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) :
    (doubleCenter D).mulVec (fun _ => 1) = 0 := by
  exact thm3_3_kernel_proof D

/-- **Theorem 3(3).** `A ↦ λ_min^⊥(A)` is concave. -/
theorem thm3_3_concave {N : ℕ} :
    ConcaveOn ℝ (univ : Set (Matrix (Fin N) (Fin N) ℝ)) lamMinPerp := by
  exact thm3_3_concave_proof

/-- **Theorem 3(3).** Jensen: `𝔼[λ_min^⊥(Ĝ)] ≤ λ_min^⊥(𝔼[Ĝ])` for a random matrix `Ĝ` with
integrable entries. -/
theorem thm3_3_jensen {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω)
    [IsProbabilityMeasure Pr] (G : Ω → Matrix (Fin N) (Fin N) ℝ)
    (hG : ∀ i j, Integrable (fun ω => G ω i j) Pr) :
    ∫ ω, lamMinPerp (G ω) ∂Pr ≤ lamMinPerp (Matrix.of fun i j => ∫ ω, G ω i j ∂Pr) := by
  exact thm3_3_jensen_proof Pr G hG

/-! ## Theorem 4 (Independent dropout and direct sticky-end suppression) -/

/-- **Theorem 4(1), triplets.** Under independent locus capture (detection events `O_i`
mutually independent and independent of the conformation),
`𝒬̃_{j;ik} = 𝒬_{j;ik} / η_j ≥ 𝒬_{j;ik}` with `η_j = ℙ(O_j)`. -/
theorem thm4_1_wedge {N d : ℕ} (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (O : Fin N → Set Y) (hO : iIndepSet O ν) (hη : ∀ i, 0 < ν.real (O i)) (i j k : Fin N)
    (hji : j ≠ i) (hjk : j ≠ k) (hik : i ≠ k) (Rij Rjk : ℝ) (hPij : 0 < pairProb μ i j Rij)
    (hPjk : 0 < pairProb μ j k Rjk) :
    (μ.prod ν).real ((ballEvent i j Rij ∩ ballEvent j k Rjk) ×ˢ (O j ∩ (O i ∩ O k))) /
        ((μ.prod ν).real (ballEvent i j Rij ×ˢ (O j ∩ O i)) *
          (μ.prod ν).real (ballEvent j k Rjk ×ˢ (O j ∩ O k))) =
      1 / ν.real (O j) * coop μ i j k Rij Rjk ∧
    coop μ i j k Rij Rjk ≤
      (μ.prod ν).real ((ballEvent i j Rij ∩ ballEvent j k Rjk) ×ˢ (O j ∩ (O i ∩ O k))) /
        ((μ.prod ν).real (ballEvent i j Rij ×ˢ (O j ∩ O i)) *
          (μ.prod ν).real (ballEvent j k Rjk ×ˢ (O j ∩ O k))) := by
  exact thm4_1_wedge_proof μ ν O hO hη i j k hji hjk hik Rij Rjk hPij hPjk

/-- **Theorem 4(1), `k`-stars.** `𝒬̃_{j;i_1,…,i_k} = 𝒬_{j;i_1,…,i_k} / η_j^{k-1} ≥ 𝒬`
(individual contact radii `R_{j i}`). -/
theorem thm4_1_star {N d : ℕ} (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (O : Fin N → Set Y) (hO : iIndepSet O ν) (hη : ∀ i, 0 < ν.real (O i)) (j : Fin N)
    (s : Finset (Fin N)) (hs : s.Nonempty) (hjs : j ∉ s) (R : Fin N → ℝ)
    (hP : ∀ i ∈ s, 0 < pairProb μ j i (R i)) :
    (μ.prod ν).real ((⋂ i ∈ s, ballEvent j i (R i)) ×ˢ ⋂ i ∈ insert j s, O i) /
        ∏ i ∈ s, (μ.prod ν).real (ballEvent j i (R i) ×ˢ (O j ∩ O i)) =
      1 / ν.real (O j) ^ (s.card - 1) *
        (μ.real (⋂ i ∈ s, ballEvent j i (R i)) / ∏ i ∈ s, pairProb μ j i (R i)) ∧
    μ.real (⋂ i ∈ s, ballEvent j i (R i)) / ∏ i ∈ s, pairProb μ j i (R i) ≤
      (μ.prod ν).real ((⋂ i ∈ s, ballEvent j i (R i)) ×ˢ ⋂ i ∈ insert j s, O i) /
        ∏ i ∈ s, (μ.prod ν).real (ballEvent j i (R i) ×ˢ (O j ∩ O i)) := by
  exact dropout_star μ ν (fun i => ballEvent j i (R i)) O hO j s hs hjs hP (fun i _ => hη i)

/-- **Theorem 4(1), complete cases.** Conditioning on `{O_i = O_j = O_k = 1}` removes the
capture factor completely: the conditional law of any conformation event is its true law. -/
theorem thm4_1_complete_case {N d : ℕ} (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (O : Fin N → Set Y) (i j k : Fin N) (hpos : 0 < ν.real (O i ∩ O j ∩ O k))
    (A : Set (Config N d)) :
    (μ.prod ν).real (A ×ˢ (O i ∩ O j ∩ O k)) / (μ.prod ν).real (univ ×ˢ (O i ∩ O j ∩ O k)) =
      μ.real A := by
  exact complete_case μ ν A (O i ∩ O j ∩ O k) hpos

/-- **Theorem 4(2).** A fragment with `d_end` free ends ligating uniformly without replacement
to `d_end` of its `D` eligible neighbours (`1 ≤ d_end < D`):
`ℙ(lig_ij ∩ lig_jk) = d_end (d_end - 1) / (D (D - 1))`, `ℙ(lig_ij) = d_end / D`, and
`ℙ(lig_ij ∩ lig_jk) = (1 - 1/d_end)/(1 - 1/D) ℙ(lig_ij) ℙ(lig_jk) < ℙ(lig_ij) ℙ(lig_jk)`. -/
theorem thm4_2_sticky {N : ℕ} (Nb : Finset (Fin N)) (dEnd : ℕ) (i k : Fin N) (hi : i ∈ Nb)
    (hk : k ∈ Nb) (hik : i ≠ k) (hd1 : 1 ≤ dEnd) (hdD : dEnd < Nb.card) :
    ((Finset.powersetCard dEnd Nb).filter (fun t => i ∈ t ∧ k ∈ t)).card /
        ((Finset.powersetCard dEnd Nb).card : ℝ) =
      dEnd * (dEnd - 1) / (Nb.card * (Nb.card - 1)) ∧
    ((Finset.powersetCard dEnd Nb).filter (fun t => i ∈ t)).card /
        ((Finset.powersetCard dEnd Nb).card : ℝ) = dEnd / Nb.card ∧
    ((Finset.powersetCard dEnd Nb).filter (fun t => i ∈ t ∧ k ∈ t)).card /
        ((Finset.powersetCard dEnd Nb).card : ℝ) =
      (1 - 1 / (dEnd : ℝ)) / (1 - 1 / (Nb.card : ℝ)) *
        (((Finset.powersetCard dEnd Nb).filter (fun t => i ∈ t)).card /
          ((Finset.powersetCard dEnd Nb).card : ℝ)) *
        (((Finset.powersetCard dEnd Nb).filter (fun t => k ∈ t)).card /
          ((Finset.powersetCard dEnd Nb).card : ℝ)) ∧
    ((Finset.powersetCard dEnd Nb).filter (fun t => i ∈ t ∧ k ∈ t)).card /
        ((Finset.powersetCard dEnd Nb).card : ℝ) <
      (((Finset.powersetCard dEnd Nb).filter (fun t => i ∈ t)).card /
          ((Finset.powersetCard dEnd Nb).card : ℝ)) *
        (((Finset.powersetCard dEnd Nb).filter (fun t => k ∈ t)).card /
          ((Finset.powersetCard dEnd Nb).card : ℝ)) := by
  exact ⟨sticky_joint Nb dEnd i k hi hk hik hdD.le, sticky_single Nb dEnd i hi hdD.le,
    (sticky_suppression Nb dEnd i k hi hk hik hd1 hdD).1, (sticky_suppression Nb dEnd i k hi hk hik hd1 hdD).2⟩

/-- **Theorem 4(2), regular degree.** For `d_end = 2` and `D ≥ 3` the factor is
`D / (2(D - 1)) ∈ (1/2, 3/4]`. -/
theorem thm4_2_regular (D : ℕ) (hD : 3 ≤ D) :
    (1 - 1 / (2 : ℝ)) / (1 - 1 / (D : ℝ)) = D / (2 * (D - 1)) ∧
      (1 / 2 : ℝ) < D / (2 * (D - 1)) ∧ (D : ℝ) / (2 * (D - 1)) ≤ 3 / 4 := by
  exact sticky_two D hD

/-! ## Theorem 5 (3D packing, 3-way KL, and perturbation–response breaking) -/

/-- **Theorem 5(1), packing inequality.** Every `P ∈ 𝒰_3(N)` satisfies
`∑_{i ∈ S} P_{0i} - ∑_{\{i,j\} ⊆ S} P_ij ≤ 12` for every locus `0` and `S ⊆ [N] \ {0}`. -/
theorem thm5_1_packing (hK : KissingThree) {N : ℕ} (R : ℝ) (hR : 0 < R)
    (P : Fin N → Fin N → ℝ) (hP : P ∈ contactPolytope N 3 R) (o : Fin N) (S : Finset (Fin N))
    (ho : o ∉ S) :
    ∑ i ∈ S, P o i - ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), P i j ≤ 12 := by
  exact thm5_1_packing_proof hK R hR P hP o S ho

/-- **Theorem 5(1), separation.** `𝒰_3(N) ⊊ [0,1]^{N choose 2}` for every `N ≥ 14`. -/
theorem thm5_1_strict_cube (hK : KissingThree) {N : ℕ} (hN : 14 ≤ N) (R : ℝ) (hR : 0 < R) :
    contactPolytope N 3 R ⊆ contactCube N ∧ contactPolytope N 3 R ≠ contactCube N := by
  exact thm5_1_strict_cube_proof hK hN R hR

/-- **Theorem 5(1), dimension.** `𝒰_3(14) ⊊ 𝒰_13(14)`. -/
theorem thm5_1_strict_dim13 (hK : KissingThree) (R : ℝ) (hR : 0 < R) :
    contactPolytope 14 3 R ⊆ contactPolytope 14 13 R ∧
      contactPolytope 14 3 R ≠ contactPolytope 14 13 R := by
  exact thm5_1_strict_dim13_proof hK R hR

/-- **Theorem 5(1), mixtures.** If `P_{0i} > 0` for `i ∈ I` and `P_ij = 0` for `i ≠ j` in
`I`, then any mixture of `K` deterministic 3D conformations realizing `P` has
`K ≥ ⌈|I| / 12⌉`. -/
theorem thm5_1_mixture (hK : KissingThree) {N K : ℕ} (R : ℝ) (hR : 0 < R) (w : Fin K → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) (r : Fin K → Config N 3) (o : Fin N)
    (I : Finset (Fin N)) (hoI : o ∉ I)
    (hpos : ∀ i ∈ I, 0 < ∑ a, w a * contactVec R (r a) o i)
    (hzero : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∑ a, w a * contactVec R (r a) i j = 0) :
    ⌈(I.card : ℝ) / 12⌉₊ ≤ K := by
  exact thm5_1_mixture_proof hK R hR w hw0 hw1 r o I hoI hpos hzero

/-- **Theorem 5(2).** `inf_J D_KL(μ ‖ p_J) = D_KL(μ ‖ p_{J*})`, and this bounds the binary KL
divergence of every event, in particular every open wedge `P_{j;ik}`. -/
theorem thm5_2_kl {X : Type*} [MeasurableSpace X] {m : ℕ} (μ₀ : Measure X)
    [IsProbabilityMeasure μ₀] (C : X → Fin m → ℝ) (hC : Measurable C)
    (hC01 : ∀ x a, C x a ∈ Icc (0 : ℝ) 1) (P Jstar : Fin m → ℝ)
    (hJ : meanVec (pairFamily μ₀ C Jstar) C = P) (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : μ ≪ μ₀) (hμP : meanVec μ C = P) (hKL : klDiv μ μ₀ ≠ ⊤) :
    ⨅ J : Fin m → ℝ, klDiv μ (pairFamily μ₀ C J) = klDiv μ (pairFamily μ₀ C Jstar) ∧
      ∀ W : Set X, MeasurableSet W →
        binKL (μ.real W) ((pairFamily μ₀ C Jstar).real W) ≤
          (klDiv μ (pairFamily μ₀ C Jstar)).toReal := by
  exact pair_event_bound hC hC01 hKL (hμP.trans hJ.symm)

/-- **Theorem 5(3a).** Weakening or removing attractive springs (`ΔK ⪯ 0`, preserving
`ker K' = span 𝟏` and `K'|_{𝟏^⊥} ≻ 0`) gives `σ'²_uv ≥ σ²_uv`, hence `P'_uv ≤ P_uv` at fixed
cutoff, for the isotropic Gaussian polymers with `Σ = K⁺`, `Σ' = K'⁺` on `𝟏^⊥` (the
pair-variance consequence of Löwner's inverse order, proved directly), taken in the
centered gauge `Σ 𝟏 = Σ' 𝟏 = 0` (no common translation mode). -/
theorem thm5_3a_loewner {N d : ℕ} (hd : 1 ≤ d) (K K' S S' : Matrix (Fin N) (Fin N) ℝ)
    (hK : K.PosSemidef) (hKker : ∀ v, K.mulVec v = 0 ↔ ∃ c : ℝ, v = fun _ => c)
    {M : ℕ} (κ : Fin M → ℝ) (hκ : ∀ t, 0 ≤ κ t) (ends : Fin M → Fin N × Fin N)
    (hK' : K' = K - ∑ t, κ t • Matrix.vecMulVec
        (Pi.single (ends t).1 1 - Pi.single (ends t).2 1)
        (Pi.single (ends t).1 1 - Pi.single (ends t).2 1))
    (hK'ker : ∀ v, K'.mulVec v = 0 ↔ ∃ c : ℝ, v = fun _ => c)
    (hK'pos : ∀ v : Fin N → ℝ, ∑ i, v i = 0 → v ≠ 0 → 0 < v ⬝ᵥ K'.mulVec v)
    (hS : S.IsSymm ∧ S.mulVec (fun _ => 1) = 0 ∧ K * S = centering N)
    (hS' : S'.IsSymm ∧ S'.mulVec (fun _ => 1) = 0 ∧ K' * S' = centering N) :
    (∀ u v, pairVar S u v ≤ pairVar S' u v) ∧
      ∀ R : ℝ, 0 < R → ∀ μ μ' : Measure (Config N d), IsIsoGaussian μ S →
        IsIsoGaussian μ' S' → ∀ u v, pairProb μ' u v R ≤ pairProb μ u v R := by
  exact thm5_3a_loewner_proof hd K K' S S' hK hKker κ hκ ends hK' hK'ker hK'pos hS hS'

/-- **Theorem 5(3b).** The first-order contact response of an equilibrium Boltzmann polymer
is `δP = Cov_{p_J}(C) δJ`; varying only couplings in `𝒮_a` confines it to
`Cov_{p_J}(C) 𝒮_a`. -/
theorem thm5_3b_response {X : Type*} [MeasurableSpace X] {m : ℕ} (μ₀ : Measure X)
    [IsProbabilityMeasure μ₀] (C : X → Fin m → ℝ) (hC : Measurable C)
    (hC01 : ∀ x a, C x a ∈ Icc (0 : ℝ) 1) {N : ℕ} (edge : Fin m → Fin N × Fin N) (a : Fin N)
    (J : Fin m → ℝ) :
    HasFDerivAt (fun J' => meanVec (pairFamily μ₀ C J') C)
        (LinearMap.toContinuousLinearMap (covMat (pairFamily μ₀ C J) C).mulVecLin) J ∧
      ∀ δ ∈ anchorCouplings edge a,
        (fderiv ℝ (fun J' => meanVec (pairFamily μ₀ C J') C) J) δ ∈
          (anchorCouplings edge a).map (covMat (pairFamily μ₀ C J) C).mulVecLin := by
  exact ⟨mean_response hC hC01 μ₀ J, fun δ hδ => anchor_response hC hC01 μ₀ edge a J δ hδ⟩

/-- **Theorem 5(3b), dimension.** For distinct unordered pairs of distinct loci,
`dim 𝒮_a ≤ N - 1`. -/
theorem thm5_3b_dim {N m : ℕ} (edge : Fin m → Fin N × Fin N)
    (hinj : Function.Injective fun e => Sym2.mk (edge e).1 (edge e).2) (hloop : ∀ e, (edge e).1 ≠ (edge e).2)
    (a : Fin N) :
    Module.finrank ℝ (anchorCouplings edge a) ≤ N - 1 := by
  exact anchor_dimension edge hinj hloop a

/-! ## Theorem 6 (inference and minimax complexity) -/

/-- **Theorem 6(1).** `𝒬_{j;ik} ≥ 1 ⟺ OR(C_ij, C_jk) ≥ 1` for the `2 × 2` table of the two
contact indicators (cells `p_11, p_10, p_01, p_00`, off-diagonal cells positive). -/
theorem thm6_1_coop_iff_oddsRatio (p11 p10 p01 p00 : ℝ) (h11 : 0 ≤ p11) (h10 : 0 < p10)
    (h01 : 0 < p01) (h00 : 0 ≤ p00) (hsum : p11 + p10 + p01 + p00 = 1) :
    1 ≤ p11 / ((p11 + p10) * (p11 + p01)) ↔ 1 ≤ p11 * p00 / (p10 * p01) := by
  exact thm6_1_coop_iff_oddsRatio_proof p11 p10 p01 p00 h11 h10 h01 h00 hsum

/-- **Theorem 6(1), cross-product form.** For every `2 × 2` table with positive marginals,
`𝒬_{j;ik} ≥ 1 ⟺ p_10 p_01 ≤ p_11 p_00` (zero off-diagonal cells allowed). -/
theorem thm6_1_coop_iff_crossProduct (p11 p10 p01 p00 : ℝ) (h11 : 0 ≤ p11) (h10 : 0 ≤ p10)
    (h01 : 0 ≤ p01) (h00 : 0 ≤ p00) (hsum : p11 + p10 + p01 + p00 = 1)
    (hm1 : 0 < p11 + p10) (hm2 : 0 < p11 + p01) :
    1 ≤ p11 / ((p11 + p10) * (p11 + p01)) ↔ p10 * p01 ≤ p11 * p00 := by
  exact thm6_1_coop_iff_crossProduct_proof p11 p10 p01 p00 h11 h10 h01 h00 hsum hm1 hm2

/-- **Theorem 6(2), the reweighted alternative.** For `p ∈ (0, 1/4]` and `Δ ∈ (0, 1/2]`
the four stratum weights are positive and sum to one, keep both marginals equal to `p`,
give cooperativity `1 - Δ`, and have `χ²`-divergence `Δ² p² / (1 - p)²` from the null
strata `p², p(1-p), p(1-p), (1-p)²`. -/
theorem thm6_2_weights (p Δ : ℝ) (hp : 0 < p) (hp4 : p ≤ 1 / 4) (hΔ : 0 < Δ)
    (hΔ2 : Δ ≤ 1 / 2) :
    0 < (1 - Δ) * p ^ 2 ∧ 0 < p - (1 - Δ) * p ^ 2 ∧ 0 < 1 - 2 * p + (1 - Δ) * p ^ 2 ∧
      (1 - Δ) * p ^ 2 + 2 * (p - (1 - Δ) * p ^ 2) + (1 - 2 * p + (1 - Δ) * p ^ 2) = 1 ∧
      (1 - Δ) * p ^ 2 + (p - (1 - Δ) * p ^ 2) = p ∧
      (1 - Δ) * p ^ 2 / (p * p) = 1 - Δ ∧
      ((1 - Δ) * p ^ 2 - p ^ 2) ^ 2 / p ^ 2 +
          2 * ((p - (1 - Δ) * p ^ 2 - p * (1 - p)) ^ 2 / (p * (1 - p))) +
          ((1 - 2 * p + (1 - Δ) * p ^ 2) - (1 - p) ^ 2) ^ 2 / (1 - p) ^ 2 =
        Δ ^ 2 * p ^ 2 / (1 - p) ^ 2 := by
  exact thm6_2_weights_proof p Δ hp hp4 hΔ hΔ2

/-- **Theorem 6(2), single-triplet threshold.** If `M χ² < log(5/4)` then
`(1 + χ²)^M - 1 < 1/4` and `½ √((1 + χ²)^M - 1) < 1/4`. -/
theorem thm6_2_single_threshold (x : ℝ) (hx : 0 ≤ x) (M : ℕ) (hM : M * x < Real.log (5 / 4)) :
    (1 + x) ^ M - 1 < 1 / 4 ∧ (1 / 2) * Real.sqrt ((1 + x) ^ M - 1) < 1 / 4 := by
  exact thm6_2_single_threshold_proof x hx M hM

/-- **Theorem 6(2), scan threshold.** If `M χ² < log(1 + K/4)` then
`(1/K) [(1 + χ²)^M - 1] ≤ (1/K) [exp(M χ²) - 1] < 1/4`. -/
theorem thm6_2_scan_threshold (x : ℝ) (hx : 0 ≤ x) (M K : ℕ) (hK : 2 ≤ K)
    (hM : M * x < Real.log (1 + K / 4)) :
    (1 / (K : ℝ)) * ((1 + x) ^ M - 1) ≤ (1 / (K : ℝ)) * (Real.exp (M * x) - 1) ∧
      (1 / (K : ℝ)) * (Real.exp (M * x) - 1) < 1 / 4 := by
  exact thm6_2_scan_threshold_proof x hx M K hK hM

/-- **Theorem 6(2), logarithm comparison.** `log(1 + K/4) ≥ ½ log K` for every integer
`K ≥ 2`, with equality at `K = 4`. -/
theorem thm6_2_log (K : ℕ) (hK : 2 ≤ K) :
    (1 / 2) * Real.log K ≤ Real.log (1 + K / 4) ∧
      ((1 / 2) * Real.log (4 : ℝ) = Real.log (1 + (4 : ℝ) / 4)) := by
  exact thm6_2_log_proof K hK

/-! ## Discussion -/

/-- **Discussion, joint-detection example.** Two independent fair contacts at a hinge; the hinge
is detected with probability `0.1` when the contacts agree and `0.9` when they disagree. The
detection rate given either contact stays `1/2`, but the complete-case cooperativity is `1/5`
(the true one is `1`). Cells are indexed by the two contact indicators. -/
theorem discussion_selection_example :
    let w : Bool → Bool → ℝ := fun c₁ c₂ => (1 / 4) * (if c₁ = c₂ then 1 / 10 else 9 / 10)
    (∑ c₁, ∑ c₂, w c₁ c₂ = 1 / 2) ∧
      (∀ c₁, (∑ c₂, w c₁ c₂) / (1 / 2) = 1 / 2) ∧ (∀ c₂, (∑ c₁, w c₁ c₂) / (1 / 2) = 1 / 2) ∧
      (w true true / (∑ c₁, ∑ c₂, w c₁ c₂)) /
          (((∑ c₂, w true c₂) / (∑ c₁, ∑ c₂, w c₁ c₂)) *
            ((∑ c₁, w c₁ true) / (∑ c₁, ∑ c₂, w c₁ c₂))) = 1 / 5 ∧
      ((1 / 4 : ℝ) / ((1 / 2) * (1 / 2)) = 1) := by
  exact discussion_selection_example_proof

end ChromatinGCI
