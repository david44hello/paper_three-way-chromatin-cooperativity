-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Main.ClipEntry
public import ChromatinGCI.Proofs.Spectral

/-! # Theorem 3(3): bias and noise of the clipped plug-in matrix -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction

noncomputable section
namespace ChromatinGCI

theorem ballEvent_measurable {N d : ℕ} (i j : Fin N) (R : ℝ) :
    MeasurableSet (ballEvent (d := d) i j R) := by
  have hc : Continuous fun r : Config N d => ‖r i - r j‖ := by fun_prop
  exact (isClosed_le hc continuous_const).measurableSet

theorem count_le {X : Type*} {M : ℕ} (x : Fin M → X) (A : Set X) : count x A ≤ M := by
  classical
  unfold count
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Every function of a count is bounded and measurable, hence integrable. -/
theorem integrable_count_comp {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {A : Set X} (hA : MeasurableSet A) (M : ℕ) (h : ℕ → ℝ) :
    Integrable (fun x : Fin M → X => h (count x A)) (Measure.pi fun _ => μ) := by
  have hm : Measurable fun x : Fin M → X => h (count x A) :=
    (measurable_from_top (f := h)).comp (count_measurable hA M)
  refine Integrable.of_bound hm.aestronglyMeasurable (∑ n ∈ Finset.range (M + 1), |h n|)
    (.of_forall fun x => ?_)
  have hc : count x A ∈ Finset.range (M + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (count_le x A))
  exact Finset.single_le_sum (f := fun n => |h n|) (fun n _ => abs_nonneg _) hc

/-- The weight of the entry `D_kl` in the entry `G_ij` of `G = -½ H D H`. -/
def gramWeight {N : ℕ} (i j k l : Fin N) : ℝ := -(1 / 2) * (centering N i k * centering N l j)

theorem edmGram_apply {N : ℕ} (d : ℕ) (P : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    edmGram d P i j = ∑ k, ∑ l, gramWeight i j k l *
      if k = l then 0 else (chiSqInv d (P k l))⁻¹ := by
  simp only [edmGram, doubleCenter, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, quantileDist,
    Matrix.of_apply, gramWeight, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- One off-diagonal entry of the plug-in distance matrix. -/
theorem integrable_entry {N d : ℕ} (R δ : ℝ) (M : ℕ) (μ : Measure (Config N d))
    [IsProbabilityMeasure μ] (k l : Fin N) :
    Integrable (fun x : Fin M → Config N d => (chiSqInv d (clippedFreq R δ x k l))⁻¹)
      (Measure.pi fun _ => μ) :=
  integrable_count_comp μ (ballEvent_measurable k l R) M
    fun n => (chiSqInv d (max δ (min (n / M) (1 - δ))))⁻¹

theorem integrable_term {N d : ℕ} (R δ : ℝ) (M : ℕ) (μ : Measure (Config N d))
    [IsProbabilityMeasure μ] (i j k l : Fin N) :
    Integrable (fun x : Fin M → Config N d => gramWeight i j k l *
      if k = l then 0 else (chiSqInv d (clippedFreq R δ x k l))⁻¹) (Measure.pi fun _ => μ) := by
  refine Integrable.const_mul ?_ _
  split_ifs
  · exact integrable_zero _ _ _
  · exact integrable_entry R δ M μ k l

theorem integrable_edmGram {N d : ℕ} (R δ : ℝ) (M : ℕ) (μ : Measure (Config N d))
    [IsProbabilityMeasure μ] (i j : Fin N) :
    Integrable (fun x : Fin M → Config N d => edmGram d (clippedFreq R δ x) i j)
      (Measure.pi fun _ => μ) := by
  simp only [edmGram_apply]
  exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    integrable_term R δ M μ i j k l

/-- **Theorem 3(3).** For cells drawn independently from a law `μ` with all pair probabilities in
`(ε₀, 1 - ε₀)`, `0 < ε₀ < 1/2`, let `Ĝ = G(P̂)` with frequencies clipped to `[δ_M, 1 - δ_M]`, where
`M^{-k} ≤ δ_M ≤ ε₀` for large `M`. Every entry of `Ĝ` has bias `O(M⁻¹)` and noise `O_p(M^{-1/2})`. -/
public theorem clip_rates_proof {N d : ℕ} (hd : 1 ≤ d) {ε₀ : ℝ} (hε : ε₀ ∈ Ioo (0 : ℝ) (1 / 2))
    (k' : ℕ) (δ : ℕ → ℝ) (hδ : ∀ᶠ M : ℕ in atTop, ((M : ℝ) ^ k')⁻¹ ≤ δ M ∧ δ M ≤ ε₀) (R : ℝ)
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (hP : ∀ i j, i ≠ j → pairProb μ i j R ∈ Ioo ε₀ (1 - ε₀)) :
    (∃ C : ℝ, ∀ᶠ M : ℕ in atTop, ∀ i j, Integrable (fun x : Fin M → Config N d =>
        edmGram d (clippedFreq R (δ M) x) i j) (Measure.pi fun _ => μ) ∧
      |(∫ x : Fin M → Config N d, edmGram d (clippedFreq R (δ M) x) i j ∂Measure.pi fun _ => μ) -
        edmGram d (Matrix.of fun i' j' => pairProb μ i' j' R) i j| ≤ C / M) ∧
    (∀ η : ℝ, 0 < η → ∃ K : ℝ, ∀ᶠ M : ℕ in atTop, ∀ i j, (Measure.pi fun _ : Fin M => μ).real
      {x | K / √M < |edmGram d (clippedFreq R (δ M) x) i j -
        edmGram d (Matrix.of fun i' j' => pairProb μ i' j' R) i j|} ≤ η) := by
  have hent : ∀ k l : Fin N, k ≠ l → _ := fun k l hkl =>
    clipped_entry_rates hd hε k' δ hδ μ (ballEvent_measurable k l R) (hP k l hkl)
  have hdiff : ∀ (M : ℕ) (x : Fin M → Config N d) (i j : Fin N),
      edmGram d (clippedFreq R (δ M) x) i j -
        edmGram d (Matrix.of fun i' j' => pairProb μ i' j' R) i j =
      ∑ k, ∑ l, gramWeight i j k l * if k = l then 0 else
        ((chiSqInv d (clippedFreq R (δ M) x k l))⁻¹ - (chiSqInv d (pairProb μ k l R))⁻¹) := by
    intro M x i j
    rw [edmGram_apply, edmGram_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · simp
    · rw [mul_sub, Matrix.of_apply]
  constructor
  · have hC : ∀ k l : Fin N, ∃ C : ℝ, 0 ≤ C ∧ (k ≠ l → ∀ᶠ M : ℕ in atTop,
        |(∫ x : Fin M → Config N d, (chiSqInv d (clippedFreq R (δ M) x k l))⁻¹
          ∂Measure.pi fun _ => μ) - (chiSqInv d (pairProb μ k l R))⁻¹| ≤ C / M) := by
      intro k l
      by_cases hkl : k = l
      · exact ⟨0, le_rfl, fun h => absurd hkl h⟩
      · obtain ⟨C, hC⟩ := (hent k l hkl).1
        refine ⟨|C|, abs_nonneg _, fun _ => hC.mono fun M h => h.trans ?_⟩
        gcongr
        exact le_abs_self C
    choose C hC0 hC using hC
    have hall : ∀ᶠ M : ℕ in atTop, ∀ k l : Fin N, k ≠ l →
        |(∫ x : Fin M → Config N d, (chiSqInv d (clippedFreq R (δ M) x k l))⁻¹
          ∂Measure.pi fun _ => μ) - (chiSqInv d (pairProb μ k l R))⁻¹| ≤ C k l / M := by
      rw [eventually_all]
      intro k
      rw [eventually_all]
      intro l
      by_cases hkl : k = l
      · exact .of_forall fun M h => absurd hkl h
      · exact (hC k l hkl).mono fun M h _ => h
    refine ⟨∑ i, ∑ j, ∑ k, ∑ l, |gramWeight i j k l| * C k l, hall.mono fun M hM i j =>
      ⟨integrable_edmGram R (δ M) M μ i j, ?_⟩⟩
    have h1 : (∫ x : Fin M → Config N d, edmGram d (clippedFreq R (δ M) x) i j
        ∂Measure.pi fun _ => μ) - edmGram d (Matrix.of fun i' j' => pairProb μ i' j' R) i j =
        ∑ k, ∑ l, gramWeight i j k l * if k = l then 0 else
          ((∫ x : Fin M → Config N d, (chiSqInv d (clippedFreq R (δ M) x k l))⁻¹
            ∂Measure.pi fun _ => μ) - (chiSqInv d (pairProb μ k l R))⁻¹) := by
      simp only [edmGram_apply]
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
        integrable_term R (δ M) M μ i j k l, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ => integrable_term R (δ M) M μ i j k l,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_const_mul]
      split_ifs
      · simp
      · rw [mul_sub, Matrix.of_apply]
    have h2 : |∑ k, ∑ l, gramWeight i j k l * if k = l then 0 else
          ((∫ x : Fin M → Config N d, (chiSqInv d (clippedFreq R (δ M) x k l))⁻¹
            ∂Measure.pi fun _ => μ) - (chiSqInv d (pairProb μ k l R))⁻¹)| ≤
        ∑ k, ∑ l, |gramWeight i j k l| * C k l / M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [abs_mul, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      split_ifs with hkl
      · rw [abs_zero]
        exact div_nonneg (hC0 k l) (Nat.cast_nonneg M)
      · exact hM k l hkl
    rw [h1]
    refine h2.trans ?_
    simp only [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
    have hn : ∀ i j : Fin N, 0 ≤ ∑ k, ∑ l, |gramWeight i j k l| * C k l := fun i j =>
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => mul_nonneg (abs_nonneg _) (hC0 k l)
    refine (Finset.single_le_sum (f := fun j => ∑ k, ∑ l, |gramWeight i j k l| * C k l)
      (fun j _ => hn i j) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ j, ∑ k, ∑ l, |gramWeight i j k l| * C k l)
      (fun i _ => Finset.sum_nonneg fun j _ => hn i j) (Finset.mem_univ i)
  · intro η hη
    have hη' : 0 < η / ((N : ℝ) * N + 1) := by positivity
    have hK : ∀ k l : Fin N, ∃ K : ℝ, 0 ≤ K ∧ (k ≠ l → ∀ᶠ M : ℕ in atTop,
        (Measure.pi fun _ : Fin M => μ).real {x | K / √M <
          |(chiSqInv d (clippedFreq R (δ M) x k l))⁻¹ - (chiSqInv d (pairProb μ k l R))⁻¹|} ≤
            η / ((N : ℝ) * N + 1)) := by
      intro k l
      by_cases hkl : k = l
      · exact ⟨0, le_rfl, fun h => absurd hkl h⟩
      · obtain ⟨K, hK⟩ := (hent k l hkl).2 _ hη'
        refine ⟨|K|, abs_nonneg _, fun _ => hK.mono fun M h => (measureReal_mono ?_).trans h⟩
        intro x hx
        have hx' : |K| / √M < |(chiSqInv d (clippedFreq R (δ M) x k l))⁻¹ -
          (chiSqInv d (pairProb μ k l R))⁻¹| := hx
        refine lt_of_le_of_lt ?_ hx'
        gcongr
        exact le_abs_self K
    choose K hK0 hK using hK
    have hall : ∀ᶠ M : ℕ in atTop, ∀ k l : Fin N, k ≠ l →
        (Measure.pi fun _ : Fin M => μ).real {x | K k l / √M <
          |(chiSqInv d (clippedFreq R (δ M) x k l))⁻¹ - (chiSqInv d (pairProb μ k l R))⁻¹|} ≤
            η / ((N : ℝ) * N + 1) := by
      rw [eventually_all]
      intro k
      rw [eventually_all]
      intro l
      by_cases hkl : k = l
      · exact .of_forall fun M h => absurd hkl h
      · exact (hK k l hkl).mono fun M h _ => h
    refine ⟨∑ i, ∑ j, ∑ k, ∑ l, |gramWeight i j k l| * K k l, hall.mono fun M hM i j => ?_⟩
    have hn : ∀ i j : Fin N, 0 ≤ ∑ k, ∑ l, |gramWeight i j k l| * K k l := fun i j =>
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => mul_nonneg (abs_nonneg _) (hK0 k l)
    have hle : ∑ k, ∑ l, |gramWeight i j k l| * K k l ≤
        ∑ i, ∑ j, ∑ k, ∑ l, |gramWeight i j k l| * K k l :=
      (Finset.single_le_sum (f := fun j => ∑ k, ∑ l, |gramWeight i j k l| * K k l)
        (fun j _ => hn i j) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, ∑ k, ∑ l, |gramWeight i j k l| * K k l)
          (fun i _ => Finset.sum_nonneg fun j _ => hn i j) (Finset.mem_univ i))
    set bad : Fin N × Fin N → Set (Fin M → Config N d) := fun p =>
      if p.1 = p.2 then ∅ else {x | K p.1 p.2 / √M <
        |(chiSqInv d (clippedFreq R (δ M) x p.1 p.2))⁻¹ - (chiSqInv d (pairProb μ p.1 p.2 R))⁻¹|}
      with hbad
    have hsub : {x : Fin M → Config N d | (∑ i, ∑ j, ∑ k, ∑ l, |gramWeight i j k l| * K k l) / √M <
        |edmGram d (clippedFreq R (δ M) x) i j -
          edmGram d (Matrix.of fun i' j' => pairProb μ i' j' R) i j|} ⊆ ⋃ p, bad p := by
      intro x hx
      by_contra hnot
      rw [mem_iUnion, not_exists] at hnot
      rw [mem_ofPred_eq] at hx
      refine absurd hx (not_lt.2 ?_)
      rw [hdiff]
      have h2 : |∑ k, ∑ l, gramWeight i j k l * if k = l then 0 else
          ((chiSqInv d (clippedFreq R (δ M) x k l))⁻¹ - (chiSqInv d (pairProb μ k l R))⁻¹)| ≤
          ∑ k, ∑ l, |gramWeight i j k l| * K k l / √M := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [abs_mul, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        split_ifs with hkl
        · rw [abs_zero]
          exact div_nonneg (hK0 k l) (Real.sqrt_nonneg _)
        · have h := hnot (k, l)
          simp only [hbad, hkl, ite_false] at h
          exact not_lt.1 h
      refine h2.trans ?_
      simp only [← Finset.sum_div]
      exact div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    have h3 : ∀ p : Fin N × Fin N, (Measure.pi fun _ : Fin M => μ).real (bad p) ≤
        η / ((N : ℝ) * N + 1) := by
      rintro ⟨k, l⟩
      by_cases hkl : k = l
      · simp only [hbad, hkl, ite_true, measureReal_empty]
        exact hη'.le
      · simp only [hbad, hkl, ite_false]
        exact hM k l hkl
    refine (Finset.sum_le_sum fun p _ => h3 p).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

/-- **Theorem 3(3).** `𝔼[λ_min^⊥(Ĝ)] ≤ λ_min^⊥(𝔼[Ĝ])` for the clipped plug-in matrix, for every
clipping level `δ ∈ (0, 1/2]` and every sample size `M ≥ 1`. -/
public theorem clip_jensen_proof {N d : ℕ} (hN : 2 ≤ N) (_hd : 1 ≤ d) (R δ : ℝ)
    (_hδ : δ ∈ Ioc (0 : ℝ) (1 / 2)) (M : ℕ) (_hM : 1 ≤ M) (μ : Measure (Config N d))
    [IsProbabilityMeasure μ] :
    Integrable (fun x : Fin M → Config N d => lamMinPerp (edmGram d (clippedFreq R δ x)))
        (Measure.pi fun _ => μ) ∧
      (∫ x : Fin M → Config N d, lamMinPerp (edmGram d (clippedFreq R δ x))
        ∂Measure.pi fun _ => μ) ≤ lamMinPerp (Matrix.of fun i j =>
          ∫ x : Fin M → Config N d, edmGram d (clippedFreq R δ x) i j ∂Measure.pi fun _ => μ) := by
  exact thm3_3_jensen_proof hN (Measure.pi fun _ : Fin M => μ)
    (fun x => edmGram d (clippedFreq R δ x)) fun i j => integrable_edmGram R δ M μ i j

end ChromatinGCI
