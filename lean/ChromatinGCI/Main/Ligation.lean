-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Proofs.StickyEnd
import Mathlib.Tactic

/-! # Theorem 4(2): sticky-end competition, also averaged over conformations -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction

noncomputable section
namespace ChromatinGCI

private theorem ligation_pair_subset_iff {N : ℕ} (i k : Fin N)
    (t : Finset (Fin N)) :
    {i, k} ⊆ t ↔ i ∈ t ∧ k ∈ t := by
  classical
  constructor
  · intro h
    exact ⟨h (by simp), h (by simp)⟩
  · rintro ⟨hi, hk⟩ x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption

public theorem ligProb_proof {N : ℕ} (Nb : Finset (Fin N)) (dEnd : ℕ) (i k : Fin N) (hi : i ∈ Nb)
    (hk : k ∈ Nb) (hik : i ≠ k) (hd1 : 1 ≤ dEnd) (hdD : dEnd < Nb.card) :
    ligProb dEnd Nb {i, k} = dEnd * (dEnd - 1) / (Nb.card * (Nb.card - 1)) ∧
      ligProb dEnd Nb {i} = dEnd / Nb.card ∧
      ligProb dEnd Nb {i, k} = (1 - 1 / (dEnd : ℝ)) / (1 - 1 / (Nb.card : ℝ)) *
        ligProb dEnd Nb {i} * ligProb dEnd Nb {k} ∧
      ligProb dEnd Nb {i, k} < ligProb dEnd Nb {i} * ligProb dEnd Nb {k} := by
  classical
  have hd : dEnd ≤ Nb.card := Nat.le_of_lt hdD
  refine ⟨?_, ?_, ?_⟩
  · simpa [ligProb, min_eq_left hd, ligation_pair_subset_iff] using
      (sticky_joint Nb dEnd i k hi hk hik hd)
  · simpa [ligProb, min_eq_left hd] using
      (sticky_single Nb dEnd i hi hd)
  · simpa [ligProb, min_eq_left hd, ligation_pair_subset_iff] using
      (sticky_suppression Nb dEnd i k hi hk hik hd1 hdD)

private theorem ligation_zero_of_not_subset {N : ℕ} (dEnd : ℕ)
    (Nb s : Finset (Fin N)) (hs : ¬ s ⊆ Nb) :
    ligProb dEnd Nb s = 0 := by
  classical
  have hempty :
      ((Nb.powersetCard (min dEnd Nb.card)).filter (fun t => s ⊆ t)) = ∅ := by
    ext t
    constructor
    · intro ht
      obtain ⟨ht, hst⟩ := Finset.mem_filter.mp ht
      exact (hs (hst.trans (Finset.mem_powersetCard.mp ht).1)).elim
    · intro ht
      simp at ht
  unfold ligProb
  rw [hempty]
  simp

private theorem ligation_singleton_formula {N : ℕ} (Nb : Finset (Fin N))
    (dEnd : ℕ) (i : Fin N) (hd : dEnd ≤ Nb.card) :
    ligProb dEnd Nb {i} =
      if i ∈ Nb then (dEnd : ℝ) / (Nb.card : ℝ) else 0 := by
  classical
  by_cases hi : i ∈ Nb
  · rw [if_pos hi]
    simpa [ligProb, min_eq_left hd] using
      (sticky_single Nb dEnd i hi hd)
  · rw [if_neg hi]
    apply ligation_zero_of_not_subset
    simpa using hi

private theorem ligation_pair_formula {N : ℕ} (Nb : Finset (Fin N))
    (dEnd : ℕ) (i k : Fin N) (hik : i ≠ k) (hd : dEnd ≤ Nb.card) :
    ligProb dEnd Nb {i, k} =
      if i ∈ Nb ∧ k ∈ Nb then
        (dEnd : ℝ) * ((dEnd : ℝ) - 1) /
          ((Nb.card : ℝ) * ((Nb.card : ℝ) - 1))
      else 0 := by
  classical
  by_cases h : i ∈ Nb ∧ k ∈ Nb
  · rw [if_pos h]
    simpa [ligProb, min_eq_left hd, ligation_pair_subset_iff] using
      (sticky_joint Nb dEnd i k h.1 h.2 hik hd)
  · rw [if_neg h]
    apply ligation_zero_of_not_subset
    intro hs
    exact h ⟨hs (by simp), hs (by simp)⟩

private theorem ligation_ballEvent_swap {N d : ℕ} (i j : Fin N) (R : ℝ) :
    ballEvent (d := d) i j R = ballEvent j i R := by
  ext r
  change (‖r i - r j‖ ≤ R ↔ ‖r j - r i‖ ≤ R)
  rw [norm_sub_rev (r i) (r j)]

private theorem ligation_measurableSet_ballEvent {N d : ℕ} (i j : Fin N) (R : ℝ) :
    MeasurableSet (ballEvent (d := d) i j R) := by
  have hc : Continuous (fun r : Config N d => ‖r i - r j‖) := by
    fun_prop
  exact (isClosed_le hc continuous_const).measurableSet

private theorem ligation_integral_indicator_const {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (A : Set X) (hA : MeasurableSet A) (c : ℝ) :
    (∫ x, A.indicator (fun _ : X => c) x ∂μ) = c * μ.real A := by
  rw [integral_indicator hA, integral_const]
  simp [Measure.real, smul_eq_mul, mul_comm]

private theorem ligation_integral_singleton_regular {N d : ℕ}
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (R : ℝ) (i j : Fin N) (hij : i ≠ j) (D : ℕ) (hD : 2 ≤ D)
    (hreg : ∀ᵐ r ∂μ, (neighbours R r j).card = D) :
    (∫ r, ligProb 2 (neighbours R r j) {i} ∂μ) =
      (2 : ℝ) / (D : ℝ) * pairProb μ i j R := by
  classical
  have heq :
      ∀ᵐ r ∂μ, ligProb 2 (neighbours R r j) {i} =
        (ballEvent i j R).indicator
          (fun _ : Config N d => (2 : ℝ) / (D : ℝ)) r := by
    filter_upwards [hreg] with r hr
    have hd : 2 ≤ (neighbours R r j).card := by omega
    rw [ligation_singleton_formula (neighbours R r j) 2 i hd, hr]
    by_cases hm : r ∈ ballEvent i j R <;>
      simp [neighbours, hij, hm]
  calc
    (∫ r, ligProb 2 (neighbours R r j) {i} ∂μ) =
        ∫ r, (ballEvent i j R).indicator
          (fun _ : Config N d => (2 : ℝ) / (D : ℝ)) r ∂μ :=
      integral_congr_ae heq
    _ = (2 : ℝ) / (D : ℝ) * pairProb μ i j R := by
      simpa only [pairProb] using
        (ligation_integral_indicator_const μ (ballEvent i j R)
          (ligation_measurableSet_ballEvent i j R) ((2 : ℝ) / (D : ℝ)))

private theorem ligation_integral_pair_regular {N d : ℕ}
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (R : ℝ) (i j k : Fin N) (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k)
    (D : ℕ) (hD : 2 ≤ D)
    (hreg : ∀ᵐ r ∂μ, (neighbours R r j).card = D) :
    (∫ r, ligProb 2 (neighbours R r j) {i, k} ∂μ) =
      (2 : ℝ) / ((D : ℝ) * ((D : ℝ) - 1)) * wedgeProb μ i j k R R := by
  classical
  have hcomm : ballEvent (d := d) k j R = ballEvent j k R :=
    ligation_ballEvent_swap k j R
  have heq :
      ∀ᵐ r ∂μ, ligProb 2 (neighbours R r j) {i, k} =
        (ballEvent i j R ∩ ballEvent j k R).indicator
          (fun _ : Config N d =>
            (2 : ℝ) / ((D : ℝ) * ((D : ℝ) - 1))) r := by
    filter_upwards [hreg] with r hr
    have hd : 2 ≤ (neighbours R r j).card := by omega
    rw [ligation_pair_formula (neighbours R r j) 2 i k hik hd, hr]
    by_cases hi : r ∈ ballEvent i j R <;>
      by_cases hk : r ∈ ballEvent j k R <;>
        norm_num [neighbours, hij, hkj, hcomm, hi, hk]
  calc
    (∫ r, ligProb 2 (neighbours R r j) {i, k} ∂μ) =
        ∫ r, (ballEvent i j R ∩ ballEvent j k R).indicator
          (fun _ : Config N d =>
            (2 : ℝ) / ((D : ℝ) * ((D : ℝ) - 1))) r ∂μ :=
      integral_congr_ae heq
    _ = (2 : ℝ) / ((D : ℝ) * ((D : ℝ) - 1)) *
        wedgeProb μ i j k R R := by
      simpa only [wedgeProb] using
        (ligation_integral_indicator_const μ (ballEvent i j R ∩ ballEvent j k R)
          ((ligation_measurableSet_ballEvent i j R).inter
            (ligation_measurableSet_ballEvent j k R))
          ((2 : ℝ) / ((D : ℝ) * ((D : ℝ) - 1))))

/-- On an ensemble in which locus `j` always has `D ≥ 3` neighbours, two sticky ends multiply the
cooperativity by `D / (2 (D - 1)) ∈ (1/2, 3/4]`. -/
public theorem ligation_regular_proof {N d : ℕ} (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (R : ℝ) (i j k : Fin N) (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k) (D : ℕ) (hD : 3 ≤ D)
    (hreg : ∀ᵐ r ∂μ, (neighbours R r j).card = D)
    (hPij : 0 < pairProb μ i j R) (hPjk : 0 < pairProb μ j k R) :
    (∫ r, ligProb 2 (neighbours R r j) {i} ∂μ) = 2 / D * pairProb μ i j R ∧
      (∫ r, ligProb 2 (neighbours R r j) {k} ∂μ) = 2 / D * pairProb μ j k R ∧
      (∫ r, ligProb 2 (neighbours R r j) {i, k} ∂μ) /
          ((∫ r, ligProb 2 (neighbours R r j) {i} ∂μ) * ∫ r, ligProb 2 (neighbours R r j) {k} ∂μ) =
        D / (2 * (D - 1)) * coop μ i j k R R ∧
      (1 / 2 : ℝ) < D / (2 * (D - 1)) ∧ (D : ℝ) / (2 * (D - 1)) ≤ 3 / 4 := by
  have hD2 : 2 ≤ D := by omega
  have hsingle_i :
      (∫ r, ligProb 2 (neighbours R r j) {i} ∂μ) =
        (2 : ℝ) / (D : ℝ) * pairProb μ i j R :=
    ligation_integral_singleton_regular μ R i j hij D hD2 hreg
  have hsingle_k :
      (∫ r, ligProb 2 (neighbours R r j) {k} ∂μ) =
        (2 : ℝ) / (D : ℝ) * pairProb μ j k R := by
    simpa only [pairProb, ligation_ballEvent_swap k j R] using
      (ligation_integral_singleton_regular μ R k j hkj D hD2 hreg)
  have hjoint :
      (∫ r, ligProb 2 (neighbours R r j) {i, k} ∂μ) =
        (2 : ℝ) / ((D : ℝ) * ((D : ℝ) - 1)) * wedgeProb μ i j k R R :=
    ligation_integral_pair_regular μ R i j k hij hkj hik D hD2 hreg
  refine ⟨hsingle_i, hsingle_k, ?_, (sticky_two D hD).2⟩
  rw [hjoint, hsingle_i, hsingle_k]
  unfold coop
  have hDr : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD0 : (D : ℝ) ≠ 0 := by linarith
  have hDm : (D : ℝ) - 1 ≠ 0 := by linarith
  have hPi0 : pairProb μ i j R ≠ 0 := ne_of_gt hPij
  have hPk0 : pairProb μ j k R ≠ 0 := ne_of_gt hPjk
  field_simp [hD0, hDm, hPi0, hPk0] <;> ring

end ChromatinGCI
