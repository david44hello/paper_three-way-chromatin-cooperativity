-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Models
public import ChromatinGCI.Proofs.Dropout
public import ChromatinGCI.Proofs.Tether
public import ChromatinGCI.Proofs.Entropy
import Mathlib.Tactic.Module

/-! # Glue between the paper-level statements and the general lemmas -/

open MeasureTheory ProbabilityTheory Set Filter Topology InformationTheory

noncomputable section
namespace ChromatinGCI

public theorem ballEvent_comm {N d : ℕ} (i j : Fin N) (R : ℝ) :
    (ballEvent i j R : Set (Config N d)) = ballEvent j i R := by
  ext r
  simp [ballEvent, norm_sub_rev]

public theorem thm4_1_wedge_proof {N d : ℕ} (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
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
  set A : Fin N → Set (Config N d) := fun x => if x = i then ballEvent i j Rij else ballEvent j x Rjk
    with hA
  have hAi : A i = ballEvent i j Rij := by simp [hA]
  have hAk : A k = ballEvent j k Rjk := by simp [hA, Ne.symm hik]
  have h := dropout_wedge μ ν A O hO j i k hji hjk hik
    (by rw [hAi]; exact hPij) (by rw [hAk]; exact hPjk) (hη j) (hη i) (hη k)
  simp only [hAi, hAk] at h
  simp only [coop, wedgeProb, pairProb]
  exact ⟨h.1, h.2.1⟩

/-- Theorem 1(2), the minimizer, for every matching competitor (infinite divergence included). -/
public theorem thm1_2_unique_minimizer_proof {X : Type*} [MeasurableSpace X] {m : ℕ}
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀] (C : X → Fin m → ℝ) (hC : Measurable C)
    (hC01 : ∀ x a, C x a ∈ Icc (0 : ℝ) 1) (P Jstar : Fin m → ℝ)
    (hJ : meanVec (pairFamily μ₀ C Jstar) C = P) (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : μ ≪ μ₀) (hμP : meanVec μ C = P) :
    klDiv (pairFamily μ₀ C Jstar) μ₀ ≠ ⊤ ∧ klDiv (pairFamily μ₀ C Jstar) μ₀ ≤ klDiv μ μ₀ ∧
      (klDiv μ μ₀ = klDiv (pairFamily μ₀ C Jstar) μ₀ → μ = pairFamily μ₀ C Jstar) := by
  have hfin := pair_entropy_finite hC hC01 μ₀ Jstar
  refine ⟨hfin, ?_⟩
  by_cases hKL : klDiv μ μ₀ = ⊤
  · refine ⟨by simp [hKL], fun h => absurd (by rw [← h]; exact hKL) hfin⟩
  · exact pair_minimum hC hC01 hKL (hμP.trans hJ.symm)

/-- The tethered law's contact events, read on the noise variables. -/
theorem tether_preimage_01 (L ε : ℝ) :
    (fun (z : Fin 3 → Space 3) (m : Fin 3) => landmark L m + ε • z m) ⁻¹' ballEvent 0 1 L =
      {z | ‖EuclideanSpace.single 0 L + ε • (z 1 - z 0)‖ ≤ L} := by
  ext z
  have hs : EuclideanSpace.single (0 : Fin 3) (-L) = -EuclideanSpace.single (0 : Fin 3) L :=
    PiLp.single_neg 2 (0 : Fin 3)
  have hv : (EuclideanSpace.single (0 : Fin 3) (-L) + ε • z 0) - (0 + ε • z 1) =
      -(EuclideanSpace.single (0 : Fin 3) L + ε • (z 1 - z 0)) := by
    rw [hs]
    module
  simp only [mem_preimage, ballEvent, mem_setOf_eq, landmark, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [hv, norm_neg]

theorem tether_preimage_12 (L ε : ℝ) :
    (fun (z : Fin 3 → Space 3) (m : Fin 3) => landmark L m + ε • z m) ⁻¹' ballEvent 1 2 L =
      {z | ‖EuclideanSpace.single 0 L + ε • (z 2 - z 1)‖ ≤ L} := by
  ext z
  have hv : (0 + ε • z 1) - (EuclideanSpace.single (0 : Fin 3) L + ε • z 2) =
      -(EuclideanSpace.single (0 : Fin 3) L + ε • (z 2 - z 1)) := by
    module
  simp only [mem_preimage, ballEvent, mem_setOf_eq, landmark, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [hv, norm_neg]

theorem tether_probs (L ε : ℝ) :
    pairProb (tetherLaw L ε) 0 1 L =
        (Measure.pi fun _ : Fin 3 => stdGaussian (EuclideanSpace ℝ (Fin 3))).real
          {z | ‖EuclideanSpace.single 0 L + ε • (z 1 - z 0)‖ ≤ L} ∧
      pairProb (tetherLaw L ε) 1 2 L =
        (Measure.pi fun _ : Fin 3 => stdGaussian (EuclideanSpace ℝ (Fin 3))).real
          {z | ‖EuclideanSpace.single 0 L + ε • (z 2 - z 1)‖ ≤ L} ∧
      wedgeProb (tetherLaw L ε) 0 1 2 L L =
        (Measure.pi fun _ : Fin 3 => stdGaussian (EuclideanSpace ℝ (Fin 3))).real
          ({z | ‖EuclideanSpace.single 0 L + ε • (z 1 - z 0)‖ ≤ L} ∩
            {z | ‖EuclideanSpace.single 0 L + ε • (z 2 - z 1)‖ ≤ L}) := by
  have hf : Measurable (fun (z : Fin 3 → Space 3) (m : Fin 3) => landmark L m + ε • z m) := by
    fun_prop
  have hb : ∀ (i j : Fin 3), MeasurableSet (ballEvent i j L : Set (Config 3 3)) := by
    intro i j
    exact (isClosed_le (by fun_prop) continuous_const).measurableSet
  simp only [wedgeProb, pairProb, tetherLaw]
  rw [map_measureReal_apply hf ((hb 0 1).inter (hb 1 2)), map_measureReal_apply hf (hb 0 1),
    map_measureReal_apply hf (hb 1 2), preimage_inter, tether_preimage_01, tether_preimage_12]
  exact ⟨rfl, rfl, rfl⟩

public theorem thm2_4_tether_proof (L : ℝ) (hL : 0 < L) :
    Tendsto (fun ε => pairProb (tetherLaw L ε) 0 1 L) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun ε => pairProb (tetherLaw L ε) 1 2 L) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun ε => wedgeProb (tetherLaw L ε) 0 1 2 L L) (𝓝[>] 0) (𝓝 (1 / 6)) ∧
      Tendsto (fun ε => coop (tetherLaw L ε) 0 1 2 L L) (𝓝[>] 0) (𝓝 (2 / 3)) ∧
      (2 / 3 : ℝ) < 1 ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), coop (tetherLaw L ε) 0 1 2 L L < 1 := by
  have hlim := Tether.tether_limit L hL
  have hviol := Tether.tether_violation L hL
  dsimp only at hlim hviol
  obtain ⟨h1, h2, h3, h4⟩ := hlim
  refine ⟨h1.congr fun ε => (tether_probs L ε).1.symm,
    h2.congr fun ε => (tether_probs L ε).2.1.symm,
    h3.congr fun ε => (tether_probs L ε).2.2.symm,
    h4.congr fun ε => ?_, by norm_num, hviol.mono fun ε h => ?_⟩
  · simp only [coop, (tether_probs L ε).1, (tether_probs L ε).2.1, (tether_probs L ε).2.2]
  · simpa only [coop, (tether_probs L ε).1, (tether_probs L ε).2.1, (tether_probs L ε).2.2]
      using h.2.2

end ChromatinGCI
