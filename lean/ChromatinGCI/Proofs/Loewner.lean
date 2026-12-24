-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Proofs.Bridge
public import ChromatinGCI.Proofs.LoewnerPairVar

/-! # Theorem 5(3a): from the variance comparison to the contact comparison -/

open MeasureTheory ProbabilityTheory Set

noncomputable section
namespace ChromatinGCI

public theorem thm5_3a_loewner_proof {N d : ℕ} (hd : 1 ≤ d) (K K' S S' : Matrix (Fin N) (Fin N) ℝ)
    (hK : K.PosSemidef) (hKker : ∀ v, K.mulVec v = 0 ↔ ∃ c : ℝ, v = fun _ => c)
    {M : ℕ} (κ : Fin M → ℝ) (hκ : ∀ t, 0 ≤ κ t) (ends : Fin M → Fin N × Fin N)
    (hK' : K' = K - ∑ t, κ t • Matrix.vecMulVec
        (Pi.single (ends t).1 1 - Pi.single (ends t).2 1)
        (Pi.single (ends t).1 1 - Pi.single (ends t).2 1))
    (hK'ker : ∀ v, K'.mulVec v = 0 ↔ ∃ c : ℝ, v = fun _ => c)
    (hK'pos : ∀ v : Fin N → ℝ, ∑ i, v i = 0 → v ≠ 0 → 0 < v ⬝ᵥ K'.mulVec v)
    (hS : S.IsSymm ∧ S.mulVec (fun _ => 1) = 0 ∧ K * S = centering N)
    (hS' : S'.IsSymm ∧ S'.mulVec (fun _ => 1) = 0 ∧ K' * S' = centering N) :
    (∀ x : Fin N → ℝ, ∑ i, x i = 0 → x ⬝ᵥ S.mulVec x ≤ x ⬝ᵥ S'.mulVec x) ∧
      (∀ u v, pairVar S u v ≤ pairVar S' u v) ∧
      ∀ R : ℝ, 0 < R → ∀ μ μ' : Measure (Config N d), IsIsoGaussian μ S →
        IsIsoGaussian μ' S' → ∀ u v, pairProb μ' u v R ≤ pairProb μ u v R := by
  obtain ⟨hquad, hvar⟩ := thm5_3a_pairVar_proof hd K K' S S' hK hKker κ hκ ends hK' hK'ker hK'pos hS hS'
  refine ⟨hquad, hvar, fun R hR μ μ' hμ hμ' u v => ?_⟩
  haveI : IsProbabilityMeasure μ' := @IsGaussian.toIsProbabilityMeasure _ _ _ _ _ μ' hμ'.1
  rcases (pairVar_nonneg hd hμ u v).eq_or_lt with h | h
  · rw [pairProb_eq_one_of_pairVar_eq_zero hμ hR.le h.symm]
    exact measureReal_le_one
  · rw [pairProb_eq_chiSqCDF hμ hR h, pairProb_eq_chiSqCDF hμ' hR (lt_of_lt_of_le h (hvar u v))]
    exact chiSqCDF_monotone (div_le_div_of_nonneg_left (sq_nonneg R) h (hvar u v))

end ChromatinGCI
