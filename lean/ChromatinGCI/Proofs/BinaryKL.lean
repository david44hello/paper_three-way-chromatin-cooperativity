-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Proofs.Entropy
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Binary relative entropy after observing a single event -/

open MeasureTheory InformationTheory Set Real

noncomputable section
namespace ChromatinGCI

private lemma atom_llr {P Q : Measure Bool} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hac : P ≪ Q) (b : Bool) :
    P.real {b} • llr P Q b = P.real {b} * log (P.real {b} / Q.real {b}) := by
  have h := Measure.setIntegral_toReal_rnDeriv hac {b}
  rw [integral_singleton, smul_eq_mul] at h
  by_cases hq : Q.real {b} = 0
  · rw [hq, zero_mul] at h
    rw [← h, zero_smul, zero_mul]
  · have heq : P.real {b} / Q.real {b} = (P.rnDeriv Q b).toReal := by
      rw [← h, mul_div_cancel_left₀ _ hq]
    rw [heq, smul_eq_mul, llr]

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The data-processing bound permits events of probability zero or one. -/
public theorem binary_bound (hf : klDiv μ ν ≠ ⊤) (W : Set X) (hw : MeasurableSet W) :
    binKL (μ.real W) (ν.real W) ≤ (klDiv μ ν).toReal := by
  classical
  let f := fun x => decide (x ∈ W)
  have ht : f ⁻¹' {true} = W := by ext x; simp [f]
  have hc : f ⁻¹' {false} = Wᶜ := by ext x; simp [f]
  have hm : Measurable f := measurable_to_bool (ht.symm ▸ hw)
  have h (ρ : Measure X) [IsProbabilityMeasure ρ] :
      (ρ.map f).real {true} = ρ.real W ∧ (ρ.map f).real {false} = 1 - ρ.real W := by
    rw [← probReal_univ (μ := ρ), ← measureReal_compl hw]
    simp only [measureReal_def, Measure.map_apply hm (measurableSet_singleton _), ht, hc, and_self]
  obtain ⟨ha, hi⟩ := klDiv_ne_top_iff.mp hf
  have : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map_iff hm.aemeasurable |>.mpr inferInstance
  have : IsProbabilityMeasure (ν.map f) := Measure.isProbabilityMeasure_map_iff hm.aemeasurable |>.mpr inferInstance
  refine le_trans (le_of_eq ?_) (ENNReal.toReal_mono hf (klDiv_map_le μ ν hm))
  rw [toReal_klDiv_of_measure_eq (ha.map hm) (by rw [measure_univ, measure_univ]),
    integral_fintype (integrable_llr_map ha hm hi), Fintype.sum_bool,
    atom_llr (ha.map hm), atom_llr (ha.map hm), (h μ).1, (h ν).1, (h μ).2, (h ν).2]
  rfl

/-- Theorem 5(2). In particular, take W to be any open-wedge event. -/
public theorem pair_event_bound {m : ℕ} {C : X → Fin m → ℝ}
    (hC : Measurable C) (hb : ∀ x a, C x a ∈ Icc (0 : ℝ) 1)
    (hf : klDiv μ ν ≠ ⊤) {Jstar : Fin m → ℝ}
    (hmatch : meanVec μ C = meanVec (pairFamily ν C Jstar) C) :
    (⨅ J, klDiv μ (pairFamily ν C J)) = klDiv μ (pairFamily ν C Jstar) ∧
    klDiv μ (pairFamily ν C Jstar) ≠ ⊤ ∧
    ∀ W : Set X, MeasurableSet W →
      ((pairFamily ν C Jstar).real W = 0 → μ.real W = 0) ∧
      ((pairFamily ν C Jstar).real W = 1 → μ.real W = 1) ∧
      binKL (μ.real W) ((pairFamily ν C Jstar).real W) ≤
        (klDiv μ (pairFamily ν C Jstar)).toReal := by
  have := pair_probability hC hb ν Jstar
  have hfin := entropy_finite_pair hC hb hf Jstar
  have hac := (klDiv_ne_top_iff.1 hfin).1
  have hzero : ∀ W : Set X, (pairFamily ν C Jstar).real W = 0 → μ.real W = 0 := fun W h =>
    (measureReal_eq_zero_iff).2 (hac ((measureReal_eq_zero_iff).1 h))
  refine ⟨le_antisymm (iInf_le _ Jstar) (le_iInf fun J => ?_), hfin, fun W hW =>
    ⟨hzero W, fun h => ?_, binary_bound hfin W hW⟩⟩
  swap
  · have h1 := hzero Wᶜ (by rw [probReal_compl_eq_one_sub hW, h, sub_self])
    rw [probReal_compl_eq_one_sub hW] at h1
    linarith
  rw [pair_pythagoras hC hb hf hmatch J]
  exact le_add_right le_rfl

end ChromatinGCI
