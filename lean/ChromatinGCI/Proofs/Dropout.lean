-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Independent detection and star probabilities -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

noncomputable section
namespace ChromatinGCI

variable {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Cancellation of the flank efficiencies in a nonempty star. -/
public theorem dropout_ratio (s : Finset ι) (hs : s.Nonempty)
    (p e : ι → ℝ) (h w : ℝ) (hp : ∀ i ∈ s, 0 < p i) (he : ∀ i ∈ s, 0 < e i)
    (hh : 0 < h) (hh1 : h ≤ 1) (hw : 0 ≤ w) :
    let Q := w / ∏ i ∈ s, p i
    let obs := w * (h * ∏ i ∈ s, e i) / ∏ i ∈ s, (p i * (h * e i))
    obs = 1 / h ^ (s.card - 1) * Q ∧ Q ≤ obs := by
  dsimp only
  have hprod := Finset.prod_pos hp
  have heprod := Finset.prod_pos he
  have hcard := Finset.card_pos.mpr hs
  have heq : w * (h * ∏ i ∈ s, e i) / ∏ i ∈ s, (p i * (h * e i)) =
      1 / h ^ (s.card - 1) * (w / ∏ i ∈ s, p i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      show h ^ s.card = h ^ (s.card - 1) * h by
        rw [← pow_succ, Nat.sub_add_cancel hcard]]
    field_simp
  refine ⟨heq, ?_⟩
  rw [heq]
  exact le_mul_of_one_le_left (div_nonneg hw hprod.le)
    ((one_le_div (pow_pos hh _)).mpr (pow_le_one₀ hh.le hh1))

variable [DecidableEq ι] (μ : Measure X)
    (ν : Measure Y) [IsProbabilityMeasure ν]

/-- Theorem 4(1). Detection events are mutually independent. The product
measure models independence between the conformation and the entire mask. -/
public theorem dropout_star (A : ι → Set X) (O : ι → Set Y) (ho : iIndepSet O ν)
    (j : ι) (s : Finset ι) (hs : s.Nonempty) (hj : j ∉ s)
    (hp : ∀ i ∈ s, 0 < μ.real (A i)) (he : ∀ i ∈ insert j s, 0 < ν.real (O i)) :
    let Q := μ.real (⋂ i ∈ s, A i) / ∏ i ∈ s, μ.real (A i)
    let obs := (μ.prod ν).real ((⋂ i ∈ s, A i) ×ˢ (⋂ i ∈ insert j s, O i)) /
      ∏ i ∈ s, (μ.prod ν).real (A i ×ˢ (O j ∩ O i))
    obs = 1 / ν.real (O j) ^ (s.card - 1) * Q ∧ Q ≤ obs := by
  have hm (t : Finset ι) : ν.real (⋂ i ∈ t, O i) = ∏ i ∈ t, ν.real (O i) := by
    simp only [measureReal_def, ho.meas_biInter t, ENNReal.toReal_prod]
  have hedge : (∏ i ∈ s, (μ.prod ν).real (A i ×ˢ (O j ∩ O i))) =
      ∏ i ∈ s, μ.real (A i) * (ν.real (O j) * ν.real (O i)) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hji : j ≠ i := fun e => hj (e.symm ▸ hi)
    have hji' := hm {j,i}
    rw [Finset.set_biInter_insert, Finset.prod_insert (by simpa using hji)] at hji'
    simp only [Finset.prod_singleton, Finset.set_biInter_singleton] at hji'
    rw [measureReal_prod_prod, hji']
  dsimp only
  rw [hedge, measureReal_prod_prod, hm, Finset.prod_insert hj]
  exact dropout_ratio s hs (fun i => μ.real (A i)) (fun i => ν.real (O i)) _ _ hp
    (fun i hi => he i (Finset.mem_insert_of_mem hi)) (he j (Finset.mem_insert_self _ _))
    ((measureReal_mono (subset_univ _) (measure_ne_top ν _)).trans_eq probReal_univ)
    measureReal_nonneg

/-- The two-flank case, with the no-spurious-violation implication. -/
public theorem dropout_wedge (A : ι → Set X) (O : ι → Set Y) (ho : iIndepSet O ν)
    (j i k : ι) (hji : j ≠ i) (hjk : j ≠ k) (hik : i ≠ k)
    (pi : 0 < μ.real (A i)) (pk : 0 < μ.real (A k))
    (ej : 0 < ν.real (O j)) (ei : 0 < ν.real (O i)) (ek : 0 < ν.real (O k)) :
    let Q := μ.real (A i ∩ A k) / (μ.real (A i) * μ.real (A k))
    let obs := (μ.prod ν).real ((A i ∩ A k) ×ˢ (O j ∩ (O i ∩ O k))) /
      ((μ.prod ν).real (A i ×ˢ (O j ∩ O i)) * (μ.prod ν).real (A k ×ˢ (O j ∩ O k)))
    obs = 1 / ν.real (O j) * Q ∧ Q ≤ obs ∧ (1 ≤ Q → 1 ≤ obs) := by
  have h := dropout_star μ ν A O ho j {i,k} (by simp) (by simp [hji, hjk])
    (by simp [pi, pk]) (by simp [ej, ei, ek])
  dsimp only at h ⊢
  have hneq : i ∉ ({k} : Finset ι) := by simpa using hik
  simp only [Finset.set_biInter_insert, Finset.set_biInter_singleton, Finset.prod_insert hneq,
    Finset.prod_singleton, Finset.card_insert_of_notMem hneq, Finset.card_singleton, Nat.add_sub_cancel, pow_one] at h
  exact ⟨h.1, h.2, fun hq => hq.trans h.2⟩

/-- Conditioning on any positive-probability mask event preserves every
conformation probability, in particular all three terms of the wedge ratio. -/
public theorem complete_case [IsProbabilityMeasure μ] (A : Set X) (mask : Set Y) (h : 0 < ν.real mask) :
    (μ.prod ν).real (A ×ˢ mask) / (μ.prod ν).real (univ ×ˢ mask) = μ.real A := by
  rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, one_mul,
    mul_div_cancel_right₀ _ h.ne']

end ChromatinGCI
