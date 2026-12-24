-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
import Mathlib.Tactic.NormNum

/-! # Finite families of linear contact events -/

open MeasureTheory Set

noncomputable section
namespace ChromatinGCI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E]

/-- The two-set conclusion of the Gaussian correlation inequality, formulated
as a property of a measure so its preservation can be proved independently. -/
@[expose] public def Correlated (μ : Measure E) : Prop :=
  ∀ A B : Set E, ContactBody A → ContactBody B → μ.real A * μ.real B ≤ μ.real (A ∩ B)

omit [MeasurableSpace E] in
public theorem ContactBody.zero {A : Set E} (h : ContactBody A) : 0 ∈ A := by
  obtain ⟨⟨x, hx⟩, _, hc, hs⟩ := h
  simpa [smul_neg] using hc hx (hs x hx) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (1:ℝ)/2 + 1/2 = 1 by norm_num)

omit [MeasurableSpace E] in
public theorem ContactBody.inter {A B : Set E} (h : ContactBody A) (k : ContactBody B) :
    ContactBody (A ∩ B) :=
  ⟨⟨0, h.zero, k.zero⟩, h.2.1.inter k.2.1, h.2.2.1.inter k.2.2.1,
    fun x hx => ⟨h.2.2.2 x hx.1, k.2.2.2 x hx.2⟩⟩

omit [MeasurableSpace E] in
public theorem ContactBody.preimage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Set E} (h : ContactBody A) (L : F →L[ℝ] E) : ContactBody (L ⁻¹' A) := by
  refine ⟨⟨0, ?_⟩, h.2.1.preimage L.continuous, h.2.2.1.linear_preimage L.toLinearMap, ?_⟩
  · simpa using h.zero
  · intro x hx
    simpa using h.2.2.2 (L x) hx

variable {ι : Type*} {A : ι → Set E}

omit [MeasurableSpace E] in
public theorem ContactBody.biInter (hA : ∀ i, ContactBody (A i)) (s : Finset ι) :
    ContactBody (⋂ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (show ContactBody (Set.univ : Set E) from
      ⟨univ_nonempty, isClosed_univ, convex_univ, fun _ _ => mem_univ _⟩)
  | @insert i s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (hA i).inter ih

variable {μ : Measure E} [IsProbabilityMeasure μ]

/-- The product bound includes the empty family with probability one. -/
public theorem Correlated.product (hμ : Correlated μ) (hA : ∀ i, ContactBody (A i))
    (s : Finset ι) : (∏ i ∈ s, μ.real (A i)) ≤ μ.real (⋂ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.set_biInter_insert]
    exact (mul_le_mul_of_nonneg_left ih measureReal_nonneg).trans
      (hμ _ _ (hA i) (ContactBody.biInter hA s))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Both inequalities of Theorem 2(1), for arbitrary linear edge maps. -/
public theorem Correlated.partition [DecidableEq ι] (hμ : Correlated μ)
    (L : ι → E →L[ℝ] F) (B : ι → Set F) (hB : ∀ i, ContactBody (B i))
    (s t : Finset ι) (hst : Disjoint s t) :
    μ.real (⋂ i ∈ s, L i ⁻¹' B i) * μ.real (⋂ i ∈ t, L i ⁻¹' B i) ≤
      μ.real (⋂ i ∈ s ∪ t, L i ⁻¹' B i) ∧
    (∏ i ∈ s ∪ t, μ.real (L i ⁻¹' B i)) ≤
      μ.real (⋂ i ∈ s, L i ⁻¹' B i) * μ.real (⋂ i ∈ t, L i ⁻¹' B i) := by
  have ha : ∀ i, ContactBody (L i ⁻¹' B i) := fun i => (hB i).preimage (L i)
  constructor
  · have hu : (⋂ i ∈ s ∪ t, L i ⁻¹' B i) =
        (⋂ i ∈ s, L i ⁻¹' B i) ∩ (⋂ i ∈ t, L i ⁻¹' B i) := by
      ext x
      simp only [mem_iInter, Finset.mem_union, or_imp, forall_and, mem_inter_iff]
    rw [hu]
    exact hμ _ _ (ContactBody.biInter ha s) (ContactBody.biInter ha t)
  · rw [Finset.prod_union hst]
    exact mul_le_mul (hμ.product ha s) (hμ.product ha t)
      (Finset.prod_nonneg fun _ _ => measureReal_nonneg) measureReal_nonneg

omit [IsProbabilityMeasure μ] in
public theorem Correlated.wedge (hμ : Correlated μ) {U V : Set E}
    (hu : ContactBody U) (hv : ContactBody V) (pu : 0 < μ.real U) (pv : 0 < μ.real V) :
    1 ≤ μ.real (U ∩ V) / (μ.real U * μ.real V) :=
  (one_le_div (mul_pos pu pv)).2 (hμ U V hu hv)

omit [IsProbabilityMeasure μ] in
public theorem Correlated.clique (hμ : Correlated μ) {U V W : Set E}
    (hu : ContactBody U) (hv : ContactBody V) (hw : ContactBody W) :
    μ.real U * μ.real V * μ.real W ≤ μ.real (U ∩ V ∩ W) :=
  (mul_le_mul_of_nonneg_right (hμ U V hu hv) measureReal_nonneg).trans
    (hμ _ _ (hu.inter hv) hw)

end ChromatinGCI
