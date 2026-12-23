-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Theorem 6(1): false discovery rate under arbitrary dependence -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction

noncomputable section
namespace ChromatinGCI

private lemma byLevel_nonneg (m : ℕ) (q : ℝ) (hq : 0 ≤ q) (r : ℕ) :
    0 ≤ byLevel m q r := by
  unfold byLevel
  positivity

private lemma byLevel_mono (m : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    Monotone (byLevel m q) := by
  intro r s hrs
  unfold byLevel
  apply div_le_div_of_nonneg_right ?_ (by positivity)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrs) hq

/-- Bounds, feasibility, and maximality of a greatest feasible natural number. -/
private lemma byFindGreatest_properties
    (P : ℕ → Prop) [DecidablePred P] (hzero : P 0) (n : ℕ) :
    Nat.findGreatest P n ≤ n ∧
      P (Nat.findGreatest P n) ∧
      ∀ k, k ≤ n → P k → k ≤ Nat.findGreatest P n := by
  induction n with
  | zero =>
      simp only [Nat.findGreatest_zero]
      exact ⟨le_rfl, hzero, fun _ hk _ => hk⟩
  | succ n ih =>
      by_cases h : P (n + 1)
      · rw [Nat.findGreatest_eq h]
        exact ⟨le_rfl, h, fun _ hk _ => hk⟩
      · rw [Nat.findGreatest_of_not h]
        refine ⟨ih.1.trans (Nat.le_succ n), ih.2.1, ?_⟩
        intro k hk hkP
        apply ih.2.2 k ?_ hkP
        have hne : k ≠ n + 1 := by
          intro heq
          apply h
          simpa only [heq] using hkP
        omega

/-- The step-up index equals the number of rejected hypotheses. -/
private lemma byReject_card_eq_findGreatest
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ) (p : ι → ℝ) (hq : 0 ≤ q) :
    (byReject q p).card =
      Nat.findGreatest
        (fun r => r ≤ (Finset.univ.filter fun j =>
          p j ≤ byLevel (Fintype.card ι) q r).card)
        (Fintype.card ι) := by
  classical
  let m := Fintype.card ι
  let c : ℕ → ℕ := fun r =>
    (Finset.univ.filter fun j => p j ≤ byLevel m q r).card
  let R := Nat.findGreatest (fun r => r ≤ c r) m
  have hprops :=
    byFindGreatest_properties (fun r => r ≤ c r) (Nat.zero_le (c 0)) m
  have hmono : Monotone c := by
    intro r s hrs
    apply Finset.card_le_card
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hj, hjp⟩
    exact Finset.mem_filter.mpr
      ⟨hj, hjp.trans (byLevel_mono m q hq hrs)⟩
  have hCm : c R ≤ m := by
    exact Finset.card_le_univ _
  change c R = R
  apply Nat.le_antisymm
  · exact hprops.2.2 (c R) hCm (hmono hprops.2.1)
  · exact hprops.2.1

/-- Rejection can be expressed using the actual rejection count. -/
private lemma byReject_mem_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ) (p : ι → ℝ) (hq : 0 ≤ q) (i : ι) :
    i ∈ byReject q p ↔
      p i ≤ byLevel (Fintype.card ι) q (byReject q p).card := by
  classical
  rw [byReject_card_eq_findGreatest q p hq]
  simp only [byReject, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The contribution of one hypothesis to the false discovery proportion. -/
private def byContribution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ) (p : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ byReject q p then 1 / (byReject q p).card else 0

private lemma byContribution_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ) (p : ι → ℝ) (i : ι) :
    0 ≤ byContribution q p i := by
  unfold byContribution
  split_ifs <;> positivity

private lemma byContribution_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ) (p : ι → ℝ) (i : ι) :
    byContribution q p i ≤ 1 := by
  classical
  unfold byContribution
  split_ifs with hi
  · have hc : (1 : ℝ) ≤ ((byReject q p).card : ℝ) := by
      exact_mod_cast
        (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨i, hi⟩))
    exact (div_le_one (lt_of_lt_of_le zero_lt_one hc)).2 hc
  · exact zero_le_one

/-- A finite count of measurable predicates is measurable. -/
private lemma measurable_filter_card
    {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (s : Finset ι) (P : ι → Ω → Prop)
    [∀ i ω, Decidable (P i ω)]
    (hP : ∀ i ∈ s, MeasurableSet {ω | P i ω}) :
    Measurable (fun ω => (s.filter fun i => P i ω).card) := by
  classical
  revert hP
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simpa using
        (measurable_const : Measurable (fun _ : Ω => (0 : ℕ)))
  | @insert a s ha ih =>
      intro hP
      have hs : Measurable (fun ω => (s.filter fun i => P i ω).card) :=
        ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))
      have haP : MeasurableSet {ω | P a ω} :=
        hP a (Finset.mem_insert_self a s)
      have heq :
          (fun ω => ((insert a s).filter fun i => P i ω).card) =
            (fun ω =>
              if P a ω then (s.filter fun i => P i ω).card + 1
              else (s.filter fun i => P i ω).card) := by
        funext ω
        by_cases h : P a ω <;>
          simp [Finset.filter_insert, h, ha]
      rw [heq]
      have hs' :
          Measurable (fun ω => (s.filter fun i => P i ω).card + 1) :=
        hs.add_const 1
      apply Measurable.ite <;> assumption

/-- Measurability of a single contribution, including the step-up index. -/
private lemma measurable_byContribution
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (p : ι → Ω → ℝ) (hp : ∀ i, Measurable (p i))
    (q : ℝ) (i : ι) :
    Measurable (fun ω => byContribution q (fun j => p j ω) i) := by
  classical
  let m := Fintype.card ι
  let c : ℕ → Ω → ℕ := fun r ω =>
    (Finset.univ.filter fun j => p j ω ≤ byLevel m q r).card
  have hc (r : ℕ) : Measurable (c r) := by
    apply measurable_filter_card
    intro j hj
    exact measurableSet_le (hp j) measurable_const
  let R : Ω → ℕ := fun ω =>
    Nat.findGreatest (fun r => r ≤ c r ω) m
  have hR : Measurable R := by
    dsimp only [R]
    apply measurable_findGreatest
    intro r hr
    exact measurableSet_le measurable_const (hc r)
  have hcast : Measurable (fun n : ℕ => (n : ℝ)) :=
    (continuous_of_discreteTopology :
      Continuous (fun n : ℕ => (n : ℝ))).measurable
  have hlevel : Measurable (fun ω => byLevel m q (R ω)) := by
    unfold byLevel
    exact ((hcast.comp hR).mul_const q).div_const _
  have hmem (j : ι) :
      MeasurableSet {ω | j ∈ byReject q (fun k => p k ω)} := by
    simpa only [byReject, Finset.mem_filter, Finset.mem_univ, true_and]
      using (measurableSet_le (hp j) hlevel)
  have hcount :
      Measurable (fun ω => (byReject q (fun j => p j ω)).card) := by
    change Measurable (fun ω =>
      (Finset.univ.filter fun j =>
        p j ω ≤ byLevel m q (R ω)).card)
    apply measurable_filter_card
    intro j hj
    exact measurableSet_le (hp j) hlevel
  have hquot :
      Measurable (fun ω =>
        (1 : ℝ) / ((byReject q (fun j => p j ω)).card : ℝ)) :=
    measurable_const.div (hcast.comp hcount)
  unfold byContribution
  apply Measurable.ite
  all_goals
    first
    | exact hmem i
    | exact hquot
    | exact measurable_const

/-- Every single contribution is integrable, independently of null validity. -/
private lemma integrable_byContribution
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (p : ι → Ω → ℝ) (hp : ∀ i, Measurable (p i))
    (q : ℝ) (i : ι) :
    Integrable (fun ω => byContribution q (fun j => p j ω) i) Pr := by
  apply (integrable_const (1 : ℝ)).mono'
    (measurable_byContribution p hp q i).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs,
      abs_of_nonneg (byContribution_nonneg q (fun j => p j ω) i)]
    exact byContribution_le_one q (fun j => p j ω) i

open Classical in
/-- For an empty rejection set both quotients are `0`. -/
private lemma falseProp_eq_div {ι : Type*} [Fintype ι] (q : ℝ) (p : ι → ℝ) (H₀ : Finset ι) :
    falseProp q p H₀ = ((byReject q p ∩ H₀).card : ℝ) / (byReject q p).card := by
  unfold falseProp
  rcases Nat.eq_zero_or_pos (byReject q p).card with h | h
  · have h1 : byReject q p ∩ H₀ = ∅ := by
      rw [Finset.card_eq_zero.1 h, Finset.empty_inter]
    rw [h1, Finset.card_empty, Nat.cast_zero, zero_div, zero_div]
  · rw [max_eq_left (by exact_mod_cast h)]

private lemma falseProp_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ) (p : ι → ℝ) (H₀ : Finset ι) :
    falseProp q p H₀ = ∑ i ∈ H₀, byContribution q p i := by
  classical
  have hcount :
      (∑ i ∈ H₀, if i ∈ byReject q p then (1 : ℝ) else 0) =
        ((H₀.filter fun i => i ∈ byReject q p).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  rw [falseProp_eq_div]
  calc
    _ = ((H₀.filter fun i => i ∈ byReject q p).card : ℝ) /
        (byReject q p).card := by
      apply congrArg
        (fun s : Finset ι => (s.card : ℝ) / (byReject q p).card)
      ext i
      simp only [Finset.mem_inter, Finset.mem_filter]
      exact and_comm
    _ = ∑ i ∈ H₀, byContribution q p i := by
      rw [← hcount, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hmem : i ∈ byReject q p <;> simp [byContribution, hmem]

/-- At level zero a true null contributes zero almost everywhere. -/
private lemma byContribution_zero_level
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (Pr : Measure Ω) [IsProbabilityMeasure Pr] (p : ι → Ω → ℝ) (i : ι)
    (hnull : ∀ α : ℝ, 0 ≤ α → Pr.real {ω | p i ω ≤ α} ≤ α) :
    Integrable (fun ω => byContribution 0 (fun j => p j ω) i) Pr ∧
      (∫ ω, byContribution 0 (fun j => p j ω) i ∂Pr) ≤ 0 := by
  classical
  have hreal : (Pr {ω | p i ω ≤ 0}).toReal = 0 := by
    exact le_antisymm (hnull 0 le_rfl) ENNReal.toReal_nonneg
  have hz : Pr {ω | p i ω ≤ 0} = 0 := by
    apply
      (ENNReal.toReal_eq_toReal_iff'
        (measure_ne_top Pr _) ENNReal.zero_ne_top).mp
    simpa using hreal
  have hae : ∀ᵐ ω ∂Pr, 0 < p i ω := by
    rw [ae_iff]
    simpa only [not_lt] using hz
  have hcongr :
      (fun ω => byContribution 0 (fun j => p j ω) i) =ᵐ[Pr]
        (fun _ : Ω => (0 : ℝ)) := by
    filter_upwards [hae] with ω hω
    have hnot : i ∉ byReject 0 (fun j => p j ω) := by
      intro hmem
      have hle : p i ω ≤ 0 := by
        have hh := (Finset.mem_filter.mp hmem).2
        simpa only [byLevel, mul_zero, zero_div] using hh
      exact (not_le_of_gt hω) hle
    simp [byContribution, hnot]
  constructor
  · exact (integrable_zero Ω ℝ Pr).congr hcongr.symm
  · rw [integral_congr_ae hcongr]
    simp

/-- The successive drops of the reciprocal sequence. -/
private def byWeight (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)

private lemma byWeight_nonneg (k : ℕ) : 0 ≤ byWeight k := by
  unfold byWeight
  apply sub_nonneg.mpr
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- A scalar envelope depending only on one p-value and the thresholds.

The terminal term makes the reciprocal weights telescope exactly.
-/
private def byEnvelope (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.range n, if x ≤ a (k + 1) then byWeight k else 0) +
    if x ≤ a n then 1 / ((n : ℝ) + 1) else 0

private lemma byEnvelope_nonneg (n : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    0 ≤ byEnvelope n a x := by
  unfold byEnvelope
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro k hk
    split_ifs
    · exact byWeight_nonneg k
    · exact le_rfl
  · split_ifs <;> positivity

/-- Once the `r`-th threshold is passed, the envelope is at least `1/r`. -/
private lemma byEnvelope_ge
    (a : ℕ → ℝ) (ha : Monotone a) (x : ℝ)
    (r : ℕ) (hr : 0 < r) (hx : x ≤ a r)
    (n : ℕ) (hrn : r ≤ n) :
    1 / (r : ℝ) ≤ byEnvelope n a x := by
  revert hrn
  induction n with
  | zero =>
      intro hrn
      omega
  | succ n ih =>
      intro hrn
      have hnext : x ≤ a (n + 1) := hx.trans (ha hrn)
      have hweight :
          byWeight n + 1 / (((n + 1 : ℕ) : ℝ) + 1) =
            1 / ((n : ℝ) + 1) := by
        simp only [byWeight, Nat.cast_add, Nat.cast_one]
        have hden : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
        rw [hden]
        ring
      by_cases hprev : r ≤ n
      · have hn : x ≤ a n := hx.trans (ha hprev)
        have hbound := ih hprev
        unfold byEnvelope at hbound ⊢
        rw [Finset.sum_range_succ]
        simp only [hnext, hn, if_pos] at hbound ⊢
        linarith
      · have hre : r = n + 1 := by omega
        have hsum :
            0 ≤ ∑ k ∈ Finset.range n,
              if x ≤ a (k + 1) then byWeight k else 0 := by
          apply Finset.sum_nonneg
          intro k hk
          split_ifs
          · exact byWeight_nonneg k
          · exact le_rfl
        rw [hre]
        unfold byEnvelope
        rw [Finset.sum_range_succ]
        simp only [hnext, if_pos]
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] at hweight ⊢
        linarith

/-- Deterministic reduction from the step-up contribution to a scalar envelope. -/
private lemma byContribution_le_envelope
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ) (p : ι → ℝ) (hq : 0 ≤ q) (i : ι) :
    byContribution q p i ≤
      byEnvelope (Fintype.card ι) (byLevel (Fintype.card ι) q) (p i) := by
  classical
  by_cases hi : i ∈ byReject q p
  · have hr : 0 < (byReject q p).card :=
      Finset.card_pos.mpr ⟨i, hi⟩
    have hrm : (byReject q p).card ≤ Fintype.card ι :=
      Finset.card_le_univ _
    have hx :
        p i ≤ byLevel (Fintype.card ι) q (byReject q p).card :=
      (byReject_mem_iff q p hq i).mp hi
    simpa only [byContribution, if_pos hi] using
      (byEnvelope_ge (byLevel (Fintype.card ι) q)
        (byLevel_mono (Fintype.card ι) q hq) (p i)
        (byReject q p).card hr hx (Fintype.card ι) hrm)
  · simpa only [byContribution, if_neg hi] using
      (byEnvelope_nonneg (Fintype.card ι)
        (byLevel (Fintype.card ι) q) (p i))

/-- The weighted thresholds have exactly the harmonic normalization. -/
private lemma byWeight_normalization (m : ℕ) :
    (∑ k ∈ Finset.range m, ((k : ℝ) + 1) * byWeight k) +
        (m : ℝ) / ((m : ℝ) + 1) =
      ∑ k ∈ Finset.range m, 1 / ((k : ℝ) + 1) := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Nat.cast_succ]
      have hstep :
          ((m : ℝ) + 1) * byWeight m +
              ((m : ℝ) + 1) / ((m : ℝ) + 1 + 1) =
            (m : ℝ) / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by
        unfold byWeight
        have hden : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
        rw [hden]
        have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
        field_simp [h1, h2] <;> ring
      linarith

/-- The remaining scalar super-uniform estimate.

There is no step-up procedure in this lemma. Expand the finite sum of
indicators, apply super-uniformity with nonnegative coefficients, and use
the harmonic normalization in `byLevel`.
-/
private lemma byEnvelope_integral_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (f : Ω → ℝ) (hf : Measurable f)
    (hnull : ∀ α : ℝ, 0 ≤ α → Pr.real {ω | f ω ≤ α} ≤ α)
    (m : ℕ) (hm : 0 < m) (q : ℝ) (hq : 0 < q) :
    Integrable (fun ω => byEnvelope m (byLevel m q) (f ω)) Pr ∧
      (∫ ω, byEnvelope m (byLevel m q) (f ω) ∂Pr) ≤ q / m := by
  classical
  have hpiece (r : ℕ) (b : ℝ) :
      Integrable (fun ω => if f ω ≤ byLevel m q r then b else 0) Pr := by
    have hs : MeasurableSet {ω | f ω ≤ byLevel m q r} :=
      measurableSet_le hf measurable_const
    have heq :
        (fun ω => if f ω ≤ byLevel m q r then b else 0) =
          ({ω | f ω ≤ byLevel m q r}.indicator (fun _ : Ω => b)) := by
      funext ω
      by_cases h : f ω ≤ byLevel m q r <;>
        simp [Set.indicator_apply, h]
    rw [heq]
    exact (integrable_const b : Integrable (fun _ : Ω => b) Pr).indicator hs
  have hvalue (r : ℕ) (b : ℝ) :
      (∫ ω, (if f ω ≤ byLevel m q r then b else 0) ∂Pr) =
        Pr.real {ω | f ω ≤ byLevel m q r} * b := by
    simpa only [Set.indicator_apply, Set.mem_setOf_eq, smul_eq_mul] using
      (integral_indicator_const (μ := Pr) b
        (measurableSet_le hf
          (measurable_const :
            Measurable (fun _ : Ω => byLevel m q r))))
  have hbound (r : ℕ) (b : ℝ) (hb : 0 ≤ b) :
      (∫ ω, (if f ω ≤ byLevel m q r then b else 0) ∂Pr) ≤
        byLevel m q r * b := by
    rw [hvalue r b]
    exact mul_le_mul_of_nonneg_right
      (hnull _ (byLevel_nonneg m q hq.le r)) hb
  have hsum :
      Integrable (fun ω => ∑ k ∈ Finset.range m,
        if f ω ≤ byLevel m q (k + 1) then byWeight k else 0) Pr :=
    integrable_finset_sum (Finset.range m)
      (fun k _ => hpiece (k + 1) (byWeight k))
  let H : ℝ := ∑ k ∈ Finset.range m, 1 / ((k : ℝ) + 1)
  have hH : 0 < H := by
    dsimp only [H]
    exact Finset.sum_pos'
      (fun k hk => by positivity)
      ⟨0, Finset.mem_range.mpr hm, by norm_num⟩
  let c : ℝ := q / ((m : ℝ) * H)
  have hlevel (r : ℕ) : byLevel m q r = (r : ℝ) * c := by
    dsimp only [byLevel, c, H]
    ring
  have hnorm :
      (∑ k ∈ Finset.range m, byLevel m q (k + 1) * byWeight k) +
          byLevel m q m * (1 / ((m : ℝ) + 1)) =
        q / (m : ℝ) := by
    calc
      _ = c * ((∑ k ∈ Finset.range m, ((k : ℝ) + 1) * byWeight k) +
          (m : ℝ) / ((m : ℝ) + 1)) := by
        rw [mul_add, Finset.mul_sum]
        apply congrArg₂ (· + ·)
        · apply Finset.sum_congr rfl
          intro k hk
          rw [hlevel]
          simp only [Nat.cast_add, Nat.cast_one]
          ring
        · rw [hlevel]
          ring
      _ = c * H := by
        rw [byWeight_normalization]
      _ = q / (m : ℝ) := by
        have hm0 : (m : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.ne_of_gt hm)
        dsimp only [c]
        field_simp [hm0, ne_of_gt hH] <;> ring
  have henvelope :
      Integrable (fun ω => byEnvelope m (byLevel m q) (f ω)) Pr := by
    exact hsum.add (hpiece m (1 / ((m : ℝ) + 1)))
  refine ⟨henvelope, ?_⟩
  simp only [byEnvelope]
  rw [integral_add hsum (hpiece m (1 / ((m : ℝ) + 1))),
    integral_finset_sum (Finset.range m)
      (fun k _ => hpiece (k + 1) (byWeight k))]
  calc
    _ ≤ (∑ k ∈ Finset.range m, byLevel m q (k + 1) * byWeight k) +
        byLevel m q m * (1 / ((m : ℝ) + 1)) := by
      exact add_le_add
        (Finset.sum_le_sum
          (fun k hk => hbound (k + 1) (byWeight k) (byWeight_nonneg k)))
        (hbound m (1 / ((m : ℝ) + 1)) (by positivity))
    _ = q / (m : ℝ) := hnorm

/-- The positive-level, single-null estimate, reduced to the scalar envelope. -/
private lemma byContribution_bound_pos
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (Pr : Measure Ω) [IsProbabilityMeasure Pr] (p : ι → Ω → ℝ)
    (hp : ∀ i, Measurable (p i)) (i : ι)
    (hnull : ∀ α : ℝ, 0 ≤ α → Pr.real {ω | p i ω ≤ α} ≤ α)
    (q : ℝ) (hq : 0 < q) :
    Integrable (fun ω => byContribution q (fun j => p j ω) i) Pr ∧
      (∫ ω, byContribution q (fun j => p j ω) i ∂Pr) ≤
        q / Fintype.card ι := by
  have hm : 0 < Fintype.card ι :=
    Fintype.card_pos_iff.mpr ⟨i⟩
  have hint := integrable_byContribution Pr p hp q i
  have henv :=
    byEnvelope_integral_bound Pr (p i) (hp i) hnull
      (Fintype.card ι) hm q hq
  refine ⟨hint, ?_⟩
  calc
    (∫ ω, byContribution q (fun j => p j ω) i ∂Pr) ≤
        ∫ ω, byEnvelope (Fintype.card ι)
          (byLevel (Fintype.card ι) q) (p i ω) ∂Pr := by
      apply integral_mono_ae hint henv.1
      exact Filter.Eventually.of_forall fun ω =>
        byContribution_le_envelope q (fun j => p j ω) hq.le i
    _ ≤ q / Fintype.card ι := henv.2

/-- **The Benjamini–Yekutieli theorem.** For `p`-values `p_i` on one probability space with
arbitrary dependence, such that `ℙ(p_i ≤ α) ≤ α` for every true null hypothesis `i ∈ H₀`, the
procedure at level `q ≥ 0` has false discovery rate at most `q |H₀| / m`. -/
public theorem benjamini_yekutieli_proof {ι Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (p : ι → Ω → ℝ)
    (hp : ∀ i, Measurable (p i)) (H₀ : Finset ι)
    (hnull : ∀ i ∈ H₀, ∀ α : ℝ, 0 ≤ α → Pr.real {ω | p i ω ≤ α} ≤ α) (q : ℝ) (hq : 0 ≤ q) :
    Integrable (fun ω => falseProp q (fun i => p i ω) H₀) Pr ∧
      ∫ ω, falseProp q (fun i => p i ω) H₀ ∂Pr ≤ q * H₀.card / Fintype.card ι := by
  classical
  have hsingle : ∀ i ∈ H₀,
      Integrable (fun ω => byContribution q (fun j => p j ω) i) Pr ∧
        (∫ ω, byContribution q (fun j => p j ω) i ∂Pr) ≤
          q / Fintype.card ι := by
    intro i hi
    rcases eq_or_lt_of_le hq with hzero | hpos
    · subst q
      simpa only [zero_div] using
        (byContribution_zero_level Pr p i (hnull i hi))
    · exact byContribution_bound_pos Pr p hp i (hnull i hi) q hpos
  refine ⟨?_, ?_⟩
  · simp only [falseProp_eq_sum]
    exact integrable_finsetSum _ fun i hi => (hsingle i hi).1
  calc
    (∫ ω, falseProp q (fun i => p i ω) H₀ ∂Pr) =
        ∫ ω, ∑ i ∈ H₀, byContribution q (fun j => p j ω) i ∂Pr := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall
            (fun ω => falseProp_eq_sum q (fun i => p i ω) H₀)
    _ = ∑ i ∈ H₀, ∫ ω, byContribution q (fun j => p j ω) i ∂Pr := by
          exact integral_finset_sum H₀ (fun i hi => (hsingle i hi).1)
    _ ≤ ∑ _i ∈ H₀, q / (Fintype.card ι : ℝ) := by
          exact Finset.sum_le_sum (fun i hi => (hsingle i hi).2)
    _ = q * H₀.card / Fintype.card ι := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring

end ChromatinGCI
