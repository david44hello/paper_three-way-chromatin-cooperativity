-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic

/-! # Theorem 6(2): the second moment bound for tests -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction

noncomputable section
namespace ChromatinGCI

private lemma integrable_of_uniform_norm_bound {Y : Type*} [MeasurableSpace Y]
    (Q : Measure Y) [IsFiniteMeasure Q] {f : Y → ℝ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ y, ‖f y‖ ≤ C) :
    Integrable f Q := by
  refine (integrable_const C).mono' hf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall hC

private lemma integrable_mul_of_uniform_bounds {Y : Type*} [MeasurableSpace Y]
    (Q : Measure Y) [IsFiniteMeasure Q] {f g : Y → ℝ}
    (hf : Measurable f) (hg : Measurable g) {A B : ℝ}
    (hA : 0 ≤ A) (hfA : ∀ y, ‖f y‖ ≤ A) (hgB : ∀ y, ‖g y‖ ≤ B) :
    Integrable (fun y => f y * g y) Q := by
  apply integrable_of_uniform_norm_bound Q (hf.mul hg) (A * B)
  intro y
  change ‖f y * g y‖ ≤ A * B
  rw [norm_mul]
  exact mul_le_mul (hfA y) (hgB y) (norm_nonneg _) hA

private lemma integrable_finset_sum_aux {ι Y : Type*} [MeasurableSpace Y]
    (Q : Measure Y) [IsFiniteMeasure Q] (s : Finset ι) (f : ι → Y → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) Q) :
    Integrable (fun y => ∑ i ∈ s, f i y) Q := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simpa only [Finset.sum_empty] using
        (integrable_const (0 : ℝ) :
          Integrable (fun _ : Y => (0 : ℝ)) Q)
  | @insert i s hi ih =>
      intro hf
      have hi' : Integrable (f i) Q :=
        hf i (Finset.mem_insert_self i s)
      have hs' : Integrable (fun y => ∑ j ∈ s, f j y) Q :=
        ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      refine (hi'.add hs').congr ?_
      exact Filter.Eventually.of_forall fun y => by
        simp only [Pi.add_apply, Finset.sum_insert hi]

/-- The Cauchy--Schwarz step, proved using a nonnegative quadratic integral. -/
private lemma four_sq_integral_mul_le {Y : Type*} [MeasurableSpace Y]
    (Q : Measure Y) [IsProbabilityMeasure Q] (u v : Y → ℝ)
    (hu : Integrable (fun y => u y ^ 2) Q)
    (hv : Integrable (fun y => v y ^ 2) Q)
    (huv : Integrable (fun y => u y * v y) Q)
    (hvB : ∀ y, v y ^ 2 ≤ (1 / 4 : ℝ)) :
    4 * (∫ y, u y * v y ∂Q) ^ 2 ≤ ∫ y, u y ^ 2 ∂Q := by
  let a : ℝ := ∫ y, u y * v y ∂Q
  have hvm : (∫ y, v y ^ 2 ∂Q) ≤ (1 / 4 : ℝ) := by
    calc
      _ ≤ ∫ _ : Y, (1 / 4 : ℝ) ∂Q :=
        integral_mono hv (integrable_const _) hvB
      _ = _ := by simp
  have hquad :
      (∫ y, (u y - 4 * a * v y) ^ 2 ∂Q) =
        (∫ y, u y ^ 2 ∂Q) -
          8 * a * (∫ y, u y * v y ∂Q) +
          16 * a ^ 2 * (∫ y, v y ^ 2 ∂Q) := by
    calc
      _ = ∫ y, u y ^ 2 - (8 * a) * (u y * v y) +
          (16 * a ^ 2) * (v y ^ 2) ∂Q := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by ring
      _ = _ := by
        rw [integral_add
            (f := fun y => u y ^ 2 - (8 * a) * (u y * v y))
            (g := fun y => (16 * a ^ 2) * (v y ^ 2))
            (hu.sub (huv.const_mul (8 * a)))
            (hv.const_mul (16 * a ^ 2)),
          integral_sub
            (f := fun y => u y ^ 2)
            (g := fun y => (8 * a) * (u y * v y))
            hu (huv.const_mul (8 * a)),
          integral_const_mul, integral_const_mul]
  have hnonneg :
      0 ≤ ∫ y, (u y - 4 * a * v y) ^ 2 ∂Q :=
    integral_nonneg fun y => sq_nonneg _
  rw [hquad] at hnonneg
  change 0 ≤ (∫ y, u y ^ 2 ∂Q) - 8 * a * a +
    16 * a ^ 2 * (∫ y, v y ^ 2 ∂Q) at hnonneg
  have hterm :
      16 * a ^ 2 * (∫ y, v y ^ 2 ∂Q) ≤ 4 * a ^ 2 := by
    calc
      _ ≤ 16 * a ^ 2 * (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hvm (by positivity)
      _ = _ := by ring
  change 4 * a ^ 2 ≤ ∫ y, u y ^ 2 ∂Q
  nlinarith only [hnonneg, hterm]

/-- A bounded likelihood ratio with mean one controls the error of every bounded test. -/
private lemma testing_variance_bound {Y : Type*} [MeasurableSpace Y]
    (Q : Measure Y) [IsProbabilityMeasure Q] (F φ : Y → ℝ)
    (hFm : Measurable F) (hφm : Measurable φ) {C : ℝ}
    (hF : ∀ y, F y ∈ Icc (0 : ℝ) C)
    (hφ : ∀ y, φ y ∈ Icc (0 : ℝ) 1)
    (hmean : ∫ y, F y ∂Q = 1) {γ : ℝ} (hγ : γ < 1)
    (herr : (∫ y, φ y ∂Q) + (∫ y, F y * (1 - φ y) ∂Q) ≤ γ) :
    4 * (1 - γ) ^ 2 ≤ ∫ y, (F y - 1) ^ 2 ∂Q := by
  have hFn (y : Y) : ‖F y‖ ≤ |C| := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hF y).1]
    exact (hF y).2.trans (le_abs_self C)
  have hφn (y : Y) : ‖φ y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ y).1]
    exact (hφ y).2
  have hψm : Measurable (fun y => 1 - φ y) :=
    measurable_const.sub hφm
  have hψn (y : Y) : ‖1 - φ y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hφ y).2)]
    linarith [(hφ y).1]
  have hUm : Measurable (fun y => F y - 1) :=
    hFm.sub measurable_const
  have hVm : Measurable (fun y => φ y - (1 / 2 : ℝ)) :=
    hφm.sub measurable_const
  have hUn (y : Y) : ‖F y - 1‖ ≤ |C| + 1 := by
    calc
      _ ≤ ‖F y‖ + ‖(1 : ℝ)‖ := norm_sub_le _ _
      _ = ‖F y‖ + 1 := by simp
      _ ≤ _ := by linarith [hFn y]
  have hVn (y : Y) : ‖φ y - (1 / 2 : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hφ y).1, (hφ y).2]
  have hA : 0 ≤ |C| + 1 := by positivity
  have hU2 : Integrable (fun y => (F y - 1) ^ 2) Q := by
    simpa only [pow_two] using
      (integrable_mul_of_uniform_bounds Q hUm hUm hA hUn hUn)
  have hV2 : Integrable (fun y => (φ y - (1 / 2 : ℝ)) ^ 2) Q := by
    simpa only [pow_two] using
      (integrable_mul_of_uniform_bounds Q hVm hVm
        (show (0 : ℝ) ≤ 1 by norm_num) hVn hVn)
  have hUV :
      Integrable (fun y => (F y - 1) * (φ y - (1 / 2 : ℝ))) Q :=
    integrable_mul_of_uniform_bounds Q hUm hVm hA hUn hVn
  have hFi : Integrable F Q :=
    integrable_of_uniform_norm_bound Q hFm |C| hFn
  have hφi : Integrable φ Q :=
    integrable_of_uniform_norm_bound Q hφm 1 hφn
  have hFψi : Integrable (fun y => F y * (1 - φ y)) Q :=
    integrable_mul_of_uniform_bounds Q hFm hψm (abs_nonneg C) hFn hψn
  have hvpoint (y : Y) :
      (φ y - (1 / 2 : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) := by
    have hh := mul_nonneg (hφ y).1 (sub_nonneg.mpr (hφ y).2)
    nlinarith
  have hhalf :
      Integrable (fun y => (1 / 2 : ℝ) * F y + (1 / 2 : ℝ)) Q :=
    (hFi.const_mul (1 / 2)).add (integrable_const _)
  have hconst :
      (∫ _ : Y, (1 / 2 : ℝ) ∂Q) = (1 / 2 : ℝ) := by simp
  have hcov :
      (∫ y, (F y - 1) * (φ y - (1 / 2 : ℝ)) ∂Q) =
        1 - (∫ y, φ y ∂Q) - ∫ y, F y * (1 - φ y) ∂Q := by
    calc
      _ = ∫ y, ((1 / 2 : ℝ) * F y + (1 / 2 : ℝ) - φ y) -
          F y * (1 - φ y) ∂Q := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by ring
      _ = _ := by
        rw [integral_sub
            (f := fun y => (1 / 2 : ℝ) * F y + (1 / 2 : ℝ) - φ y)
            (g := fun y => F y * (1 - φ y))
            (hhalf.sub hφi) hFψi,
          integral_sub
            (f := fun y => (1 / 2 : ℝ) * F y + (1 / 2 : ℝ))
            (g := φ)
            hhalf hφi,
          integral_add
            (f := fun y => (1 / 2 : ℝ) * F y)
            (g := fun _ : Y => (1 / 2 : ℝ))
            (hFi.const_mul (1 / 2)) (integrable_const (1 / 2)),
          integral_const_mul, hmean, hconst]
        ring
  have hsep :
      1 - γ ≤ ∫ y, (F y - 1) * (φ y - (1 / 2 : ℝ)) ∂Q := by
    rw [hcov]
    linarith
  have hcov_nonneg :
      0 ≤ ∫ y, (F y - 1) * (φ y - (1 / 2 : ℝ)) ∂Q := by
    linarith
  have hsq :
      (1 - γ) * (1 - γ) ≤
        (∫ y, (F y - 1) * (φ y - (1 / 2 : ℝ)) ∂Q) *
          (∫ y, (F y - 1) * (φ y - (1 / 2 : ℝ)) ∂Q) :=
    mul_le_mul hsep hsep (by linarith) hcov_nonneg
  have hcs := four_sq_integral_mul_le Q
    (fun y => F y - 1) (fun y => φ y - (1 / 2 : ℝ))
    hU2 hV2 hUV hvpoint
  nlinarith only [hsq, hcs]

private def ingsterMixture {X : Type*} {K : ℕ}
    (L : Fin K → X → ℝ) (M : ℕ) (x : Fin M → X) : ℝ :=
  (∑ r : Fin K, ∏ m : Fin M, L r (x m)) / (K : ℝ)

private lemma ingsterMixture_measurable {X : Type*} [MeasurableSpace X] {K : ℕ}
    (L : Fin K → X → ℝ) (hLm : ∀ r, Measurable (L r)) (M : ℕ) :
    Measurable (ingsterMixture L M) := by
  classical
  have hm (r : Fin K) (m : Fin M) :
      Measurable (fun x : Fin M → X => L r (x m)) :=
    (hLm r).comp (measurable_pi_apply m)
  unfold ingsterMixture
  fun_prop

private lemma ingsterMixture_mem_Icc {X : Type*} {K : ℕ}
    (hK : 1 ≤ K) (L : Fin K → X → ℝ)
    (hL0 : ∀ r x, 0 ≤ L r x) {B : ℝ}
    (hLB : ∀ r x, L r x ≤ B) (M : ℕ) :
    ∀ x, ingsterMixture L M x ∈ Icc (0 : ℝ) (|B| ^ M) := by
  classical
  intro x
  have hKpos : (0 : ℝ) < K := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hp0 (r : Fin K) : 0 ≤ ∏ m : Fin M, L r (x m) :=
    Finset.prod_nonneg fun m _ => hL0 r (x m)
  have hpB (r : Fin K) :
      (∏ m : Fin M, L r (x m)) ≤ |B| ^ M := by
    have hprod_le (s : Finset (Fin M)) :
        (∏ m ∈ s, L r (x m)) ≤ ∏ _m ∈ s, |B| := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert m s hm ih =>
          simp only [Finset.prod_insert hm]
          exact mul_le_mul
            ((hLB r (x m)).trans (le_abs_self B))
            ih
            (Finset.prod_nonneg fun j _ => hL0 r (x j))
            (abs_nonneg B)
    calc
      _ ≤ ∏ _m : Fin M, |B| := hprod_le Finset.univ
      _ = _ := by simp
  change
    0 ≤ (∑ r : Fin K, ∏ m : Fin M, L r (x m)) / (K : ℝ) ∧
      (∑ r : Fin K, ∏ m : Fin M, L r (x m)) / (K : ℝ) ≤ |B| ^ M
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun r _ => hp0 r) (le_of_lt hKpos)
  · apply (div_le_iff₀ hKpos).2
    calc
      (∑ r : Fin K, ∏ m : Fin M, L r (x m)) ≤
          ∑ _r : Fin K, |B| ^ M :=
        Finset.sum_le_sum fun r _ => hpB r
      _ = |B| ^ M * (K : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring

/-- Each product likelihood, and hence their average, has mean one. -/
private lemma ingsterMixture_mean {X : Type*} [MeasurableSpace X]
    (P₀ : Measure X) [IsProbabilityMeasure P₀] {K : ℕ} (hK : 1 ≤ K)
    (L : Fin K → X → ℝ) (hLm : ∀ r, Measurable (L r))
    (hL0 : ∀ r x, 0 ≤ L r x) {B : ℝ}
    (hLB : ∀ r x, L r x ≤ B)
    (hL1 : ∀ r, ∫ x, L r x ∂P₀ = 1) (M : ℕ) :
    (∫ x, ingsterMixture L M x
      ∂Measure.pi (fun _ : Fin M => P₀)) = 1 := by
  classical
  have hKpos : (0 : ℝ) < K := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hLi (r : Fin K) : Integrable (L r) P₀ := by
    apply integrable_of_uniform_norm_bound P₀ (hLm r) |B|
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hL0 r x)]
    exact (hLB r x).trans (le_abs_self B)
  have hpi (r : Fin K) :
      Integrable (fun x : Fin M → X => ∏ m : Fin M, L r (x m))
        (Measure.pi (fun _ : Fin M => P₀)) :=
    Integrable.fintype_prod (fun _m : Fin M => hLi r)
  have hpmean (r : Fin K) :
      (∫ x : Fin M → X, (∏ m : Fin M, L r (x m))
        ∂Measure.pi (fun _ : Fin M => P₀)) = 1 := by
    calc
      _ = ∏ _m : Fin M, ∫ x, L r x ∂P₀ :=
        integral_fintype_prod_eq_prod (fun _m : Fin M => L r)
      _ = 1 := by simp only [hL1 r, Finset.prod_const_one]
  unfold ingsterMixture
  rw [integral_div, integral_finset_sum _ (fun r _ => hpi r)]
  simp only [hpmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  exact div_self (ne_of_gt hKpos)

/-- Expanding the square reduces the mixture's variance to the prescribed cross moments. -/
private lemma ingsterMixture_secondMoment {X : Type*} [MeasurableSpace X]
    (P₀ : Measure X) [IsProbabilityMeasure P₀] {K : ℕ} (hK : 1 ≤ K)
    (L : Fin K → X → ℝ) (hLm : ∀ r, Measurable (L r))
    (hL0 : ∀ r x, 0 ≤ L r x) {B : ℝ}
    (hLB : ∀ r x, L r x ≤ B)
    (hL1 : ∀ r, ∫ x, L r x ∂P₀ = 1) {x₀ : ℝ}
    (hcross : ∀ r s, ∫ x, L r x * L s x ∂P₀ =
      if r = s then 1 + x₀ else 1) (M : ℕ) :
    (∫ x, (ingsterMixture L M x - 1) ^ 2
      ∂Measure.pi (fun _ : Fin M => P₀)) =
        ((1 + x₀) ^ M - 1) / (K : ℝ) := by
  classical
  let Q : Measure (Fin M → X) := Measure.pi (fun _ : Fin M => P₀)
  let A (r : Fin K) (x : Fin M → X) : ℝ := ∏ m : Fin M, L r (x m)
  have hLn (r : Fin K) (x : X) : ‖L r x‖ ≤ |B| := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hL0 r x)]
    exact (hLB r x).trans (le_abs_self B)
  have hLi (r s : Fin K) :
      Integrable (fun x => L r x * L s x) P₀ :=
    integrable_mul_of_uniform_bounds P₀ (hLm r) (hLm s)
      (abs_nonneg B) (hLn r) (hLn s)
  have hAi (r s : Fin K) :
      Integrable (fun x => A r x * A s x) Q := by
    dsimp only [A, Q]
    simpa only [Finset.prod_mul_distrib] using
      (Integrable.fintype_prod (fun _m : Fin M => hLi r s))
  have hAmean (r s : Fin K) :
      (∫ x, A r x * A s x ∂Q) =
        (if r = s then 1 + x₀ else 1) ^ M := by
    calc
      _ = ∫ x : Fin M → X, ∏ m : Fin M, (L r (x m) * L s (x m)) ∂Q := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          simp only [A, Finset.prod_mul_distrib]
      _ = ∏ _m : Fin M, ∫ y, L r y * L s y ∂P₀ :=
        integral_fintype_prod_eq_prod
          (fun _m : Fin M => fun y => L r y * L s y)
      _ = _ := by
        simp only [hcross r s, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
  have hrowI (r : Fin K) :
      Integrable (fun x => ∑ s : Fin K, A r x * A s x) Q :=
    integrable_finset_sum_aux Q Finset.univ
      (fun s x => A r x * A s x) (fun s _ => hAi r s)
  have hrowmean (r : Fin K) :
      (∫ x, ∑ s : Fin K, A r x * A s x ∂Q) =
        ∑ s : Fin K, (if r = s then 1 + x₀ else 1) ^ M := by
    rw [integral_finset_sum _ (fun s _ => hAi r s)]
    exact Finset.sum_congr rfl (fun s _ => hAmean r s)
  have hraw :
      (∫ x, ingsterMixture L M x ^ 2 ∂Q) =
        (∑ r : Fin K, ∑ s : Fin K,
          (if r = s then 1 + x₀ else 1) ^ M) / (K : ℝ) ^ 2 := by
    calc
      _ = ∫ x, (∑ r : Fin K, ∑ s : Fin K, A r x * A s x) /
          (K : ℝ) ^ 2 ∂Q := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          change ((∑ r : Fin K, A r x) / (K : ℝ)) ^ 2 =
            (∑ r : Fin K, ∑ s : Fin K, A r x * A s x) / (K : ℝ) ^ 2
          rw [div_pow]
          simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
      _ = _ := by
        rw [integral_div, integral_finset_sum _ (fun r _ => hrowI r)]
        simp_rw [hrowmean]
  have hrow (r : Fin K) :
      (∑ s : Fin K, (if r = s then 1 + x₀ else 1) ^ M) =
        (K : ℝ) + ((1 + x₀) ^ M - 1) := by
    calc
      _ = ∑ s : Fin K,
          (1 + if r = s then ((1 + x₀) ^ M - 1) else 0) := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases hrs : r = s
        · simp only [hrs, if_true]
          ring
        · simp [hrs]
      _ = _ := by
        simp [Finset.sum_add_distrib]
  have hsumcross :
      (∑ r : Fin K, ∑ s : Fin K,
        (if r = s then 1 + x₀ else 1) ^ M) =
        (K : ℝ) * ((K : ℝ) + ((1 + x₀) ^ M - 1)) := by
    calc
      _ = ∑ _r : Fin K, ((K : ℝ) + ((1 + x₀) ^ M - 1)) :=
        Finset.sum_congr rfl (fun r _ => hrow r)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
  have hFm : Measurable (ingsterMixture L M) :=
    ingsterMixture_measurable L hLm M
  have hFbound := ingsterMixture_mem_Icc hK L hL0 hLB M
  have hFn (x : Fin M → X) : ‖ingsterMixture L M x‖ ≤ |B| ^ M := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hFbound x).1]
    exact (hFbound x).2
  have hFi : Integrable (ingsterMixture L M) Q :=
    integrable_of_uniform_norm_bound Q hFm (|B| ^ M) hFn
  have hF2i : Integrable (fun x => ingsterMixture L M x ^ 2) Q := by
    simpa only [pow_two] using
      (integrable_mul_of_uniform_bounds Q hFm hFm
        (show 0 ≤ |B| ^ M by positivity) hFn hFn)
  have hmean : (∫ x, ingsterMixture L M x ∂Q) = 1 :=
    ingsterMixture_mean P₀ hK L hLm hL0 hLB hL1 M
  have hone : (∫ _ : Fin M → X, (1 : ℝ) ∂Q) = 1 := by
    simp [Q]
  have hcenter :
      (∫ x, (ingsterMixture L M x - 1) ^ 2 ∂Q) =
        (∫ x, ingsterMixture L M x ^ 2 ∂Q) - 1 := by
    calc
      _ = ∫ x, ingsterMixture L M x ^ 2 -
          2 * ingsterMixture L M x + 1 ∂Q := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by ring
      _ = _ := by
        rw [integral_add
            (f := fun x => ingsterMixture L M x ^ 2 -
              2 * ingsterMixture L M x)
            (g := fun _ : Fin M → X => (1 : ℝ))
            (hF2i.sub (hFi.const_mul 2)) (integrable_const 1),
          integral_sub
            (f := fun x => ingsterMixture L M x ^ 2)
            (g := fun x => 2 * ingsterMixture L M x)
            hF2i (hFi.const_mul 2),
          integral_const_mul, hmean, hone]
        ring
  have hKpos : (0 : ℝ) < K := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  change (∫ x, (ingsterMixture L M x - 1) ^ 2 ∂Q) = _
  rw [hcenter, hraw, hsumcross]
  field_simp [ne_of_gt hKpos] <;> ring

/-- The remaining product-measure identity for bounded, normalized densities. -/
private lemma ingster_product_withDensity {X : Type*} [MeasurableSpace X]
    (P₀ : Measure X) [IsProbabilityMeasure P₀]
    (l : X → ℝ) (hlm : Measurable l) (hl0 : ∀ x, 0 ≤ l x)
    {B : ℝ} (hlB : ∀ x, l x ≤ B)
    (hl1 : ∫ x, l x ∂P₀ = 1) (M : ℕ) :
    Measure.pi (fun _ : Fin M =>
      P₀.withDensity (fun y => ENNReal.ofReal (l y))) =
      (Measure.pi (fun _ : Fin M => P₀)).withDensity
        (fun x => ENNReal.ofReal (∏ m : Fin M, l (x m))) := by
  classical
  have hli : Integrable l P₀ := by
    apply integrable_of_uniform_norm_bound P₀ hlm |B|
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hl0 x)]
    exact (hlB x).trans (le_abs_self B)
  let ν : Measure X := P₀.withDensity (fun y => ENNReal.ofReal (l y))
  have hνapply (s : Set X) (hs : MeasurableSet s) :
      ν s = ENNReal.ofReal (∫ y in s, l y ∂P₀) := by
    change P₀.withDensity (fun y => ENNReal.ofReal (l y)) s = _
    rw [withDensity_apply _ hs]
    exact (ofReal_integral_eq_lintegral_ofReal
      hli.restrict (Filter.Eventually.of_forall hl0)).symm
  have hνuniv : ν univ = 1 := by
    rw [hνapply univ MeasurableSet.univ]
    simp only [Measure.restrict_univ, hl1, ENNReal.ofReal_one]
  letI : IsProbabilityMeasure ν := ⟨hνuniv⟩
  change Measure.pi (fun _ : Fin M => ν) = _
  refine Measure.pi_eq ?_
  intro s hs
  have hprodI :
      Integrable (fun x : Fin M → X => ∏ m : Fin M, l (x m))
        (Measure.pi (fun m : Fin M => P₀.restrict (s m))) :=
    Integrable.fintype_prod (fun _m : Fin M => hli.restrict)
  have hprod0 (x : Fin M → X) : 0 ≤ ∏ m : Fin M, l (x m) :=
    Finset.prod_nonneg fun m _ => hl0 (x m)
  have hofRealProd (t : Finset (Fin M)) :
      ENNReal.ofReal (∏ m ∈ t, ∫ y in s m, l y ∂P₀) =
        ∏ m ∈ t, ENNReal.ofReal (∫ y in s m, l y ∂P₀) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert m t hm ih =>
        simp only [Finset.prod_insert hm]
        rw [ENNReal.ofReal_mul (integral_nonneg hl0), ih]
  calc
    _ = ∫⁻ x in Set.univ.pi s,
        ENNReal.ofReal (∏ m : Fin M, l (x m))
        ∂Measure.pi (fun _ : Fin M => P₀) :=
      withDensity_apply _ (MeasurableSet.univ_pi hs)
    _ = ∫⁻ x, ENNReal.ofReal (∏ m : Fin M, l (x m))
        ∂Measure.pi (fun m : Fin M => P₀.restrict (s m)) := by
      rw [Measure.restrict_pi_pi]
    _ = ENNReal.ofReal
        (∫ x : Fin M → X, ∏ m : Fin M, l (x m)
          ∂Measure.pi (fun m : Fin M => P₀.restrict (s m))) :=
      (ofReal_integral_eq_lintegral_ofReal
        hprodI (Filter.Eventually.of_forall hprod0)).symm
    _ = ENNReal.ofReal (∏ m : Fin M, ∫ y in s m, l y ∂P₀) := by
      rw [integral_fintype_prod_eq_prod (fun _m : Fin M => l)]
    _ = ∏ m : Fin M, ENNReal.ofReal (∫ y in s m, l y ∂P₀) :=
      hofRealProd Finset.univ
    _ = ∏ m : Fin M, ν (s m) := by
      apply Finset.prod_congr rfl
      intro m _
      exact (hνapply (s m) (hs m)).symm

/-- Normalization, the exact centered second moment, and change of density
for the explicit mixture likelihood. -/
private lemma ingsterMixture_moments {X : Type*} [MeasurableSpace X]
    (P₀ : Measure X) [IsProbabilityMeasure P₀] {K : ℕ} (hK : 1 ≤ K)
    (L : Fin K → X → ℝ) (hLm : ∀ r, Measurable (L r))
    (hL0 : ∀ r x, 0 ≤ L r x) {B : ℝ}
    (hLB : ∀ r x, L r x ≤ B)
    (hL1 : ∀ r, ∫ x, L r x ∂P₀ = 1) {x₀ : ℝ}
    (hcross : ∀ r s, ∫ x, L r x * L s x ∂P₀ =
      if r = s then 1 + x₀ else 1) (M : ℕ) :
    (∫ x, ingsterMixture L M x ∂Measure.pi (fun _ : Fin M => P₀)) = 1 ∧
    (∫ x, (ingsterMixture L M x - 1) ^ 2
      ∂Measure.pi (fun _ : Fin M => P₀)) =
        ((1 + x₀) ^ M - 1) / (K : ℝ) ∧
    ∀ φ : (Fin M → X) → ℝ, Measurable φ →
      (∀ x, φ x ∈ Icc (0 : ℝ) 1) →
      (∫ x, ingsterMixture L M x * (1 - φ x)
        ∂Measure.pi (fun _ : Fin M => P₀)) =
        (∑ r : Fin K, ∫ x, (1 - φ x)
          ∂Measure.pi (fun _ : Fin M =>
            P₀.withDensity (fun y => ENNReal.ofReal (L r y)))) / (K : ℝ) := by
  refine ⟨ingsterMixture_mean P₀ hK L hLm hL0 hLB hL1 M,
    ingsterMixture_secondMoment P₀ hK L hLm hL0 hLB hL1 hcross M, ?_⟩
  intro φ hφm hφrange
  classical
  let Q : Measure (Fin M → X) := Measure.pi (fun _ : Fin M => P₀)
  let A (r : Fin K) (x : Fin M → X) : ℝ := ∏ m : Fin M, L r (x m)
  have hAm (r : Fin K) : Measurable (A r) := by
    have hm (m : Fin M) :
        Measurable (fun x : Fin M → X => L r (x m)) :=
      (hLm r).comp (measurable_pi_apply m)
    dsimp only [A]
    fun_prop
  have hA0 (r : Fin K) (x : Fin M → X) : 0 ≤ A r x :=
    Finset.prod_nonneg fun m _ => hL0 r (x m)
  have hLn (r : Fin K) (x : X) : ‖L r x‖ ≤ |B| := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hL0 r x)]
    exact (hLB r x).trans (le_abs_self B)
  have hAn (r : Fin K) (x : Fin M → X) : ‖A r x‖ ≤ |B| ^ M := by
    change ‖∏ m : Fin M, L r (x m)‖ ≤ |B| ^ M
    rw [norm_prod]
    have hprod_le (s : Finset (Fin M)) :
        (∏ m ∈ s, ‖L r (x m)‖) ≤ ∏ _m ∈ s, |B| := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert m s hm ih =>
          simp only [Finset.prod_insert hm]
          exact mul_le_mul
            (hLn r (x m))
            ih
            (Finset.prod_nonneg fun j _ => norm_nonneg _)
            (abs_nonneg B)
    calc
      _ ≤ ∏ _m : Fin M, |B| := hprod_le Finset.univ
      _ = _ := by simp
  have hψm : Measurable (fun x => 1 - φ x) :=
    measurable_const.sub hφm
  have hψn (x : Fin M → X) : ‖1 - φ x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hφrange x).2)]
    linarith [(hφrange x).1]
  have hAψi (r : Fin K) :
      Integrable (fun x => A r x * (1 - φ x)) Q :=
    integrable_mul_of_uniform_bounds Q (hAm r) hψm
      (show 0 ≤ |B| ^ M by positivity) (hAn r) hψn
  have hsingle (r : Fin K) :
      (∫ x, A r x * (1 - φ x) ∂Q) =
        ∫ x, (1 - φ x) ∂Measure.pi (fun _ : Fin M =>
          P₀.withDensity (fun y => ENNReal.ofReal (L r y))) := by
    symm
    calc
      _ = ∫ x, (1 - φ x)
          ∂Q.withDensity (fun x => ENNReal.ofReal (A r x)) := by
        rw [ingster_product_withDensity P₀ (L r) (hLm r)
          (hL0 r) (hLB r) (hL1 r) M]
      _ = ∫ x, (ENNReal.ofReal (A r x)).toReal • (1 - φ x) ∂Q :=
        integral_withDensity_eq_integral_toReal_smul
          (by fun_prop)
          (Filter.Eventually.of_forall fun _ => by simp)
          (fun x => 1 - φ x)
      _ = ∫ x, A r x * (1 - φ x) ∂Q := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          change (ENNReal.ofReal (A r x)).toReal • (1 - φ x) =
            A r x * (1 - φ x)
          rw [ENNReal.toReal_ofReal (hA0 r x), smul_eq_mul]
  calc
    _ = ∫ x, (∑ r : Fin K, A r x * (1 - φ x)) / (K : ℝ) ∂Q := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change ((∑ r : Fin K, A r x) / (K : ℝ)) * (1 - φ x) =
          (∑ r : Fin K, A r x * (1 - φ x)) / (K : ℝ)
        have hsum :
            (∑ r : Fin K, A r x * (1 - φ x)) =
              (∑ r : Fin K, A r x) * (1 - φ x) := by
          rw [Finset.sum_mul]
        rw [hsum]
        ring
    _ = (∑ r : Fin K, ∫ x, A r x * (1 - φ x) ∂Q) / (K : ℝ) := by
      rw [integral_div, integral_finset_sum _ (fun r _ => hAψi r)]
    _ = _ := by
      simp_rw [hsingle]

private lemma ingster_log_of_power {K M : ℕ} {γ x₀ : ℝ}
    (hx₀ : 0 ≤ x₀)
    (hpower : 1 + 4 * (K : ℝ) * (1 - γ) ^ 2 ≤ (1 + x₀) ^ M) :
    Real.log (1 + 4 * K * (1 - γ) ^ 2) ≤ M * x₀ := by
  have hbase : 0 < 1 + x₀ := by linarith
  have harg : 0 < 1 + 4 * (K : ℝ) * (1 - γ) ^ 2 := by positivity
  calc
    _ ≤ Real.log ((1 + x₀) ^ M) := Real.log_le_log harg hpower
    _ = (M : ℝ) * Real.log (1 + x₀) := by rw [Real.log_pow]
    _ ≤ (M : ℝ) * x₀ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
      have hh := Real.log_le_sub_one_of_pos hbase
      linarith

/-- Le Cam's two-point bound with Ingster's second moment. Densities `L_1, …, L_K` with respect to
`P₀` with `∫ L_r L_s dP₀ = 1` for `r ≠ s` and `= 1 + x` for `r = s`. If some test of `M`
observations has error sum at most `γ < 1` against all of them, then
`log(1 + 4 K (1 - γ)²) ≤ M x`. -/
public theorem ingster_bound {X : Type*} [MeasurableSpace X] (P₀ : Measure X)
    [IsProbabilityMeasure P₀] {K : ℕ} (hK : 1 ≤ K) (L : Fin K → X → ℝ) (hLm : ∀ r, Measurable (L r))
    (hL0 : ∀ r x, 0 ≤ L r x) {B : ℝ} (hLB : ∀ r x, L r x ≤ B) (hL1 : ∀ r, ∫ x, L r x ∂P₀ = 1)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hcross : ∀ r s, ∫ x, L r x * L s x ∂P₀ = if r = s then 1 + x₀ else 1) {γ : ℝ} (hγ : γ < 1)
    (M : ℕ) (hM : Testable {P₀} (range fun r => P₀.withDensity fun x => ENNReal.ofReal (L r x)) γ M) :
    Real.log (1 + 4 * K * (1 - γ) ^ 2) ≤ M * x₀ := by
  classical
  rcases hM with ⟨φ, hφm, hφrange, herr⟩
  rcases ingsterMixture_moments P₀ hK L hLm hL0 hLB hL1 hcross M with
    ⟨hmean, hmoment, hchange⟩
  have hKpos : (0 : ℝ) < K := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  let a : ℝ := ∫ x, φ x ∂Measure.pi (fun _ : Fin M => P₀)
  have heach (r : Fin K) :
      (∫ x, (1 - φ x) ∂Measure.pi (fun _ : Fin M =>
        P₀.withDensity (fun y => ENNReal.ofReal (L r y)))) ≤ γ - a := by
    have hh := herr P₀ (by simp)
      (P₀.withDensity (fun y => ENNReal.ofReal (L r y))) ⟨r, rfl⟩
    dsimp only [a]
    linarith
  have havg :
      (∑ r : Fin K, ∫ x, (1 - φ x)
        ∂Measure.pi (fun _ : Fin M =>
          P₀.withDensity (fun y => ENNReal.ofReal (L r y)))) / (K : ℝ) ≤
        γ - a := by
    apply (div_le_iff₀ hKpos).2
    calc
      (∑ r : Fin K, ∫ x, (1 - φ x)
          ∂Measure.pi (fun _ : Fin M =>
            P₀.withDensity (fun y => ENNReal.ofReal (L r y)))) ≤
          ∑ _r : Fin K, (γ - a) :=
        Finset.sum_le_sum fun r _ => heach r
      _ = (γ - a) * (K : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
  have hmixerr :
      (∫ x, φ x ∂Measure.pi (fun _ : Fin M => P₀)) +
        (∫ x, ingsterMixture L M x * (1 - φ x)
          ∂Measure.pi (fun _ : Fin M => P₀)) ≤ γ := by
    rw [hchange φ hφm hφrange]
    dsimp only [a] at havg
    linarith
  have hvariance := testing_variance_bound
    (Measure.pi (fun _ : Fin M => P₀))
    (ingsterMixture L M) φ
    (ingsterMixture_measurable L hLm M) hφm
    (ingsterMixture_mem_Icc hK L hL0 hLB M)
    hφrange hmean hγ hmixerr
  rw [hmoment] at hvariance
  have hpower :
      1 + 4 * (K : ℝ) * (1 - γ) ^ 2 ≤ (1 + x₀) ^ M := by
    have hmult := (le_div_iff₀ hKpos).mp hvariance
    nlinarith only [hmult]
  exact ingster_log_of_power hx₀ hpower

end ChromatinGCI
