-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Main.Resample
public import ChromatinGCI.Main.CoopSmooth
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Probability.HasLaw
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-! # Theorem 6(1): the bootstrap over whole traces -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction

noncomputable section
namespace ChromatinGCI

variable {N d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]

/-! ## Measurability of counts and statistics

For the Gaussian plug-in statistic, global measurability of `coopGauss` is unnecessary:
the statistic factors through a countable tuple of natural-number-valued counts.
-/

private theorem bootstrap_measurableSet_ballEvent (i j : Fin N) (R : ℝ) :
    MeasurableSet (ballEvent (d := d) i j R) := by
  have hc : Continuous (fun r : Config N d => ‖r i - r j‖) :=
    ((continuous_apply i).sub (continuous_apply j)).norm
  exact (isClosed_le hc continuous_const).measurableSet

private theorem bootstrap_measurableSet_detected (t : Fin 3 → Fin N) :
    MeasurableSet (detected (d := d) t) := by
  have heq : detected (d := d) t =
      ⋂ s : Fin 3, {x : Trace N d | x.2 (t s) = true} := by
    ext x
    simp [detected]
  rw [heq]
  exact MeasurableSet.iInter fun s =>
    (measurableSet_singleton true).preimage
      ((measurable_pi_apply (t s)).comp measurable_snd)

private theorem bootstrap_measurableSet_tripletEvent (R : ℝ)
    (t : Fin 3 → Fin N) (l : Fin 3) :
    MeasurableSet (tripletEvent (d := d) R t l) := by
  fin_cases l
  · simpa [tripletEvent] using
      bootstrap_measurableSet_ballEvent (d := d) (t 0) (t 1) R
  · simpa [tripletEvent] using
      bootstrap_measurableSet_ballEvent (d := d) (t 1) (t 2) R
  · simpa [tripletEvent] using
      bootstrap_measurableSet_ballEvent (d := d) (t 0) (t 2) R

private theorem bootstrap_measurable_count {S : Type*} [MeasurableSpace S]
    {M : ℕ} {A : Set S} (hA : MeasurableSet A) :
    Measurable (fun x : Fin M → S => count x A) := by
  classical
  have hfin : ∀ u : Finset (Fin M),
      Measurable (fun x : Fin M → S => (u.filter fun i => x i ∈ A).card) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
        simpa using
          (measurable_const : Measurable (fun _ : Fin M → S => (0 : ℕ)))
    | @insert i u hi ihu =>
        have hset : MeasurableSet {x : Fin M → S | x i ∈ A} :=
          hA.preimage (measurable_pi_apply i)
        have hnew : Measurable (fun x : Fin M → S =>
            if x i ∈ A then (u.filter fun j => x j ∈ A).card + 1
              else (u.filter fun j => x j ∈ A).card) :=
          Measurable.ite hset (ihu.add measurable_const) ihu
        convert hnew using 1
        funext x
        by_cases hx : x i ∈ A <;>
          simp [Finset.filter_insert, hx, hi]
  exact hfin Finset.univ

private theorem bootstrap_measurable_caseFreq {M : ℕ}
    (t : Fin 3 → Fin N) {A : Set (Config N d)} (hA : MeasurableSet A) :
    Measurable (fun x : Fin M → Trace N d => caseFreq x t A) := by
  have hcast : Measurable (fun n : ℕ => (n : ℝ)) :=
    measurable_of_countable _
  have hn : Measurable (fun x : Fin M → Trace N d =>
      (count x (detected t ∩ Prod.fst ⁻¹' A) : ℝ)) :=
    hcast.comp (bootstrap_measurable_count
      ((bootstrap_measurableSet_detected t).inter
        (hA.preimage measurable_fst)))
  have hd : Measurable (fun x : Fin M → Trace N d =>
      (count x (detected t) : ℝ)) :=
    hcast.comp (bootstrap_measurable_count
      (bootstrap_measurableSet_detected t))
  exact hn.div hd

private theorem bootstrap_measurable_logCoopHat {M : ℕ}
    (R : ℝ) (t : Fin 3 → Fin N) :
    Measurable (fun x : Fin M → Trace N d => logCoopHat R t x) := by
  have hA := bootstrap_measurableSet_tripletEvent (d := d) R t 0
  have hB := bootstrap_measurableSet_tripletEvent (d := d) R t 1
  exact Real.measurable_log.comp
    ((bootstrap_measurable_caseFreq t (hA.inter hB)).div
      ((bootstrap_measurable_caseFreq t hA).mul
        (bootstrap_measurable_caseFreq t hB)))

private theorem bootstrap_measurable_logGaussHat {M : ℕ}
    (R : ℝ) (t : Fin 3 → Fin N) :
    Measurable (fun x : Fin M → Trace N d => logGaussHat R t x) := by
  let D : Set (Trace N d) := detected t
  let A : Fin 3 → Set (Trace N d) :=
    fun l => D ∩ Prod.fst ⁻¹' tripletEvent R t l
  have hD : MeasurableSet D := bootstrap_measurableSet_detected t
  have hA (l : Fin 3) : MeasurableSet (A l) :=
    hD.inter
      ((bootstrap_measurableSet_tripletEvent R t l).preimage measurable_fst)
  let H : (ℕ × ℕ × ℕ × ℕ) → ℝ := fun p =>
    Real.log (coopGauss d
      ((p.1 : ℝ) / (p.2.2.2 : ℝ))
      ((p.2.1 : ℝ) / (p.2.2.2 : ℝ))
      ((p.2.2.1 : ℝ) / (p.2.2.2 : ℝ)))
  have h0 : Measurable (fun x : Fin M → Trace N d => count x (A 0)) :=
    bootstrap_measurable_count (hA 0)
  have h1 : Measurable (fun x : Fin M → Trace N d => count x (A 1)) :=
    bootstrap_measurable_count (hA 1)
  have h2 : Measurable (fun x : Fin M → Trace N d => count x (A 2)) :=
    bootstrap_measurable_count (hA 2)
  have hden : Measurable (fun x : Fin M → Trace N d => count x D) :=
    bootstrap_measurable_count hD
  have hcounts : Measurable (fun x : Fin M → Trace N d =>
      (count x (A 0), count x (A 1), count x (A 2), count x D)) := by
    fun_prop
  have hH : Measurable H := measurable_of_countable H
  simpa only [Function.comp_def, H, A, D, logGaussHat, caseFreq] using
    hH.comp hcounts

private theorem bootstrap_measurable_jointStat_coord
    {ι : Type*} [Fintype ι] {M : ℕ}
    (R : ℝ) (t : ι → Fin 3 → Fin N) (s : ι × Bool) :
    Measurable (fun x : Fin M → Trace N d => jointStat R t x s) := by
  have hC := bootstrap_measurable_logCoopHat (d := d) (M := M) R (t s.1)
  have hG := bootstrap_measurable_logGaussHat (d := d) (M := M) R (t s.1)
  change Measurable (fun x : Fin M → Trace N d =>
    logCoopHat R (t s.1) x - if s.2 then logGaussHat R (t s.1) x else 0)
  cases h : s.2
  · simpa [h] using hC
  · simp only [h, ↓reduceIte]
    exact hC.sub hG

private theorem bootstrap_measurable_jointStat
    {ι : Type*} [Fintype ι] {M : ℕ}
    (R : ℝ) (t : ι → Fin 3 → Fin N) :
    Measurable (fun x : Fin M → Trace N d => jointStat R t x) := by
  classical
  let L : (ι × Bool → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (ι × Bool) :=
    { toFun := WithLp.toLp 2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hL : Continuous L := L.continuous_of_finiteDimensional
  have hcoords : Measurable (fun x : Fin M → Trace N d =>
      fun s : ι × Bool => jointStat R t x s) :=
    measurable_pi_lambda fun s =>
      bootstrap_measurable_jointStat_coord R t s
  exact hL.measurable.comp hcoords

/-! ## Bootstrap compatibility with an observation encoding -/

private theorem bootstrap_bootLaw_factor {A B E : Type*}
    [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] {M : ℕ}
    (F : A → B) (T : (Fin M → A) → E) (S : (Fin M → B) → E)
    (hTS : ∀ x, T x = S (F ∘ x)) (x : Fin M → A) :
    bootLaw T x = bootLaw S (F ∘ x) := by
  have hT : T = fun z => S (F ∘ z) := funext hTS
  rw [hT]
  rfl

/-! ## The five-coordinate observation vector -/

private def bootstrap_encodingEvent {ι : Type*}
    (R : ℝ) (t : ι → Fin 3 → Fin N) (k : ι × Fin 5) :
    Set (Trace N d) :=
  ![detected (t k.1),
    detected (t k.1) ∩ Prod.fst ⁻¹' tripletEvent R (t k.1) 0,
    detected (t k.1) ∩ Prod.fst ⁻¹' tripletEvent R (t k.1) 1,
    detected (t k.1) ∩
      Prod.fst ⁻¹' (tripletEvent R (t k.1) 0 ∩ tripletEvent R (t k.1) 1),
    detected (t k.1) ∩ Prod.fst ⁻¹' tripletEvent R (t k.1) 2] k.2

private theorem bootstrap_measurableSet_encodingEvent {ι : Type*}
    (R : ℝ) (t : ι → Fin 3 → Fin N) (k : ι × Fin 5) :
    MeasurableSet (bootstrap_encodingEvent (d := d) R t k) := by
  rcases k with ⟨s, l⟩
  have hD := bootstrap_measurableSet_detected (d := d) (t s)
  have hA := bootstrap_measurableSet_tripletEvent (d := d) R (t s) 0
  have hB := bootstrap_measurableSet_tripletEvent (d := d) R (t s) 1
  have hC := bootstrap_measurableSet_tripletEvent (d := d) R (t s) 2
  fin_cases l
  · simpa [bootstrap_encodingEvent] using hD
  · simpa [bootstrap_encodingEvent] using
      hD.inter (hA.preimage measurable_fst)
  · simpa [bootstrap_encodingEvent] using
      hD.inter (hB.preimage measurable_fst)
  · simpa [bootstrap_encodingEvent] using
      hD.inter ((hA.inter hB).preimage measurable_fst)
  · simpa [bootstrap_encodingEvent] using
      hD.inter (hC.preimage measurable_fst)

private def bootstrap_observation {ι : Type*} [Fintype ι]
    (R : ℝ) (t : ι → Fin 3 → Fin N) (x : Trace N d) :
    EuclideanSpace ℝ (ι × Fin 5) := by
  classical
  exact WithLp.toLp 2 fun k =>
    if x ∈ bootstrap_encodingEvent R t k then 1 else 0

private theorem bootstrap_measurable_observation {ι : Type*} [Fintype ι]
    (R : ℝ) (t : ι → Fin 3 → Fin N) :
    Measurable (bootstrap_observation (d := d) R t) := by
  classical
  let L : (ι × Fin 5 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (ι × Fin 5) :=
    { toFun := WithLp.toLp 2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hL : Continuous L := L.continuous_of_finiteDimensional
  have hcoords : Measurable (fun x : Trace N d =>
      fun k : ι × Fin 5 =>
        if x ∈ bootstrap_encodingEvent R t k then (1 : ℝ) else 0) :=
    measurable_pi_lambda fun k =>
      Measurable.ite (bootstrap_measurableSet_encodingEvent R t k)
        measurable_const measurable_const
  exact hL.measurable.comp hcoords

private theorem bootstrap_observation_bounded {ι : Type*} [Fintype ι]
    (R : ℝ) (t : ι → Fin 3 → Fin N) :
    ∃ C : ℝ, ∀ x : Trace N d, ‖bootstrap_observation R t x‖ ≤ C := by
  classical
  let G : (ι × Fin 5 → Bool) → EuclideanSpace ℝ (ι × Fin 5) :=
    fun q => WithLp.toLp 2 fun k => if q k then 1 else 0
  let b : Trace N d → (ι × Fin 5 → Bool) :=
    fun x k => decide (x ∈ bootstrap_encodingEvent R t k)
  have hrepr (x : Trace N d) :
      bootstrap_observation R t x = G (b x) := by
    simp [bootstrap_observation, G, b]
  refine ⟨∑ q : ι × Fin 5 → Bool, ‖G q‖, ?_⟩
  intro x
  rw [hrepr x]
  exact Finset.single_le_sum
    (fun q _ => norm_nonneg (G q)) (Finset.mem_univ (b x))

/-! ## Exact finite-sample algebra, including the empty sample -/

open Classical in
private theorem bootstrap_count_eq_sum {S : Type*} {M : ℕ}
    (x : Fin M → S) (A : Set S) :
    (count x A : ℝ) =
      ∑ m : Fin M, if x m ∈ A then (1 : ℝ) else 0 := by
  classical
  calc
    (count x A : ℝ) =
        ∑ m ∈ (Finset.univ.filter fun m : Fin M => x m ∈ A), (1 : ℝ) := by
      simp only [count, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ m : Fin M, if x m ∈ A then (1 : ℝ) else 0 := by
      rw [Finset.sum_filter]

private theorem bootstrap_sum_apply {κ J : Type*} [Fintype κ]
    (u : Finset J) (v : J → EuclideanSpace ℝ κ) (k : κ) :
    (∑ j ∈ u, v j) k = ∑ j ∈ u, v j k := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert j u hj ihu =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      change v j k + (∑ a ∈ u, v a) k = v j k + ∑ a ∈ u, v a k
      rw [ihu]

private theorem bootstrap_observation_sampleMean_coord
    {ι : Type*} [Fintype ι] {M : ℕ}
    (R : ℝ) (t : ι → Fin 3 → Fin N)
    (x : Fin M → Trace N d) (k : ι × Fin 5) :
    sampleMean (bootstrap_observation R t ∘ x) k =
      (count x (bootstrap_encodingEvent R t k) : ℝ) / (M : ℝ) := by
  classical
  change (M : ℝ)⁻¹ *
    ((∑ m : Fin M, bootstrap_observation R t (x m)) k) = _
  rw [bootstrap_sum_apply]
  change (M : ℝ)⁻¹ *
    (∑ m : Fin M,
      if x m ∈ bootstrap_encodingEvent R t k then (1 : ℝ) else 0) = _
  rw [← bootstrap_count_eq_sum x (bootstrap_encodingEvent R t k)]
  simp only [div_eq_mul_inv, mul_comm]

private theorem bootstrap_normalized_ratio (a b c : ℝ) (hc : c ≠ 0) :
    (a / c) / (b / c) = a / b := by
  by_cases hb : b = 0
  · simp [hb]
  · field_simp [hc, hb] <;> ring

private theorem bootstrap_observation_sampleMean_ratio
    {ι : Type*} [Fintype ι] {M : ℕ}
    (R : ℝ) (t : ι → Fin 3 → Fin N)
    (x : Fin M → Trace N d) (s : ι) (l : Fin 5) :
    sampleMean (bootstrap_observation R t ∘ x) (s, l) /
        sampleMean (bootstrap_observation R t ∘ x) (s, 0) =
      (count x (bootstrap_encodingEvent R t (s, l)) : ℝ) /
        (count x (detected (t s)) : ℝ) := by
  rw [bootstrap_observation_sampleMean_coord,
    bootstrap_observation_sampleMean_coord]
  change
    (((count x (bootstrap_encodingEvent R t (s, l)) : ℝ) / (M : ℝ)) /
      ((count x (detected (t s)) : ℝ) / (M : ℝ))) =
    (count x (bootstrap_encodingEvent R t (s, l)) : ℝ) /
      (count x (detected (t s)) : ℝ)
  by_cases hM : M = 0
  · subst M
    simp [count]
  · exact bootstrap_normalized_ratio _ _ _ (Nat.cast_ne_zero.mpr hM)

private def bootstrap_encodingStatistic {ι : Type*} [Fintype ι]
    (d : ℕ) (y : EuclideanSpace ℝ (ι × Fin 5)) :
    EuclideanSpace ℝ (ι × Bool) :=
  WithLp.toLp 2 fun s =>
    Real.log ((y (s.1, 3) / y (s.1, 0)) /
      ((y (s.1, 1) / y (s.1, 0)) * (y (s.1, 2) / y (s.1, 0)))) -
    if s.2 then
      Real.log (coopGauss d
        (y (s.1, 1) / y (s.1, 0))
        (y (s.1, 2) / y (s.1, 0))
        (y (s.1, 4) / y (s.1, 0)))
    else 0

private theorem bootstrap_jointStat_eq_encodingStatistic
    {ι : Type*} [Fintype ι] {M : ℕ}
    (R : ℝ) (t : ι → Fin 3 → Fin N) (x : Fin M → Trace N d) :
    jointStat R t x =
      bootstrap_encodingStatistic d (sampleMean (bootstrap_observation R t ∘ x)) := by
  unfold jointStat bootstrap_encodingStatistic
  apply congrArg (WithLp.toLp 2)
  funext s
  simp only [bootstrap_observation_sampleMean_ratio]
  rfl

/-! ## Expectations under independent detection -/

private theorem bootstrap_observation_mean_ratios
    {ι : Type*} [Fintype ι]
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin N → Bool)) [IsProbabilityMeasure ν]
    (Z : Ω → Trace N d) (hZ : Measurable Z) (hlaw : Pr.map Z = μ.prod ν)
    (R : ℝ) (t : ι → Fin 3 → Fin N)
    (hdet : ∀ s, 0 < ν.real {o | ∀ l, o (t s l) = true}) :
    let y₀ := ∫ ω, bootstrap_observation R t (Z ω) ∂Pr
    ∀ s,
      0 < y₀ (s, 0) ∧
      y₀ (s, 1) / y₀ (s, 0) = pairProb μ (t s 0) (t s 1) R ∧
      y₀ (s, 2) / y₀ (s, 0) = pairProb μ (t s 1) (t s 2) R ∧
      y₀ (s, 3) / y₀ (s, 0) = wedgeProb μ (t s 0) (t s 1) (t s 2) R R ∧
      y₀ (s, 4) / y₀ (s, 0) = pairProb μ (t s 0) (t s 2) R := by
  classical
  let y₀ : EuclideanSpace ℝ (ι × Fin 5) :=
    ∫ ω, bootstrap_observation R t (Z ω) ∂Pr
  let D : ι → Set (Fin N → Bool) :=
    fun s => {o | ∀ l, o (t s l) = true}
  change ∀ s,
    0 < y₀ (s, 0) ∧
    y₀ (s, 1) / y₀ (s, 0) = pairProb μ (t s 0) (t s 1) R ∧
    y₀ (s, 2) / y₀ (s, 0) = pairProb μ (t s 1) (t s 2) R ∧
    y₀ (s, 3) / y₀ (s, 0) = wedgeProb μ (t s 0) (t s 1) (t s 2) R R ∧
    y₀ (s, 4) / y₀ (s, 0) = pairProb μ (t s 0) (t s 2) R
  obtain ⟨C, hC⟩ := bootstrap_observation_bounded (d := d) R t
  have hFi : Integrable (fun ω => bootstrap_observation R t (Z ω)) Pr :=
    Integrable.of_bound
      ((bootstrap_measurable_observation R t).comp hZ).aestronglyMeasurable C
      (Eventually.of_forall fun ω => hC (Z ω))
  have hc (k : ι × Fin 5) :
      y₀ k = (μ.prod ν).real (bootstrap_encodingEvent R t k) := by
    have hE := bootstrap_measurableSet_encodingEvent (d := d) R t k
    have hpre : MeasurableSet (Z ⁻¹' bootstrap_encodingEvent R t k) :=
      hE.preimage hZ
    have hscalar :
        (fun ω => bootstrap_observation R t (Z ω) k) =
          (Z ⁻¹' bootstrap_encodingEvent R t k).indicator
            (fun _ => (1 : ℝ)) := by
      funext ω
      by_cases h : Z ω ∈ bootstrap_encodingEvent R t k <;>
        simp [bootstrap_observation, Set.indicator_apply, h]
    calc
      y₀ k = ∫ ω, bootstrap_observation R t (Z ω) k ∂Pr := by
        exact ((PiLp.proj (𝕜 := ℝ) 2
          (fun _ : ι × Fin 5 => ℝ) k).integral_comp_comm hFi).symm
      _ = Pr.real (Z ⁻¹' bootstrap_encodingEvent R t k) := by
        rw [hscalar]
        simpa only [smul_eq_mul, mul_one] using
          (integral_indicator_const (μ := Pr) (1 : ℝ) hpre)
      _ = (Pr.map Z).real (bootstrap_encodingEvent R t k) := by
        exact (congrArg ENNReal.toReal (Measure.map_apply hZ hE)).symm
      _ = (μ.prod ν).real (bootstrap_encodingEvent R t k) := by
        rw [hlaw]
  have hprod (s : ι) (A : Set (Config N d)) :
      (μ.prod ν).real (detected (t s) ∩ Prod.fst ⁻¹' A) =
        μ.real A * ν.real (D s) := by
    have hset :
        detected (t s) ∩ Prod.fst ⁻¹' A = A ×ˢ D s := by
      ext x
      change ((∀ l, x.2 (t s l) = true) ∧ x.1 ∈ A) ↔
        (x.1 ∈ A ∧ ∀ l, x.2 (t s l) = true)
      exact and_comm
    rw [hset, measureReal_prod_prod]
  have h0 (s : ι) : y₀ (s, 0) = ν.real (D s) := by
    rw [hc]
    have hset :
        bootstrap_encodingEvent (d := d) R t (s, 0) =
          (univ : Set (Config N d)) ×ˢ D s := by
      ext x
      simp [bootstrap_encodingEvent, detected, D]
    rw [hset, measureReal_prod_prod]
    simp
  have h1 (s : ι) :
      y₀ (s, 1) = pairProb μ (t s 0) (t s 1) R * ν.real (D s) := by
    rw [hc]
    change (μ.prod ν).real
      (detected (t s) ∩ Prod.fst ⁻¹' ballEvent (t s 0) (t s 1) R) = _
    exact hprod s _
  have h2 (s : ι) :
      y₀ (s, 2) = pairProb μ (t s 1) (t s 2) R * ν.real (D s) := by
    rw [hc]
    change (μ.prod ν).real
      (detected (t s) ∩ Prod.fst ⁻¹' ballEvent (t s 1) (t s 2) R) = _
    exact hprod s _
  have h3 (s : ι) :
      y₀ (s, 3) =
        wedgeProb μ (t s 0) (t s 1) (t s 2) R R * ν.real (D s) := by
    rw [hc]
    change (μ.prod ν).real
      (detected (t s) ∩ Prod.fst ⁻¹'
        (ballEvent (t s 0) (t s 1) R ∩ ballEvent (t s 1) (t s 2) R)) = _
    exact hprod s _
  have h4 (s : ι) :
      y₀ (s, 4) = pairProb μ (t s 0) (t s 2) R * ν.real (D s) := by
    rw [hc]
    change (μ.prod ν).real
      (detected (t s) ∩ Prod.fst ⁻¹' ballEvent (t s 0) (t s 2) R) = _
    exact hprod s _
  intro s
  have hπ : ν.real (D s) ≠ 0 := ne_of_gt (hdet s)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]
    exact hdet s
  · rw [h1, h0]
    exact mul_div_cancel_right₀ _ hπ
  · rw [h2, h0]
    exact mul_div_cancel_right₀ _ hπ
  · rw [h3, h0]
    exact mul_div_cancel_right₀ _ hπ
  · rw [h4, h0]
    exact mul_div_cancel_right₀ _ hπ

/-! ## Strict differentiability and the population center -/

/-- Obtain strict differentiability of a scalar quotient by composing with the
smooth division map on `ℝ × ℝ`. -/
private theorem bootstrap_strictDiff_div
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasStrictFDerivAt f f' x) (hg : HasStrictFDerivAt g g' x)
    (hne : g x ≠ 0) :
    ∃ L : E →L[ℝ] ℝ,
      HasStrictFDerivAt (fun z => f z / g z) L x := by
  have hdiv : ContDiffAt ℝ 1
      (fun v : ℝ × ℝ => v.1 / v.2) (f x, g x) :=
    contDiffAt_fst.div contDiffAt_snd hne
  have hd := hdiv.hasStrictFDerivAt (by simp)
  have hp := hf.prodMk hg
  have hcomp := hd.comp x hp
  exact ⟨_, hcomp⟩

private theorem bootstrap_encoding_strictDiff_and_center
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hd : 1 ≤ d)
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin N → Bool)) [IsProbabilityMeasure ν]
    (Z : Ω → Trace N d) (hZ : Measurable Z) (hlaw : Pr.map Z = μ.prod ν)
    (R : ℝ) (t : ι → Fin 3 → Fin N)
    (hdet : ∀ s, 0 < ν.real {o | ∀ l, o (t s l) = true})
    (hP : ∀ s, pairProb μ (t s 0) (t s 1) R ∈ Ioo (0 : ℝ) 1 ∧
      pairProb μ (t s 1) (t s 2) R ∈ Ioo (0 : ℝ) 1 ∧
      pairProb μ (t s 0) (t s 2) R ∈ Ioo (0 : ℝ) 1)
    (hPw : ∀ s, 0 < wedgeProb μ (t s 0) (t s 1) (t s 2) R R)
    (hρ : ∀ s, |pairRho d (pairProb μ (t s 0) (t s 1) R)
      (pairProb μ (t s 1) (t s 2) R)
      (pairProb μ (t s 0) (t s 2) R)| < 1) :
    ∃ g' : EuclideanSpace ℝ (ι × Fin 5) →L[ℝ] EuclideanSpace ℝ (ι × Bool),
      HasStrictFDerivAt (bootstrap_encodingStatistic d) g'
        (∫ ω, bootstrap_observation R t (Z ω) ∂Pr) ∧
      bootstrap_encodingStatistic d (∫ ω, bootstrap_observation R t (Z ω) ∂Pr) =
        (WithLp.toLp 2 fun s : ι × Bool =>
          Real.log (coop μ (t s.1 0) (t s.1 1) (t s.1 2) R R) -
            if s.2 then Real.log (coopGauss d
              (pairProb μ (t s.1 0) (t s.1 1) R)
              (pairProb μ (t s.1 1) (t s.1 2) R)
              (pairProb μ (t s.1 0) (t s.1 2) R)) else 0) := by
  classical
  let y₀ : EuclideanSpace ℝ (ι × Fin 5) :=
    ∫ ω, bootstrap_observation R t (Z ω) ∂Pr
  have hm : ∀ s,
      0 < y₀ (s, 0) ∧
      y₀ (s, 1) / y₀ (s, 0) = pairProb μ (t s 0) (t s 1) R ∧
      y₀ (s, 2) / y₀ (s, 0) = pairProb μ (t s 1) (t s 2) R ∧
      y₀ (s, 3) / y₀ (s, 0) = wedgeProb μ (t s 0) (t s 1) (t s 2) R R ∧
      y₀ (s, 4) / y₀ (s, 0) = pairProb μ (t s 0) (t s 2) R :=
    bootstrap_observation_mean_ratios μ ν Z hZ hlaw R t hdet
  have hr (s : ι) (l : Fin 5) :
      ∃ L : EuclideanSpace ℝ (ι × Fin 5) →L[ℝ] ℝ,
        HasStrictFDerivAt
          (fun y : EuclideanSpace ℝ (ι × Fin 5) => y (s, l) / y (s, 0))
          L y₀ := by
    exact bootstrap_strictDiff_div
      (PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 y₀ (s, l))
      (PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 y₀ (s, 0))
      (ne_of_gt (hm s).1)
  have hcoord (s : ι × Bool) :
      ∃ L : EuclideanSpace ℝ (ι × Fin 5) →L[ℝ] ℝ,
        HasStrictFDerivAt
          (fun y : EuclideanSpace ℝ (ι × Fin 5) =>
            bootstrap_encodingStatistic d y s) L y₀ := by
    obtain ⟨L1, h1⟩ := hr s.1 1
    obtain ⟨L2, h2⟩ := hr s.1 2
    obtain ⟨L3, h3⟩ := hr s.1 3
    obtain ⟨L4, h4⟩ := hr s.1 4
    let c : EuclideanSpace ℝ (ι × Fin 5) → ℝ := fun y =>
      Real.log ((y (s.1, 3) / y (s.1, 0)) /
        ((y (s.1, 1) / y (s.1, 0)) * (y (s.1, 2) / y (s.1, 0))))
    let a : EuclideanSpace ℝ (ι × Fin 5) → ℝ := fun y =>
      Real.log (coopGauss d
        (y (s.1, 1) / y (s.1, 0))
        (y (s.1, 2) / y (s.1, 0))
        (y (s.1, 4) / y (s.1, 0)))
    have hn12 :
        (y₀ (s.1, 1) / y₀ (s.1, 0)) *
          (y₀ (s.1, 2) / y₀ (s.1, 0)) ≠ 0 := by
      rw [(hm s.1).2.1, (hm s.1).2.2.1]
      exact mul_ne_zero
        (ne_of_gt (hP s.1).1.1) (ne_of_gt (hP s.1).2.1.1)
    have hnQ :
        (y₀ (s.1, 3) / y₀ (s.1, 0)) /
          ((y₀ (s.1, 1) / y₀ (s.1, 0)) *
            (y₀ (s.1, 2) / y₀ (s.1, 0))) ≠ 0 := by
      rw [(hm s.1).2.2.2.1, (hm s.1).2.1, (hm s.1).2.2.1]
      exact div_ne_zero (ne_of_gt (hPw s.1))
        (mul_ne_zero
          (ne_of_gt (hP s.1).1.1) (ne_of_gt (hP s.1).2.1.1))
    obtain ⟨Lq, hq⟩ := bootstrap_strictDiff_div h3 (h1.mul h2) hn12
    have hlog : ContDiffAt ℝ 1 Real.log
        ((y₀ (s.1, 3) / y₀ (s.1, 0)) /
          ((y₀ (s.1, 1) / y₀ (s.1, 0)) *
            (y₀ (s.1, 2) / y₀ (s.1, 0)))) :=
      Real.contDiffAt_log.mpr hnQ
    have hcl := (hlog.hasStrictFDerivAt (by simp)).comp y₀ hq
    obtain ⟨Lc, hc⟩ :
        ∃ L : EuclideanSpace ℝ (ι × Fin 5) →L[ℝ] ℝ,
          HasStrictFDerivAt c L y₀ :=
      ⟨_, hcl⟩
    cases hb : s.2 with
    | false =>
        refine ⟨Lc, ?_⟩
        change HasStrictFDerivAt
          (fun y => c y - if s.2 then a y else 0) Lc y₀
        simpa [hb] using hc
    | true =>
        obtain ⟨_hpos, LG, hG⟩ :=
          log_coopGauss_strictDiff hd
            (hP s.1).1 (hP s.1).2.1 (hP s.1).2.2 (hρ s.1)
        have hG₀ :
            HasStrictFDerivAt
              (fun v : ℝ × ℝ × ℝ =>
                Real.log (coopGauss d v.1 v.2.1 v.2.2))
              LG
              (y₀ (s.1, 1) / y₀ (s.1, 0),
                y₀ (s.1, 2) / y₀ (s.1, 0),
                y₀ (s.1, 4) / y₀ (s.1, 0)) := by
          rw [(hm s.1).2.1, (hm s.1).2.2.1, (hm s.1).2.2.2.2]
          exact hG
        have htuple := h1.prodMk (h2.prodMk h4)
        have hacomp := hG₀.comp y₀ htuple
        obtain ⟨La, ha⟩ :
            ∃ L : EuclideanSpace ℝ (ι × Fin 5) →L[ℝ] ℝ,
              HasStrictFDerivAt a L y₀ :=
          ⟨_, hacomp⟩
        refine ⟨Lc - La, ?_⟩
        change HasStrictFDerivAt
          (fun y => c y - if s.2 then a y else 0) (Lc - La) y₀
        simp only [hb, ↓reduceIte]
        exact hc.sub ha
  choose L hL using hcoord
  have hpi :
      HasStrictFDerivAt
        (fun y : EuclideanSpace ℝ (ι × Fin 5) =>
          fun s : ι × Bool => bootstrap_encodingStatistic d y s)
        (ContinuousLinearMap.pi L) y₀ :=
    hasStrictFDerivAt_pi.mpr hL
  have hout :=
    (PiLp.hasStrictFDerivAt_toLp (𝕜 := ℝ) 2
      (fun s : ι × Bool => bootstrap_encodingStatistic d y₀ s)).comp y₀ hpi
  have hcenter :
      bootstrap_encodingStatistic d y₀ =
        (WithLp.toLp 2 fun s : ι × Bool =>
          Real.log (coop μ (t s.1 0) (t s.1 1) (t s.1 2) R R) -
            if s.2 then Real.log (coopGauss d
              (pairProb μ (t s.1 0) (t s.1 1) R)
              (pairProb μ (t s.1 1) (t s.1 2) R)
              (pairProb μ (t s.1 0) (t s.1 2) R)) else 0) := by
    unfold bootstrap_encodingStatistic
    apply congrArg (WithLp.toLp 2)
    funext s
    rw [(hm s.1).2.1, (hm s.1).2.2.1,
      (hm s.1).2.2.2.1, (hm s.1).2.2.2.2]
    rfl
  exact ⟨_, hout, hcenter⟩

private theorem bootstrap_smooth_encoding
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hd : 1 ≤ d)
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin N → Bool)) [IsProbabilityMeasure ν]
    (Z : Ω → Trace N d) (hZ : Measurable Z) (hlaw : Pr.map Z = μ.prod ν)
    (R : ℝ) (t : ι → Fin 3 → Fin N)
    (hdet : ∀ s, 0 < ν.real {o | ∀ l, o (t s l) = true})
    (hP : ∀ s, pairProb μ (t s 0) (t s 1) R ∈ Ioo (0 : ℝ) 1 ∧
      pairProb μ (t s 1) (t s 2) R ∈ Ioo (0 : ℝ) 1 ∧
      pairProb μ (t s 0) (t s 2) R ∈ Ioo (0 : ℝ) 1)
    (hPw : ∀ s, 0 < wedgeProb μ (t s 0) (t s 1) (t s 2) R R)
    (hρ : ∀ s, |pairRho d (pairProb μ (t s 0) (t s 1) R)
      (pairProb μ (t s 1) (t s 2) R)
      (pairProb μ (t s 0) (t s 2) R)| < 1) :
    ∃ (F : Trace N d → EuclideanSpace ℝ (ι × Fin 5))
      (g : EuclideanSpace ℝ (ι × Fin 5) → EuclideanSpace ℝ (ι × Bool))
      (g' : EuclideanSpace ℝ (ι × Fin 5) →L[ℝ] EuclideanSpace ℝ (ι × Bool))
      (C : ℝ),
      Measurable F ∧
      (∀ x, ‖F x‖ ≤ C) ∧
      HasStrictFDerivAt g g' (∫ ω, F (Z ω) ∂Pr) ∧
      g (∫ ω, F (Z ω) ∂Pr) =
        (WithLp.toLp 2 fun s : ι × Bool =>
          Real.log (coop μ (t s.1 0) (t s.1 1) (t s.1 2) R R) -
            if s.2 then Real.log (coopGauss d
              (pairProb μ (t s.1 0) (t s.1 1) R)
              (pairProb μ (t s.1 1) (t s.1 2) R)
              (pairProb μ (t s.1 0) (t s.1 2) R)) else 0) ∧
      (∀ (M : ℕ) (x : Fin M → Trace N d),
        jointStat R t x = g (sampleMean (F ∘ x))) := by
  obtain ⟨C, hbound⟩ := bootstrap_observation_bounded (d := d) R t
  obtain ⟨g', hg, hcenter⟩ :=
    bootstrap_encoding_strictDiff_and_center hd μ ν Z hZ hlaw
      R t hdet hP hPw hρ
  refine ⟨bootstrap_observation R t, bootstrap_encodingStatistic d,
    g', C, bootstrap_measurable_observation R t, hbound, hg, hcenter, ?_⟩
  intro M x
  exact bootstrap_jointStat_eq_encodingStatistic R t x

/-- **Theorem 6(1), the bootstrap.** For every finite family of triplets, each detected with
positive probability, with pair probabilities in `(0,1)`, `P_{j;ik} > 0` and `|ρ| < 1`, the vector
of all `(log 𝒬̂, log 𝒬̂ - log 𝒬^{Gauss}(P̂))` has a joint centered Gaussian limit law, and for almost
every sample the bootstrap over whole traces, detection flags included, converges to the same law. -/
public theorem triplet_bootstrap_proof {ι : Type*} [Fintype ι] [DecidableEq ι] (hd : 1 ≤ d)
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ] (ν : Measure (Fin N → Bool))
    [IsProbabilityMeasure ν] (X : ℕ → Ω → Trace N d) (hXm : ∀ m, Measurable (X m))
    (hind : iIndepFun X Pr) (hlaw : ∀ m, Pr.map (X m) = μ.prod ν) (R : ℝ)
    (t : ι → Fin 3 → Fin N) (hdet : ∀ s, 0 < ν.real {o | ∀ l, o (t s l) = true})
    (hP : ∀ s, pairProb μ (t s 0) (t s 1) R ∈ Ioo (0 : ℝ) 1 ∧
      pairProb μ (t s 1) (t s 2) R ∈ Ioo (0 : ℝ) 1 ∧ pairProb μ (t s 0) (t s 2) R ∈ Ioo (0 : ℝ) 1)
    (hPw : ∀ s, 0 < wedgeProb μ (t s 0) (t s 1) (t s 2) R R)
    (hρ : ∀ s, |pairRho d (pairProb μ (t s 0) (t s 1) R) (pairProb μ (t s 1) (t s 2) R)
      (pairProb μ (t s 0) (t s 2) R)| < 1) :
    ∃ Sig : Matrix (ι × Bool) (ι × Bool) ℝ, Sig.PosSemidef ∧
      TendstoInDistribution (fun (M : ℕ) ω => √(M : ℝ) •
          (jointStat R t (fun m : Fin M => X m ω) - WithLp.toLp 2 fun s : ι × Bool =>
            Real.log (coop μ (t s.1 0) (t s.1 1) (t s.1 2) R R) -
              if s.2 then Real.log (coopGauss d (pairProb μ (t s.1 0) (t s.1 1) R)
                (pairProb μ (t s.1 1) (t s.1 2) R) (pairProb μ (t s.1 0) (t s.1 2) R)) else 0))
        atTop id (fun _ => Pr) (multivariateGaussian 0 Sig) ∧
      ∀ᵐ ω ∂Pr, ∀ f : EuclideanSpace ℝ (ι × Bool) →ᵇ ℝ,
        Tendsto (fun M : ℕ => ∫ y, f y ∂bootLaw (jointStat R t) fun m : Fin M => X m ω)
          atTop (𝓝 (∫ y, f y ∂multivariateGaussian 0 Sig)) := by
  classical
  obtain ⟨F, g, g', C, hF, hbound, hg, hcenter, hstat⟩ :=
    bootstrap_smooth_encoding hd μ ν (X 0) (hXm 0) (hlaw 0)
      R t hdet hP hPw hρ
  have hidentX (m : ℕ) : IdentDistrib (X m) (X 0) Pr Pr :=
    ⟨(hXm m).aemeasurable, (hXm 0).aemeasurable,
      (hlaw m).trans (hlaw 0).symm⟩
  have hgm (M : ℕ) :
      AEMeasurable
        (fun ω => g (sampleMean fun m : Fin M => (F ∘ X m) ω)) Pr := by
    have hx : Measurable (fun ω => fun m : Fin M => X m ω) :=
      measurable_pi_lambda fun m : Fin M => hXm m
    have hj := (bootstrap_measurable_jointStat (M := M) R t).comp hx
    simpa only [hstat, Function.comp_def] using hj.aemeasurable
  obtain ⟨Sig, hSig, _hcov, hlim, hboot⟩ :=
    delta_and_bootstrap (fun m => F ∘ X m)
      (fun m => hF.comp (hXm m))
      (hind.comp (fun _ => F) (fun _ => hF))
      (fun m => (hidentX m).comp hF)
      (fun m ω => hbound (X m ω)) g g' hg hgm
  refine ⟨Sig, hSig, ?_, ?_⟩
  · simpa only [hstat, Function.comp_def, hcenter] using hlim
  · filter_upwards [hboot] with ω hω
    intro f
    have hbootEq (M : ℕ) :
        bootLaw (jointStat R t) (fun m : Fin M => X m ω) =
          bootLaw
            (fun y : Fin M → EuclideanSpace ℝ (ι × Fin 5) =>
              g (sampleMean y))
            (fun m : Fin M => F (X m ω)) := by
      exact bootstrap_bootLaw_factor F (jointStat R t)
        (fun y => g (sampleMean y)) (hstat M) (fun m => X m ω)
    simpa only [hbootEq, Function.comp_def] using hω f

end ChromatinGCI
