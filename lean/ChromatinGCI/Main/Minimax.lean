-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Main.MinimaxUpper
public import ChromatinGCI.Main.MinimaxLower
public import ChromatinGCI.Proofs.Thm6Algebra
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Theorem 6(2): the minimax sample counts -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction

noncomputable section
namespace ChromatinGCI

/-- `log(1 + s x) ≥ s log(1 + x)` for `s ∈ [0, 1]`, `x ≥ 0`. -/
theorem log_one_add_mul {s x : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx : 0 ≤ x) :
    s * Real.log (1 + x) ≤ Real.log (1 + s * x) := by
  have h := _root_.rpow_one_add_le_one_add_mul_self (s := x) (by linarith) hs0 hs1
  rw [← Real.log_rpow (by linarith)]
  exact Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) h

/-- The logarithm of the lower bound dominates `log K`. -/
theorem log_lower {u : ℝ} (hu : 0 < u) {K : ℕ} (hK : 2 ≤ K) :
    min 1 (4 * u) / 2 * Real.log K ≤ Real.log (1 + K * u) := by
  have h1 := (thm6_2_log_proof K hK).1
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hm0 : 0 ≤ min 1 (4 * u) := le_min zero_le_one (by linarith)
  have h2 := log_one_add_mul hm0 (min_le_left _ _) (show (0 : ℝ) ≤ K / 4 by linarith)
  have h3 : Real.log (1 + min 1 (4 * u) * (K / 4)) ≤ Real.log (1 + K * u) := by
    refine Real.log_le_log (by positivity) ?_
    have : min 1 (4 * u) * (K / 4) ≤ 4 * u * (K / 4) := by gcongr; exact min_le_right _ _
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hm0]

theorem testable_mono {X : Type*} [MeasurableSpace X] {H₀ H₁ H₁' : Set (Measure X)} (h : H₁' ⊆ H₁)
    {γ : ℝ} {M : ℕ} (hM : Testable H₀ H₁ γ M) : Testable H₀ H₁' γ M := by
  obtain ⟨φ, h1, h2, h3⟩ := hM
  exact ⟨φ, h1, h2, fun μ₀ h0 μ₁ h1 => h3 μ₀ h0 μ₁ (h h1)⟩

/-- The sandwich for `M*`, from the two bounds. -/
theorem minimax_sandwich {p₀ γ : ℝ} (hp : p₀ ∈ Ioc (0 : ℝ) (1 / 4)) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    {C : ℝ} (hC0 : 0 < C) (hC : ∀ (N d : ℕ) [NeZero N] (K : ℕ), 1 ≤ K → ∀ (R : ℝ), 0 < R →
      ∀ (t : Fin K → Fin 3 → Fin N) (Δ : ℝ), 0 < Δ → Δ ≤ 1 → ∀ M : ℕ,
        C * Real.log (K + 1) / Δ ^ 2 ≤ M →
          Testable (nullLaws N d) (altLaws R p₀ Δ t) γ M)
    {N d K : ℕ} [NeZero N] (hd : 1 ≤ d) (hK : 1 ≤ K) {R : ℝ} (hR : 0 < R)
    (t : Fin K → Fin 3 → Fin N) (ht : Function.Injective (Function.uncurry t)) {Δ : ℝ}
    (hΔ : Δ ∈ Ioc (0 : ℝ) (1 / 2)) :
    (1 - p₀) ^ 2 / p₀ ^ 2 * Real.log (1 + 4 * K * (1 - γ) ^ 2) / Δ ^ 2 ≤
        minimaxCount (nullLaws N d) (altLaws R p₀ Δ t ∩ {μ | μ ≪ volume}) γ ∧
      minimaxCount (nullLaws N d) (altLaws R p₀ Δ t ∩ {μ | μ ≪ volume}) γ ≤
        minimaxCount (nullLaws N d) (altLaws R p₀ Δ t) γ ∧
      (minimaxCount (nullLaws N d) (altLaws R p₀ Δ t) γ : ℝ) ≤
        (C * Real.log (K + 1) + 1) / Δ ^ 2 := by
  have hup : Testable (nullLaws N d) (altLaws R p₀ Δ t) γ ⌈C * Real.log (K + 1) / Δ ^ 2⌉₊ :=
    hC N d K hK R hR t Δ hΔ.1 (by linarith [hΔ.2]) _ (Nat.le_ceil _)
  have hsub : altLaws (N := N) (d := d) R p₀ Δ t ∩ {μ | μ ≪ volume} ⊆ altLaws R p₀ Δ t :=
    inter_subset_left
  have hne : {M | Testable (nullLaws N d) (altLaws R p₀ Δ t) γ M}.Nonempty := ⟨_, hup⟩
  have hne' : {M | Testable (nullLaws N d) (altLaws R p₀ Δ t ∩ {μ | μ ≪ volume}) γ M}.Nonempty :=
    ⟨_, testable_mono hsub hup⟩
  refine ⟨?_, ?_, ?_⟩
  · exact minimax_lower_proof hd hK hR hp hΔ hγ.2 t ht _ (Nat.sInf_mem hne')
  · exact Nat.sInf_le (testable_mono hsub (Nat.sInf_mem hne))
  · have h1 : (minimaxCount (nullLaws N d) (altLaws R p₀ Δ t) γ : ℝ) ≤
        (⌈C * Real.log (K + 1) / Δ ^ 2⌉₊ : ℝ) :=
      Nat.cast_le.2 (Nat.sInf_le hup)
    have hlog : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K])
    have hΔ0 := hΔ.1
    have h2 : (⌈C * Real.log (K + 1) / Δ ^ 2⌉₊ : ℝ) < C * Real.log (K + 1) / Δ ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h3 : (1 : ℝ) ≤ 1 / Δ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hΔ.2]
    rw [add_div]
    linarith

/-- **Theorem 6(2), one triplet.** `M* = Θ(Δ⁻²)`. -/
public theorem minimax_single_proof {p₀ γ : ℝ} (hp : p₀ ∈ Ioc (0 : ℝ) (1 / 4))
    (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N d : ℕ) [NeZero N], 1 ≤ d → ∀ R : ℝ, 0 < R →
      ∀ t : Fin 1 → Fin 3 → Fin N, Function.Injective (Function.uncurry t) →
        ∀ Δ ∈ Ioc (0 : ℝ) (1 / 2),
          c / Δ ^ 2 ≤ minimaxCount (nullLaws N d) (altLaws R p₀ Δ t ∩ {μ | μ ≪ volume}) γ ∧
          minimaxCount (nullLaws N d) (altLaws R p₀ Δ t ∩ {μ | μ ≪ volume}) γ ≤
            minimaxCount (nullLaws N d) (altLaws R p₀ Δ t) γ ∧
          (minimaxCount (nullLaws N d) (altLaws R p₀ Δ t) γ : ℝ) ≤ C / Δ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := minimax_upper_proof hp.1 hγ.1
  have hp1 : 0 < 1 - p₀ := by linarith [hp.2]
  have hp0 := hp.1
  have hg : 0 < 1 - γ := by linarith [hγ.2]
  have hl : 0 < Real.log (1 + 4 * (1 : ℕ) * (1 - γ) ^ 2) :=
    Real.log_pos (by push_cast; nlinarith [pow_pos hg 2])
  have hl2 : 0 < Real.log ((1 : ℕ) + 1 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨(1 - p₀) ^ 2 / p₀ ^ 2 * Real.log (1 + 4 * (1 : ℕ) * (1 - γ) ^ 2),
    C * Real.log ((1 : ℕ) + 1) + 1, by positivity, by positivity, ?_⟩
  intro N d _ hd R hR t ht Δ hΔ
  exact minimax_sandwich hp hγ hC0 hC hd le_rfl hR t ht hΔ

/-- **Theorem 6(2), scan over `K ≥ 2` locus-disjoint triplets.** `M* = Θ((log K) Δ⁻²)`. -/
public theorem minimax_scan_proof {p₀ γ : ℝ} (hp : p₀ ∈ Ioc (0 : ℝ) (1 / 4))
    (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N d K : ℕ) [NeZero N], 1 ≤ d → 2 ≤ K → ∀ R : ℝ, 0 < R →
      ∀ t : Fin K → Fin 3 → Fin N, Function.Injective (Function.uncurry t) →
        ∀ Δ ∈ Ioc (0 : ℝ) (1 / 2),
          c * Real.log K / Δ ^ 2 ≤
            minimaxCount (nullLaws N d) (altLaws R p₀ Δ t ∩ {μ | μ ≪ volume}) γ ∧
          minimaxCount (nullLaws N d) (altLaws R p₀ Δ t ∩ {μ | μ ≪ volume}) γ ≤
            minimaxCount (nullLaws N d) (altLaws R p₀ Δ t) γ ∧
          (minimaxCount (nullLaws N d) (altLaws R p₀ Δ t) γ : ℝ) ≤ C * Real.log K / Δ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := minimax_upper_proof hp.1 hγ.1
  have hp1 : 0 < 1 - p₀ := by linarith [hp.2]
  have hp0 := hp.1
  have hg : 0 < 1 - γ := by linarith [hγ.2]
  have hu : 0 < 4 * (1 - γ) ^ 2 := by positivity
  set c := (1 - p₀) ^ 2 / p₀ ^ 2 * (min 1 (4 * (4 * (1 - γ) ^ 2)) / 2) with hc
  have hc0 : 0 < c := by
    have : 0 < min 1 (4 * (4 * (1 - γ) ^ 2)) := lt_min one_pos (by positivity)
    positivity
  refine ⟨c, 2 * C + 2, hc0, by positivity, ?_⟩
  intro N d K _ hd hK R hR t ht Δ hΔ
  obtain ⟨h1, h2, h3⟩ := minimax_sandwich hp hγ hC0 hC hd (by omega : 1 ≤ K) hR t ht hΔ
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hlK : 1 / 2 ≤ Real.log K := by
    have h := Real.log_le_log (by norm_num) hK2
    have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hΔ0 := hΔ.1
  refine ⟨le_trans ?_ h1, h2, h3.trans ?_⟩
  · have h4 := log_lower hu hK
    rw [show (K : ℝ) * (4 * (1 - γ) ^ 2) = 4 * K * (1 - γ) ^ 2 by ring] at h4
    have h5 : c * Real.log K ≤ (1 - p₀) ^ 2 / p₀ ^ 2 * Real.log (1 + 4 * K * (1 - γ) ^ 2) := by
      rw [hc, mul_assoc]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    gcongr
  · have h4 : Real.log ((K : ℝ) + 1) ≤ 2 * Real.log K := by
      rw [← Real.log_rpow (by linarith)]
      refine Real.log_le_log (by linarith) ?_
      norm_num
      nlinarith
    have h5 : C * Real.log ((K : ℝ) + 1) + 1 ≤ (2 * C + 2) * Real.log K := by nlinarith
    gcongr

end ChromatinGCI
