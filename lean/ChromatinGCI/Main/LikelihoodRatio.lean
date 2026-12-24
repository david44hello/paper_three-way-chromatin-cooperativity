-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Main.Fisher

/-! # Theorem 6(1): the monotone likelihood ratio of the noncentral hypergeometric law -/

open Finset

noncomputable section
namespace ChromatinGCI

/-- The normalizing sum is positive when the margins fit together. -/
theorem hyper_sum_pos {a b s : ℕ} (hs : s ≤ a + b) {ω : ℝ} (hω : 0 < ω) :
    0 < ∑ z ∈ range (s + 1), (a.choose z * b.choose (s - z) : ℝ) * ω ^ z := by
  refine Finset.sum_pos' (fun z _ => by positivity) ⟨s - b, by simp, ?_⟩
  have h1 : 0 < a.choose (s - b) := Nat.choose_pos (by omega)
  have h2 : 0 < b.choose (s - (s - b)) := Nat.choose_pos (by omega)
  have h1' : (0 : ℝ) < a.choose (s - b) := by exact_mod_cast h1
  have h2' : (0 : ℝ) < b.choose (s - (s - b)) := by exact_mod_cast h2
  positivity

theorem pow_cross {ω ω' : ℝ} (hω : 0 < ω) (h : ω ≤ ω') {y y' : ℕ} (hy : y ≤ y') :
    ω' ^ y * ω ^ y' ≤ ω ^ y * ω' ^ y' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hy
  have hω' : 0 < ω' := hω.trans_le h
  calc ω' ^ y * ω ^ (y + k) = ω ^ y * ω' ^ y * ω ^ k := by rw [pow_add]; ring
    _ ≤ ω ^ y * ω' ^ y * ω' ^ k := by gcongr
    _ = ω ^ y * ω' ^ (y + k) := by rw [pow_add]; ring

/-- The noncentral hypergeometric law is a probability law with monotone likelihood ratio in the odds
ratio, so its distribution function decreases in the odds ratio. For the odds ratio `1` this
distribution function is Fisher's `p`-value. -/
public theorem likelihood_ratio_proof :
    (∀ a b s : ℕ, s ≤ a + b → ∀ ω ω' : ℝ, 0 < ω → ω ≤ ω' →
      ∑ y ∈ Finset.range (s + 1), hyperProb a b s ω y = 1 ∧
      (∀ y y' : ℕ, y ≤ y' → y' ≤ s →
        hyperProb a b s ω' y * hyperProb a b s ω y' ≤
          hyperProb a b s ω y * hyperProb a b s ω' y') ∧
      ∀ n ≤ s, ∑ y ∈ Finset.range (n + 1), hyperProb a b s ω' y ≤
        ∑ y ∈ Finset.range (n + 1), hyperProb a b s ω y) ∧
    ∀ n11 n10 n01 n00 : ℕ, fisherP n11 n10 n01 n00 =
      ∑ y ∈ Finset.range (n11 + 1), hyperProb (n11 + n10) (n01 + n00) (n11 + n01) 1 y := by
  constructor
  · intro a b s hs ω ω' hω h
    have hω' : 0 < ω' := hω.trans_le h
    have hZ := hyper_sum_pos hs hω
    have hZ' := hyper_sum_pos hs hω'
    refine ⟨?_, ?_, ?_⟩
    · simp only [hyperProb]
      rw [← Finset.sum_div]
      exact div_self hZ.ne'
    · intro y y' hy _
      simp only [hyperProb]
      rw [div_mul_div_comm, div_mul_div_comm, mul_comm (∑ z ∈ range (s + 1), _ * ω' ^ z)]
      refine div_le_div_of_nonneg_right ?_ (mul_pos hZ hZ').le
      have hc := mul_le_mul_of_nonneg_left (pow_cross hω h hy)
        (by positivity : (0 : ℝ) ≤ (a.choose y * b.choose (s - y)) *
          (a.choose y' * b.choose (s - y')))
      calc _ = (a.choose y * b.choose (s - y) : ℝ) * (a.choose y' * b.choose (s - y')) *
            (ω' ^ y * ω ^ y') := by ring
        _ ≤ _ := hc
        _ = _ := by ring
    · intro n hn
      simp only [hyperProb]
      rw [← Finset.sum_div, ← Finset.sum_div, div_le_div_iff₀ hZ' hZ]
      exact hypergeometric_mlr s (fun z => (a.choose z * b.choose (s - z) : ℝ))
        (fun z => by positivity) hω.le h n hn
  · intro n11 n10 n01 n00
    have hV : (∑ z ∈ range (n11 + n01 + 1),
        ((n11 + n10).choose z * (n01 + n00).choose (n11 + n01 - z) : ℝ)) =
        ((n11 + n10 + n01 + n00).choose (n11 + n01) : ℝ) := by
      have hv := Nat.add_choose_eq (n11 + n10) (n01 + n00) (n11 + n01)
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Nat.add_assoc] at hv
      exact_mod_cast hv.symm
    simp only [hyperProb, one_pow, mul_one, hV]
    rw [← Finset.sum_div]
    rfl

end ChromatinGCI
