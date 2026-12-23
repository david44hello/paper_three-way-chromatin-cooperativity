-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Tactic

/-! # Theorem 6(1): Fisher's exact test -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction

noncomputable section
namespace ChromatinGCI

open Finset Finset.Nat in
/-- The upper bound follows by extending the numerator to the full Vandermonde sum. -/
private lemma fisherP_le_one_aux (n11 n10 n01 n00 : ℕ) :
    fisherP n11 n10 n01 n00 ≤ 1 := by
  have hV :
      (∑ y ∈ Finset.range (n11 + n01 + 1),
        (n11 + n10).choose y * (n01 + n00).choose (n11 + n01 - y)) =
        (n11 + n10 + n01 + n00).choose (n11 + n01) := by
    have hv := Nat.add_choose_eq (n11 + n10) (n01 + n00) (n11 + n01)
    rw [sum_antidiagonal_eq_sum_range_succ_mk] at hv
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using hv.symm
  have hs :
      (∑ y ∈ Finset.range (n11 + 1),
        (n11 + n10).choose y * (n01 + n00).choose (n11 + n01 - y)) ≤
        (n11 + n10 + n01 + n00).choose (n11 + n01) := by
    rw [← hV]
    apply Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega))
    intro y hy hnot
    exact Nat.zero_le _
  have hpos : 0 < (n11 + n10 + n01 + n00).choose (n11 + n01) :=
    Nat.choose_pos (by omega)
  have hden :
      (0 : ℝ) < ((n11 + n10 + n01 + n00).choose (n11 + n01) : ℝ) := by
    exact_mod_cast hpos
  unfold fisherP
  apply (div_le_one hden).2
  exact_mod_cast hs

/-- Fisher's `p`-value is a hypergeometric distribution function: it lies in `(0, 1]`. -/
public theorem fisherP_mem (n11 n10 n01 n00 : ℕ) : fisherP n11 n10 n01 n00 ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨?_, fisherP_le_one_aux n11 n10 n01 n00⟩
  unfold fisherP
  have h₁ : 0 < (n11 + n10).choose n11 :=
    Nat.choose_pos (by omega)
  have h₂ : 0 < (n01 + n00).choose (n11 + n01 - n11) :=
    Nat.choose_pos (by omega)
  have h₃ : 0 < (n11 + n10 + n01 + n00).choose (n11 + n01) :=
    Nat.choose_pos (by omega)
  apply div_pos
  · have hp :
        (0 : ℝ) <
          ((n11 + n10).choose n11 : ℝ) *
            ((n01 + n00).choose (n11 + n01 - n11) : ℝ) :=
      mul_pos (by exact_mod_cast h₁) (by exact_mod_cast h₂)
    have hle :
        ((n11 + n10).choose n11 : ℝ) *
            ((n01 + n00).choose (n11 + n01 - n11) : ℝ) ≤
          ∑ y ∈ Finset.range (n11 + 1),
            ((n11 + n10).choose y : ℝ) *
              ((n01 + n00).choose (n11 + n01 - y) : ℝ) := by
      exact Finset.single_le_sum
        (s := Finset.range (n11 + 1))
        (f := fun y : ℕ =>
          ((n11 + n10).choose y : ℝ) *
            ((n01 + n00).choose (n11 + n01 - y) : ℝ))
        (a := n11)
        (by
          intro y hy
          positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self n11))
    exact lt_of_lt_of_le hp hle
  · exact_mod_cast h₃

/-- The monotone likelihood ratio of the noncentral hypergeometric law in the odds ratio. -/
public theorem hypergeometric_mlr (n : ℕ) (c : ℕ → ℝ) (hc : ∀ x, 0 ≤ c x) {w w' : ℝ} (hw : 0 ≤ w)
    (hww : w ≤ w') (y : ℕ) (hy : y ≤ n) :
    (∑ x ∈ Finset.range (y + 1), c x * w' ^ x) * ∑ x ∈ Finset.range (n + 1), c x * w ^ x ≤
      (∑ x ∈ Finset.range (y + 1), c x * w ^ x) * ∑ x ∈ Finset.range (n + 1), c x * w' ^ x := by
  have hw' : 0 ≤ w' := le_trans hw hww
  have hcross (x z : ℕ) (hxz : x ≤ z) :
      (c x * w' ^ x) * (c z * w ^ z) ≤
        (c x * w ^ x) * (c z * w' ^ z) := by
    have hp : w' ^ x * w ^ z ≤ w ^ x * w' ^ z := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hxz
      have hk : w ^ k ≤ w' ^ k := by
        gcongr
      calc
        w' ^ x * w ^ (x + k) = (w' ^ x * w ^ x) * w ^ k := by
          rw [pow_add]
          ring
        _ ≤ (w' ^ x * w ^ x) * w' ^ k :=
          mul_le_mul_of_nonneg_left hk
            (mul_nonneg (pow_nonneg hw' x) (pow_nonneg hw x))
        _ = w ^ x * w' ^ (x + k) := by
          rw [pow_add]
          ring
    calc
      (c x * w' ^ x) * (c z * w ^ z) =
          (c x * c z) * (w' ^ x * w ^ z) := by ring
      _ ≤ (c x * c z) * (w ^ x * w' ^ z) :=
        mul_le_mul_of_nonneg_left hp (mul_nonneg (hc x) (hc z))
      _ = (c x * w ^ x) * (c z * w' ^ z) := by ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hy
  induction k with
  | zero =>
      simp only [Nat.add_zero]
      exact le_of_eq (mul_comm _ _)
  | succ k ih =>
      have hstep :
          (∑ x ∈ Finset.range (y + 1), c x * w' ^ x) *
              (c (y + k + 1) * w ^ (y + k + 1)) ≤
            (∑ x ∈ Finset.range (y + 1), c x * w ^ x) *
              (c (y + k + 1) * w' ^ (y + k + 1)) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro x hx
        apply hcross x (y + k + 1)
        have hx' : x < y + 1 := Finset.mem_range.mp hx
        omega
      have hsum (v : ℝ) :
          (∑ x ∈ Finset.range (y + (k + 1) + 1), c x * v ^ x) =
            (∑ x ∈ Finset.range (y + k + 1), c x * v ^ x) +
              c (y + k + 1) * v ^ (y + k + 1) := by
        change
          (∑ x ∈ Finset.range ((y + k + 1) + 1), c x * v ^ x) = _
        rw [Finset.sum_range_succ]
      rw [hsum w, hsum w']
      simpa only [mul_add] using add_le_add (ih (by omega)) hstep

/-- Pairwise comparisons across a subset and its complement imply comparison of their
unnormalized cumulative masses. -/
private lemma finite_subset_cross_bound {ι : Type*} [DecidableEq ι]
    (s t : Finset ι) (hst : s ⊆ t) (a c : ι → ℝ)
    (hcross : ∀ x ∈ s, ∀ z ∈ t, z ∉ s → a x * c z ≤ c x * a z) :
    (∑ x ∈ s, a x) * (∑ x ∈ t, c x) ≤
      (∑ x ∈ s, c x) * (∑ x ∈ t, a x) := by
  have hu : s ∪ (t \ s) = t := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hx | ⟨hx, _⟩)
      · exact hst hx
      · exact hx
    · intro hx
      by_cases hxs : x ∈ s
      · exact Or.inl hxs
      · exact Or.inr ⟨hx, hxs⟩
  have hd : Disjoint s (t \ s) := by
    apply Finset.disjoint_left.mpr
    intro x hxs hxd
    exact (Finset.mem_sdiff.mp hxd).2 hxs
  have hsplit (f : ι → ℝ) :
      (∑ x ∈ t, f x) = (∑ x ∈ s, f x) + ∑ x ∈ t \ s, f x := by
    calc
      (∑ x ∈ t, f x) = ∑ x ∈ s ∪ (t \ s), f x := by rw [hu]
      _ = _ := Finset.sum_union hd
  have h :
      (∑ x ∈ s, a x) * (∑ z ∈ t \ s, c z) ≤
        (∑ x ∈ s, c x) * (∑ z ∈ t \ s, a z) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x hx
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z hz
    exact hcross x hx z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2
  rw [hsplit c, hsplit a]
  nlinarith only [h]

/-- A finite lower-tail test remains valid under an increasing likelihood ratio. -/
private lemma finite_lower_tail_bound (s : Finset ℕ) (a c : ℕ → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x)
    (hC : 0 < ∑ x ∈ s, c x)
    (hcross : ∀ x ∈ s, ∀ z ∈ s, x ≤ z → a x * c z ≤ c x * a z)
    (α : ℝ) (hα : 0 ≤ α) :
    (∑ x ∈ s.filter (fun x =>
        (∑ z ∈ s.filter (fun z => z ≤ x), c z) / (∑ z ∈ s, c z) ≤ α), a x) ≤
      α * ∑ x ∈ s, a x := by
  classical
  let b := s.filter (fun x =>
    (∑ z ∈ s.filter (fun z => z ≤ x), c z) / (∑ z ∈ s, c z) ≤ α)
  have hA : 0 ≤ ∑ x ∈ s, a x :=
    Finset.sum_nonneg fun x hx => ha x hx
  change (∑ x ∈ b, a x) ≤ α * ∑ x ∈ s, a x
  by_cases hb : b.Nonempty
  · let y := b.max' hb
    let u := s.filter (fun x => x ≤ y)
    have hyb : y ∈ b := Finset.max'_mem b hb
    have hbu : b ⊆ u := by
      intro x hx
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hx).1, Finset.le_max' b x hx⟩
    have hus : u ⊆ s := by
      intro x hx
      exact (Finset.mem_filter.mp hx).1
    have hcomp :
        (∑ x ∈ u, a x) * (∑ x ∈ s, c x) ≤
          (∑ x ∈ u, c x) * (∑ x ∈ s, a x) := by
      apply finite_subset_cross_bound u s hus a c
      intro x hx z hz hzu
      have hxy : x ≤ y := (Finset.mem_filter.mp hx).2
      have hzy : ¬ z ≤ y := by
        intro h
        exact hzu (Finset.mem_filter.mpr ⟨hz, h⟩)
      exact hcross x (hus hx) z hz (by omega)
    have hycdf :
        (∑ z ∈ u, c z) / (∑ z ∈ s, c z) ≤ α :=
      (Finset.mem_filter.mp hyb).2
    have hbase : (∑ z ∈ u, c z) ≤ α * (∑ z ∈ s, c z) :=
      (div_le_iff₀ hC).mp hycdf
    have hu_bound : (∑ x ∈ u, a x) ≤ α * ∑ x ∈ s, a x := by
      have hscaled :
          (∑ x ∈ u, a x) * (∑ x ∈ s, c x) ≤
            (α * (∑ x ∈ s, a x)) * (∑ x ∈ s, c x) := by
        calc
          (∑ x ∈ u, a x) * (∑ x ∈ s, c x) ≤
              (∑ x ∈ u, c x) * (∑ x ∈ s, a x) := hcomp
          _ ≤ (α * (∑ x ∈ s, c x)) * (∑ x ∈ s, a x) :=
            mul_le_mul_of_nonneg_right hbase hA
          _ = (α * (∑ x ∈ s, a x)) * (∑ x ∈ s, c x) := by ring
      by_contra hnot
      have hlt := mul_lt_mul_of_pos_right (lt_of_not_ge hnot) hC
      exact (not_lt_of_ge hscaled) hlt
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hbu
        (fun x hx _ => ha x (hus hx)))
      hu_bound
  · have hb0 : b = ∅ := by
      ext x
      constructor
      · intro hx
        exact (hb ⟨x, hx⟩).elim
      · intro hx
        simp at hx
    rw [hb0, Finset.sum_empty]
    exact mul_nonneg hα hA

/-- Central hypergeometric coefficients for a detected sample with fixed margins. -/
private def fisherCellCoeff (n r q x : ℕ) : ℝ :=
  (r.choose x : ℝ) * ((n - r).choose (q - x) : ℝ)

open Finset Finset.Nat in
/-- Vandermonde normalization of the fixed-margin coefficients. -/
private lemma fisherCellCoeff_sum (n r q : ℕ) (hr : r ≤ n) :
    (∑ x ∈ Finset.range (q + 1), fisherCellCoeff n r q x) =
      (n.choose q : ℝ) := by
  have hn : r + (n - r) = n := by omega
  have hV :
      (∑ x ∈ Finset.range (q + 1), r.choose x * (n - r).choose (q - x)) =
        n.choose q := by
    have hv := Nat.add_choose_eq r (n - r) q
    rw [sum_antidiagonal_eq_sum_range_succ_mk] at hv
    simpa only [Nat.succ_eq_add_one, hn] using hv.symm
  dsimp only [fisherCellCoeff]
  exact_mod_cast hV

/-- The numerator in `fisherP` uses the fixed-margin coefficients. -/
private lemma fisherP_eq_cellCoeff (n11 n10 n01 n00 : ℕ) :
    fisherP n11 n10 n01 n00 =
      (∑ x ∈ Finset.range (n11 + 1),
        fisherCellCoeff (n11 + n10 + n01 + n00) (n11 + n10) (n11 + n01) x) /
        ((n11 + n10 + n01 + n00).choose (n11 + n01) : ℝ) := by
  have hrest :
      n11 + n10 + n01 + n00 - (n11 + n10) = n01 + n00 := by
    omega
  simp only [fisherP, fisherCellCoeff, hrest]

/-- The feasible first cells of a table with total `n` and margins `r,q`. -/
private def fisherCellSupport (n r q : ℕ) : Finset ℕ :=
  (Finset.range (q + 1)).filter fun x => x ≤ r ∧ r + q ≤ n + x

/-- Outside the feasible support, the central coefficient vanishes. -/
private lemma fisherCellCoeff_eq_zero_of_not_mem (n r q x : ℕ)
    (hr : r ≤ n) (hxq : x ≤ q) (hx : x ∉ fisherCellSupport n r q) :
    fisherCellCoeff n r q x = 0 := by
  have hnot : ¬ (x ≤ r ∧ r + q ≤ n + x) := by
    intro h
    apply hx
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), h⟩
  by_cases hxr : x ≤ r
  · have hbad : n - r < q - x := by omega
    simp only [fisherCellCoeff, Nat.choose_eq_zero_of_lt hbad,
      Nat.cast_zero, mul_zero]
  · have hbad : r < x := by omega
    simp only [fisherCellCoeff, Nat.choose_eq_zero_of_lt hbad,
      Nat.cast_zero, zero_mul]

/-- Restricting Vandermonde's sum to feasible tables does not change it. -/
private lemma fisherCellSupport_sum (n r q : ℕ) (hr : r ≤ n) :
    (∑ x ∈ fisherCellSupport n r q, fisherCellCoeff n r q x) =
      (n.choose q : ℝ) := by
  rw [← fisherCellCoeff_sum n r q hr]
  apply Finset.sum_subset
  · intro x hx
    exact (Finset.mem_filter.mp hx).1
  · intro x hx hnot
    have hxq : x ≤ q := by
      have h := Finset.mem_range.mp hx
      omega
    exact fisherCellCoeff_eq_zero_of_not_mem n r q x hr hxq hnot

/-- Every valid pair of margins has a positive central normalizing constant. -/
private lemma fisherCellSupport_sum_pos (n r q : ℕ) (hr : r ≤ n) (hq : q ≤ n) :
    0 < ∑ x ∈ fisherCellSupport n r q, fisherCellCoeff n r q x := by
  rw [fisherCellSupport_sum n r q hr]
  exact_mod_cast (Nat.choose_pos hq)

/-- Restricting a cumulative sum to feasible tables also leaves it unchanged. -/
private lemma fisherCellSupport_cumulative (n r q y : ℕ)
    (hr : r ≤ n) (hy : y ≤ q) :
    (∑ x ∈ (fisherCellSupport n r q).filter (fun x => x ≤ y),
      fisherCellCoeff n r q x) =
      ∑ x ∈ Finset.range (y + 1), fisherCellCoeff n r q x := by
  apply Finset.sum_subset
  · intro x hx
    have hxy := (Finset.mem_filter.mp hx).2
    exact Finset.mem_range.mpr (by omega)
  · intro x hx hnot
    have hxy : x ≤ y := by
      have h := Finset.mem_range.mp hx
      omega
    have hxS : x ∉ fisherCellSupport n r q := by
      intro hxS
      exact hnot (Finset.mem_filter.mpr ⟨hxS, hxy⟩)
    exact fisherCellCoeff_eq_zero_of_not_mem n r q x hr (by omega) hxS

/-- The statistic uses precisely the feasible-support central distribution function. -/
private lemma fisherP_eq_supportCDF (n11 n10 n01 n00 : ℕ) :
    fisherP n11 n10 n01 n00 =
      (∑ x ∈ (fisherCellSupport (n11 + n10 + n01 + n00)
          (n11 + n10) (n11 + n01)).filter (fun x => x ≤ n11),
        fisherCellCoeff (n11 + n10 + n01 + n00) (n11 + n10) (n11 + n01) x) /
      (∑ x ∈ fisherCellSupport (n11 + n10 + n01 + n00)
          (n11 + n10) (n11 + n01),
        fisherCellCoeff (n11 + n10 + n01 + n00) (n11 + n10) (n11 + n01) x) := by
  rw [fisherCellSupport_cumulative (n11 + n10 + n01 + n00)
    (n11 + n10) (n11 + n01) n11 (by omega) (by omega)]
  rw [fisherCellSupport_sum (n11 + n10 + n01 + n00)
    (n11 + n10) (n11 + n01) (by omega)]
  exact fisherP_eq_cellCoeff n11 n10 n01 n00

/-- The cell-probability part of a fixed-margin table's mass. -/
private def fisherCellWeight (p : Fin 4 → ℝ) (n r q x : ℕ) : ℝ :=
  p 0 ^ x * p 1 ^ (r - x) * p 2 ^ (q - x) * p 3 ^ (n + x - r - q)

/-- The null cross-product inequality makes the raw table weight nondecreasing,
including when some cell probabilities vanish. -/
private lemma fisherCellWeight_mono (p : Fin 4 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hpq : p 1 * p 2 ≤ p 0 * p 3)
    (n r q x z : ℕ) (hxz : x ≤ z) (hzr : z ≤ r) (hzq : z ≤ q)
    (hxlow : r + q ≤ n + x) :
    fisherCellWeight p n r q x ≤ fisherCellWeight p n r q z := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have hleft : 0 ≤ p 1 * p 2 := mul_nonneg h1 h2
  have hright : 0 ≤ p 0 * p 3 := mul_nonneg h0 h3
  have hxr : r - x = (r - z) + (z - x) := by omega
  have hxq : q - x = (q - z) + (z - x) := by omega
  have hx0 : n + z - r - q = (n + x - r - q) + (z - x) := by omega
  have hxz' : z = x + (z - x) := by omega
  have hz0 : p 0 ^ z = p 0 ^ x * p 0 ^ (z - x) := by
    conv_lhs => rw [hxz', pow_add]
  have hz3 :
      p 3 ^ (n + z - r - q) = p 3 ^ (n + x - r - q) * p 3 ^ (z - x) := by
    rw [hx0, pow_add]
  let K := p 0 ^ x * p 1 ^ (r - z) * p 2 ^ (q - z) * p 3 ^ (n + x - r - q)
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  have hk : (p 1 * p 2) ^ (z - x) ≤ (p 0 * p 3) ^ (z - x) := by
    gcongr
  calc
    fisherCellWeight p n r q x = K * (p 1 * p 2) ^ (z - x) := by
      dsimp only [fisherCellWeight, K]
      rw [hxr, hxq, pow_add, pow_add, mul_pow]
      ring
    _ ≤ K * (p 0 * p 3) ^ (z - x) :=
      mul_le_mul_of_nonneg_left hk hK
    _ = fisherCellWeight p n r q z := by
      dsimp only [fisherCellWeight, K]
      rw [hz0, hz3, mul_pow]
      ring

/-- The four probabilities of the binary contact table, before detection. -/
private def fisherCellProb {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A B : Set X) : Fin 4 → ℝ :=
  ![μ.real (A ∩ B), μ.real (A \ B), μ.real (B \ A), μ.real (A ∪ B)ᶜ]

/-- The four cells are nonnegative, have the required margins, and sum to one. -/
private lemma fisherCellProb_spec {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A B : Set X)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∀ i, 0 ≤ fisherCellProb μ A B i) ∧
    (fisherCellProb μ A B 0 + fisherCellProb μ A B 1 = μ.real A) ∧
    (fisherCellProb μ A B 0 + fisherCellProb μ A B 2 = μ.real B) ∧
    (fisherCellProb μ A B 0 + fisherCellProb μ A B 1 +
      fisherCellProb μ A B 2 + fisherCellProb μ A B 3 = 1) := by
  let p := fisherCellProb μ A B
  have hrow : p 0 + p 1 = μ.real A := by
    change μ.real (A ∩ B) + μ.real (A \ B) = μ.real A
    exact measureReal_inter_add_sdiff hB
  have hcol : p 0 + p 2 = μ.real B := by
    change μ.real (A ∩ B) + μ.real (B \ A) = μ.real B
    rw [Set.inter_comm A B]
    exact measureReal_inter_add_sdiff hA
  have hU : μ.real (A ∪ B) + p 0 = μ.real A + μ.real B := by
    exact measureReal_union_add_inter₀ hB.nullMeasurableSet
  have hcompl : μ.real (A ∪ B) + p 3 = 1 := by
    change μ.real (A ∪ B) + μ.real (A ∪ B)ᶜ = 1
    simpa using (measureReal_add_measureReal_compl (μ := μ) (hA.union hB))
  refine ⟨?_, hrow, hcol, ?_⟩
  · intro i
    fin_cases i <;> exact ENNReal.toReal_nonneg
  · change p 0 + p 1 + p 2 + p 3 = 1
    linarith only [hrow, hcol, hU, hcompl]

/-- Positive association is exactly the cell cross-product inequality, including zero cells. -/
private lemma fisherCellProb_cross {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A B : Set X)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.real A * μ.real B ≤ μ.real (A ∩ B) ↔
      fisherCellProb μ A B 1 * fisherCellProb μ A B 2 ≤
        fisherCellProb μ A B 0 * fisherCellProb μ A B 3 := by
  let p := fisherCellProb μ A B
  obtain ⟨_, hrow, hcol, hsum⟩ := fisherCellProb_spec μ A B hA hB
  change p 0 + p 1 = μ.real A at hrow
  change p 0 + p 2 = μ.real B at hcol
  change p 0 + p 1 + p 2 + p 3 = 1 at hsum
  have hlast : p 3 = 1 - p 0 - p 1 - p 2 := by
    linarith only [hsum]
  have hid :
      μ.real (A ∩ B) - μ.real A * μ.real B =
        p 0 * p 3 - p 1 * p 2 := by
    change p 0 - μ.real A * μ.real B = p 0 * p 3 - p 1 * p 2
    rw [← hrow, ← hcol, hlast]
    ring
  change μ.real A * μ.real B ≤ μ.real (A ∩ B) ↔
    p 1 * p 2 ≤ p 0 * p 3
  constructor <;> intro h <;> linarith only [hid, h]

/-- All possible detected totals and valid pairs of margins. -/
private abbrev FisherMarginIndex (M : ℕ) :=
  Σ n : Fin (M + 1), Fin (n.val + 1) × Fin (n.val + 1)

/-- A natural-number enumeration of the margin groups. -/
private def fisherMarginIndex (M : ℕ) :
    Fin (Fintype.card (FisherMarginIndex M)) ≃ FisherMarginIndex M :=
  (Fintype.equivFin (FisherMarginIndex M)).symm

private def fisherMarginN {M : ℕ}
    (g : Fin (Fintype.card (FisherMarginIndex M))) : ℕ :=
  (fisherMarginIndex M g).1.val

private def fisherMarginR {M : ℕ}
    (g : Fin (Fintype.card (FisherMarginIndex M))) : ℕ :=
  (fisherMarginIndex M g).2.1.val

private def fisherMarginQ {M : ℕ}
    (g : Fin (Fintype.card (FisherMarginIndex M))) : ℕ :=
  (fisherMarginIndex M g).2.2.val

private lemma fisherMarginR_le {M : ℕ}
    (g : Fin (Fintype.card (FisherMarginIndex M))) :
    fisherMarginR g ≤ fisherMarginN g := by
  exact Nat.le_of_lt_succ (fisherMarginIndex M g).2.1.isLt

private lemma fisherMarginQ_le {M : ℕ}
    (g : Fin (Fintype.card (FisherMarginIndex M))) :
    fisherMarginQ g ≤ fisherMarginN g := by
  exact Nat.le_of_lt_succ (fisherMarginIndex M g).2.2.isLt

/-- Choosing the detected positions and first margin supplies the common group factor. -/
private def fisherMarginFactor {M : ℕ} (π : ℝ)
    (g : Fin (Fintype.card (FisherMarginIndex M))) : ℝ :=
  (M.choose (fisherMarginN g) : ℝ) *
    π ^ fisherMarginN g * (1 - π) ^ (M - fisherMarginN g) *
      ((fisherMarginN g).choose (fisherMarginR g) : ℝ)

/-- The product law of any finite-valued statistic, written as a finite sum over words. -/
private lemma fisher_finite_sequence_formula
    {Z κ : Type*} [MeasurableSpace Z] [Fintype κ] [DecidableEq κ] {M : ℕ}
    (ρ : Measure Z) [IsProbabilityMeasure ρ] (f : Z → κ)
    (hf : ∀ i, MeasurableSet (f ⁻¹' {i}))
    (P : (Fin M → κ) → Prop) [DecidablePred P] :
    (Measure.pi fun _ : Fin M => ρ).real
        {x | P (fun m => f (x m))} =
      ∑ v ∈ Finset.univ.filter P, ∏ m, ρ.real (f ⁻¹' {v m}) := by
  classical
  let F : (Fin M → Z) → (Fin M → κ) := fun x m => f (x m)
  have hrect (v : Fin M → κ) :
      F ⁻¹' {v} = Set.pi Set.univ (fun m => f ⁻¹' {v m}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h m => congrFun h m, fun h => funext h⟩
  have hmeas (v : Fin M → κ) : MeasurableSet (F ⁻¹' {v}) := by
    have heq :
        F ⁻¹' {v} =
          ⋂ m : Fin M,
            (fun x : Fin M → Z => x m) ⁻¹' (f ⁻¹' {v m}) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
      exact ⟨fun h m => congrFun h m, fun h => funext h⟩
    rw [heq]
    exact MeasurableSet.iInter fun m =>
      (hf (v m)).preimage (measurable_pi_apply m)
  have hmass (v : Fin M → κ) :
      (Measure.pi fun _ : Fin M => ρ).real (F ⁻¹' {v}) =
        ∏ m, ρ.real (f ⁻¹' {v m}) := by
    simp only [hrect, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have hsum :=
    sum_measureReal_preimage_singleton
      (μ := Measure.pi fun _ : Fin M => ρ)
      (f := F) (Finset.univ.filter P) (fun v _ => hmeas v)
  have hset :
      F ⁻¹' (↑(Finset.univ.filter P) : Set (Fin M → κ)) =
        {x | P (fun m => f (x m))} := by
    ext x
    simp [F]
  rw [hset] at hsum
  rw [← hsum]
  exact Finset.sum_congr rfl fun v _ => hmass v

/-- Labels `0,1,2,3` are detected cells `11,10,01,00`; label `4` is undetected. -/
private def fisherTraceCell {X Y : Type*}
    (A B : Set X) (D : Set Y) (z : X × Y) : Fin 5 := by
  classical
  exact if z.2 ∈ D then
    if z.1 ∈ A then
      if z.1 ∈ B then 0 else 1
    else
      if z.1 ∈ B then 2 else 3
  else 4

/-- The five label fibers are measurable rectangles. -/
private def fisherTraceCells {X Y : Type*}
    (A B : Set X) (D : Set Y) : Fin 5 → Set (X × Y) :=
  ![(A ∩ B) ×ˢ D, (A \ B) ×ˢ D, (B \ A) ×ˢ D,
    (A ∪ B)ᶜ ×ˢ D, Set.univ ×ˢ Dᶜ]

private lemma fisherTraceCell_fiber {X Y : Type*}
    (A B : Set X) (D : Set Y) (i : Fin 5) :
    fisherTraceCell A B D ⁻¹' {i} = fisherTraceCells A B D i := by
  classical
  fin_cases i <;> ext z <;>
    by_cases hd : z.2 ∈ D <;>
      by_cases ha : z.1 ∈ A <;>
        by_cases hb : z.1 ∈ B <;>
          simp [fisherTraceCell, fisherTraceCells, hd, ha, hb]

private lemma fisherTraceCell_measurable_fiber
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A B : Set X) (D : Set Y)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hD : MeasurableSet D)
    (i : Fin 5) :
    MeasurableSet (fisherTraceCell A B D ⁻¹' {i}) := by
  rw [fisherTraceCell_fiber]
  fin_cases i
  · exact (hA.inter hB).prod hD
  · exact (hA.diff hB).prod hD
  · exact (hB.diff hA).prod hD
  · exact (hA.union hB).compl.prod hD
  · exact MeasurableSet.univ.prod hD.compl

/-- The five single-trace masses under independent detection. -/
private def fisherFiveProb (p : Fin 4 → ℝ) (π : ℝ) : Fin 5 → ℝ :=
  ![π * p 0, π * p 1, π * p 2, π * p 3, 1 - π]

private lemma fisherTraceCell_prob
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (A B : Set X) (D : Set Y) (hD : MeasurableSet D) (i : Fin 5) :
    (μ.prod ν).real (fisherTraceCell A B D ⁻¹' {i}) =
      fisherFiveProb (fisherCellProb μ A B) (ν.real D) i := by
  have hprod (U : Set X) (V : Set Y) :
      (μ.prod ν).real (U ×ˢ V) = μ.real U * ν.real V := by
    simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  have hcompl : ν.real Dᶜ = 1 - ν.real D := by
    have hsum : ν.real D + ν.real Dᶜ = 1 := by
      simpa using (measureReal_add_measureReal_compl (μ := ν) hD)
    linarith only [hsum]
  rw [fisherTraceCell_fiber]
  fin_cases i <;>
    simp [fisherTraceCells, fisherFiveProb, fisherCellProb,
      hprod, hcompl, mul_comm]

/-- Fisher's statistic evaluated on a word of five cell labels. -/
private def fisherSequenceP {M : ℕ} (v : Fin M → Fin 5) : ℝ :=
  fisherP (count v {0}) (count v {1}) (count v {2}) (count v {3})

/-- Relabeling a trace preserves each of the four detected cell counts. -/
private lemma fisherSequenceP_trace {X Y : Type*} {M : ℕ}
    (A B : Set X) (D : Set Y) (x : Fin M → X × Y) :
    fisherSequenceP (fun m => fisherTraceCell A B D (x m)) =
      fisherP
        (count x ((Prod.snd ⁻¹' D) ∩ Prod.fst ⁻¹' (A ∩ B)))
        (count x ((Prod.snd ⁻¹' D) ∩ Prod.fst ⁻¹' (A \ B)))
        (count x ((Prod.snd ⁻¹' D) ∩ Prod.fst ⁻¹' (B \ A)))
        (count x ((Prod.snd ⁻¹' D) ∩ Prod.fst ⁻¹' (A ∪ B)ᶜ)) := by
  classical
  have hc (i : Fin 5) :
      count (fun m => fisherTraceCell A B D (x m)) {i} =
        count x (fisherTraceCells A B D i) := by
    unfold count
    apply congrArg (fun s : Finset (Fin M) => s.card)
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Set.ext_iff.mp (fisherTraceCell_fiber A B D i) (x m)
  have hrect (U : Set X) :
      U ×ˢ D = (Prod.snd ⁻¹' D) ∩ Prod.fst ⁻¹' U := by
    ext z
    change (z.1 ∈ U ∧ z.2 ∈ D) ↔ (z.2 ∈ D ∧ z.1 ∈ U)
    exact and_comm
  unfold fisherSequenceP
  rw [hc 0, hc 1, hc 2, hc 3]
  simp [fisherTraceCells, hrect]

/-- A five-label product depends only on the five label counts. -/
private lemma fisher_five_product {ι : Type*}
    (s : Finset ι) (v : ι → Fin 5) (b : Fin 5 → ℝ) :
    (∏ m ∈ s, b (v m)) =
      b 0 ^ (s.filter (fun m => v m = 0)).card *
      b 1 ^ (s.filter (fun m => v m = 1)).card *
      b 2 ^ (s.filter (fun m => v m = 2)).card *
      b 3 ^ (s.filter (fun m => v m = 3)).card *
      b 4 ^ (s.filter (fun m => v m = 4)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hc (j : Fin 5) :
          ((insert i s).filter (fun m => v m = j)).card =
            (s.filter (fun m => v m = j)).card +
              if v i = j then 1 else 0 := by
        by_cases h : v i = j
        · simp [Finset.filter_insert, h, hi, Nat.add_comm]
        · simp [Finset.filter_insert, h]
      rw [Finset.prod_insert hi, ih]
      simp only [hc]
      generalize hv : v i = j
      fin_cases j <;> simp [pow_add, mul_assoc, mul_left_comm, mul_comm]

/-- Reconstructing a feasible table from its margins recovers its central CDF. -/
private lemma fisherP_reconstructed_eq_supportCDF (n r q x : ℕ)
    (hr : r ≤ n) (hq : q ≤ n) (hx : x ∈ fisherCellSupport n r q) :
    fisherP x (r - x) (q - x) (n + x - r - q) =
      (∑ z ∈ (fisherCellSupport n r q).filter (fun z => z ≤ x),
        fisherCellCoeff n r q z) /
      (∑ z ∈ fisherCellSupport n r q, fisherCellCoeff n r q z) := by
  have h := Finset.mem_filter.mp hx
  have hxq : x ≤ q := by
    have h' := Finset.mem_range.mp h.1
    omega
  have hrow : x + (r - x) = r := by omega
  have hcol : x + (q - x) = q := by omega
  have htotal :
      x + (r - x) + (q - x) + (n + x - r - q) = n := by
    omega
  rw [fisherP_eq_supportCDF, htotal, hrow, hcol]

/-- The detection factor is common to every table with a fixed detected total. -/
private lemma fisher_detected_weight (p : Fin 4 → ℝ) (π : ℝ)
    (n r q x : ℕ) (hx : x ∈ fisherCellSupport n r q) :
    (π * p 0) ^ x * (π * p 1) ^ (r - x) *
        (π * p 2) ^ (q - x) * (π * p 3) ^ (n + x - r - q) =
      π ^ n * fisherCellWeight p n r q x := by
  have h := Finset.mem_filter.mp hx
  have hxq : x ≤ q := by
    have h' := Finset.mem_range.mp h.1
    omega
  have htotal :
      x + (r - x) + (q - x) + (n + x - r - q) = n := by
    omega
  calc
    _ = π ^ (x + (r - x) + (q - x) + (n + x - r - q)) *
        fisherCellWeight p n r q x := by
      simp only [mul_pow, pow_add, fisherCellWeight]
      ring
    _ = _ := by rw [htotal]

section Histogram
open Finset

/-- The number of letters `a` in the word `v`. -/
private def wordCount {M : ℕ} (v : Fin M → Fin 5) (a : Fin 5) : ℕ := (Finset.univ.filter fun m => v m = a).card

/-- The functional on polynomials with value `F m` at the monomial with exponents `m`. -/
private def histogramFunctional (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) : MvPolynomial (Fin 5) ℝ →ₗ[ℝ] ℝ :=
  (MvPolynomial.basisMonomials (Fin 5) ℝ).constr ℝ fun m => F (m 0) (m 1) (m 2) (m 3) (m 4)

private theorem histogram_prod (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (e : Fin 5 → ℕ) :
    histogramFunctional F (∏ a, MvPolynomial.X a ^ e a) = F (e 0) (e 1) (e 2) (e 3) (e 4) := by
  have h : (∏ a, MvPolynomial.X a ^ e a : MvPolynomial (Fin 5) ℝ) =
      MvPolynomial.basisMonomials (Fin 5) ℝ (Finsupp.equivFunOnFinite.symm e) := by
    rw [MvPolynomial.coe_basisMonomials]
    refine Eq.trans ?_ (MvPolynomial.monomial_eq).symm
    rw [map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
    rfl
  rw [h, histogramFunctional, Module.Basis.constr_basis]
  rfl

private theorem histogram_word (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) {M : ℕ} (v : Fin M → Fin 5) :
    histogramFunctional F (∏ m, MvPolynomial.X (v m)) =
      F (wordCount v 0) (wordCount v 1) (wordCount v 2) (wordCount v 3) (wordCount v 4) := by
  rw [← histogram_prod F (wordCount v)]
  congr 1
  rw [← Finset.prod_fiberwise Finset.univ v]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => MvPolynomial.X a)
    (fun m hm => by rw [(Finset.mem_filter.1 hm).2]), Finset.prod_const]
  rfl

private theorem histogram_five (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (c : ℝ) (a b d e f : ℕ) :
    histogramFunctional F (MvPolynomial.C c * (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b *
      MvPolynomial.X 2 ^ d * MvPolynomial.X 3 ^ e * MvPolynomial.X 4 ^ f)) = c * F a b d e f := by
  have h := histogram_prod F ![a, b, d, e, f]
  rw [Fin.prod_univ_five] at h
  rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
  exact congrArg (c * ·) h

private theorem five_term_expansion {R : Type*} [CommSemiring R] (M : ℕ) (a b c d e : R) :
    (a + b + c + d + e) ^ M = ∑ n ∈ range (M + 1), ∑ r ∈ range (n + 1), ∑ x ∈ range (r + 1),
      ∑ y ∈ range (n - r + 1), ((M.choose n * n.choose r * r.choose x * (n - r).choose y : ℕ) : R) *
        (a ^ x * b ^ (r - x) * c ^ y * d ^ (n - r - y) * e ^ (M - n)) := by
  rw [add_pow]
  refine sum_congr rfl fun n _ => ?_
  rw [add_assoc (a + b), add_pow, sum_mul, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [add_pow, add_pow, sum_mul_sum, sum_mul, sum_mul, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul, sum_mul, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  push_cast
  ring

/-- Second margin `q = x + y` instead of the third cell `y`. -/
private theorem margin_reindex (n r : ℕ) (hr : r ≤ n) (G : ℕ → ℕ → ℝ) :
    ∑ x ∈ range (r + 1), ∑ y ∈ range (n - r + 1), G x y =
      ∑ q ∈ range (n + 1), ∑ x ∈ fisherCellSupport n r q, G x (q - x) := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨p.1 + p.2, p.1⟩) (fun p => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [mem_sigma, Finset.mem_range, fisherCellSupport, mem_filter] at h ⊢
    omega
  · rintro ⟨q, x⟩ h
    simp only [mem_sigma, Finset.mem_range, fisherCellSupport, mem_filter] at h ⊢
    omega
  · rintro ⟨x, y⟩ _
    simp
  · rintro ⟨q, x⟩ h
    simp only [mem_sigma, Finset.mem_range, fisherCellSupport, mem_filter] at h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨x, y⟩ _
    simp

private theorem histogram_sum (M : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ v : Fin M → Fin 5, F (wordCount v 0) (wordCount v 1) (wordCount v 2) (wordCount v 3) (wordCount v 4) =
      ∑ n ∈ range (M + 1), ∑ r ∈ range (n + 1), ∑ q ∈ range (n + 1), ∑ x ∈ fisherCellSupport n r q,
        (M.choose n : ℝ) * (n.choose r : ℝ) * ((r.choose x : ℝ) * ((n - r).choose (q - x) : ℝ)) *
          F x (r - x) (q - x) (n + x - r - q) (M - n) := by
  simp_rw [← histogram_word F]
  rw [← map_sum, ← Fintype.sum_pow (fun a : Fin 5 => (MvPolynomial.X a : MvPolynomial (Fin 5) ℝ)) M,
    Fin.sum_univ_five, five_term_expansion]
  simp only [map_sum]
  refine sum_congr rfl fun n _ => sum_congr rfl fun r hr => ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
  rw [margin_reindex n r hrn]
  refine sum_congr rfl fun q _ => sum_congr rfl fun x hx => ?_
  have hx' : x ≤ q ∧ x ≤ r ∧ r + q ≤ n + x := by
    simp only [fisherCellSupport, mem_filter, Finset.mem_range] at hx
    omega
  rw [show n - r - (q - x) = n + x - r - q by omega]
  rw [← map_natCast (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 5) ℝ), histogram_five]
  push_cast
  ring

end Histogram

/-- Pure histogram enumeration, with an arbitrary function of the five counts.
This is the remaining combinatorial input: there are
`choose M n * choose n r * choose r x * choose (n-r) (q-x)` words
with the indicated table. There are no probability weights or test thresholds here. -/
private lemma fisher_five_cell_histogram_aux
    (M : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ v : Fin M → Fin 5,
      F (count v {0}) (count v {1}) (count v {2}) (count v {3}) (count v {4})) =
      ∑ g : Fin (Fintype.card (FisherMarginIndex M)),
        ∑ x ∈ fisherCellSupport (fisherMarginN g) (fisherMarginR g) (fisherMarginQ g),
          (M.choose (fisherMarginN g) : ℝ) *
            ((fisherMarginN g).choose (fisherMarginR g) : ℝ) *
            fisherCellCoeff (fisherMarginN g) (fisherMarginR g) (fisherMarginQ g) x *
            F x (fisherMarginR g - x) (fisherMarginQ g - x)
              (fisherMarginN g + x - fisherMarginR g - fisherMarginQ g)
              (M - fisherMarginN g) := by
  classical
  have hw : ∀ (v : Fin M → Fin 5) (a : Fin 5), count v {a} = wordCount v a := by
    intro v a
    unfold count wordCount
    congr 1
    ext m
    simp
  simp_rw [hw]
  let H : FisherMarginIndex M → ℝ := fun p =>
    ∑ x ∈ fisherCellSupport p.1.val p.2.1.val p.2.2.val,
      (M.choose p.1.val : ℝ) * (p.1.val.choose p.2.1.val : ℝ) *
        fisherCellCoeff p.1.val p.2.1.val p.2.2.val x *
        F x (p.2.1.val - x) (p.2.2.val - x) (p.1.val + x - p.2.1.val - p.2.2.val) (M - p.1.val)
  refine Eq.trans ?_ ((fisherMarginIndex M).sum_comp H).symm
  rw [histogram_sum M F, Fintype.sum_sigma, Finset.sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_range]
  rfl

/-- The weighted counting identity follows from histogram enumeration. -/
private lemma fisher_five_cell_counting_aux
    (M : ℕ) (p : Fin 4 → ℝ) (π α : ℝ) :
    let G := Fintype.card (FisherMarginIndex M)
    let n : Fin G → ℕ := fun g => fisherMarginN (M := M) g
    let r : Fin G → ℕ := fun g => fisherMarginR (M := M) g
    let q : Fin G → ℕ := fun g => fisherMarginQ (M := M) g
    let s : Fin G → Finset ℕ := fun g => fisherCellSupport (n g) (r g) (q g)
    let c : Fin G → ℕ → ℝ := fun g x => fisherCellCoeff (n g) (r g) (q g) x
    (∑ v ∈ Finset.univ.filter (fun v : Fin M → Fin 5 => fisherSequenceP v ≤ α),
      ∏ m, fisherFiveProb p π (v m)) =
      ∑ g : Fin G,
        ∑ x ∈ (s g).filter (fun x =>
          (∑ z ∈ (s g).filter (fun z => z ≤ x), c g z) /
            (∑ z ∈ s g, c g z) ≤ α),
          fisherMarginFactor (M := M) π g * c g x *
            fisherCellWeight p (n g) (r g) (q g) x := by
  classical
  dsimp only
  let W : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a b c d e =>
    (π * p 0) ^ a * (π * p 1) ^ b * (π * p 2) ^ c *
      (π * p 3) ^ d * (1 - π) ^ e
  let F : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a b c d e =>
    if fisherP a b c d ≤ α then W a b c d e else 0
  have hword (v : Fin M → Fin 5) :
      (∏ m, fisherFiveProb p π (v m)) =
        W (count v {0}) (count v {1}) (count v {2}) (count v {3}) (count v {4}) := by
    simpa [count, fisherFiveProb, W] using
      (fisher_five_product Finset.univ v (fisherFiveProb p π))
  calc
    _ = ∑ v : Fin M → Fin 5,
        F (count v {0}) (count v {1}) (count v {2}) (count v {3}) (count v {4}) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v hv
      simp only [F, fisherSequenceP, hword]
    _ = _ := fisher_five_cell_histogram_aux M F
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x hx
      have hstat :=
        fisherP_reconstructed_eq_supportCDF
          (fisherMarginN g) (fisherMarginR g) (fisherMarginQ g) x
          (fisherMarginR_le g) (fisherMarginQ_le g) hx
      dsimp only [F]
      rw [hstat]
      split_ifs with h
      · dsimp only [W]
        rw [fisher_detected_weight p π
          (fisherMarginN g) (fisherMarginR g) (fisherMarginQ g) x hx]
        dsimp only [fisherMarginFactor]
        ring
      · simp

/-- The fixed-margin formula for arbitrary measurable binary events and independent detection. -/
private lemma fisher_fixed_margin_formula_aux
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {M : ℕ}
    (hM : 0 < M)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (A B : Set X) (D : Set Y)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hD : MeasurableSet D) :
    let p := fisherCellProb μ A B
    let π := ν.real D
    let G := Fintype.card (FisherMarginIndex M)
    let n : Fin G → ℕ := fun g => fisherMarginN (M := M) g
    let r : Fin G → ℕ := fun g => fisherMarginR (M := M) g
    let q : Fin G → ℕ := fun g => fisherMarginQ (M := M) g
    let s : Fin G → Finset ℕ := fun g => fisherCellSupport (n g) (r g) (q g)
    let c : Fin G → ℕ → ℝ := fun g x => fisherCellCoeff (n g) (r g) (q g) x
    ∀ α : ℝ,
      (Measure.pi fun _ : Fin M => μ.prod ν).real
        {x | fisherP
          (count x ((Prod.snd ⁻¹' D) ∩ Prod.fst ⁻¹' (A ∩ B)))
          (count x ((Prod.snd ⁻¹' D) ∩ Prod.fst ⁻¹' (A \ B)))
          (count x ((Prod.snd ⁻¹' D) ∩ Prod.fst ⁻¹' (B \ A)))
          (count x ((Prod.snd ⁻¹' D) ∩ Prod.fst ⁻¹' (A ∪ B)ᶜ)) ≤ α} =
        ∑ g : Fin G,
          ∑ x ∈ (s g).filter (fun x =>
            (∑ z ∈ (s g).filter (fun z => z ≤ x), c g z) /
              (∑ z ∈ s g, c g z) ≤ α),
            fisherMarginFactor (M := M) π g * c g x *
              fisherCellWeight p (n g) (r g) (q g) x := by
  classical
  dsimp only
  intro α
  calc
    _ = ∑ v ∈ Finset.univ.filter
          (fun v : Fin M → Fin 5 => fisherSequenceP v ≤ α),
        ∏ m, fisherFiveProb (fisherCellProb μ A B) (ν.real D) (v m) := by
      have h :=
        fisher_finite_sequence_formula (M := M) (μ.prod ν)
          (fisherTraceCell A B D)
          (fisherTraceCell_measurable_fiber A B D hA hB hD)
          (fun v => fisherSequenceP v ≤ α)
      simpa only [fisherSequenceP_trace,
        fisherTraceCell_prob μ ν A B D hD] using h
    _ = _ :=
      fisher_five_cell_counting_aux M (fisherCellProb μ A B) (ν.real D) α

/-- Grouping the four contact cells with independent detection. -/
private lemma fisher_cell_grouping_aux {N d M : ℕ} (hM : 0 < M)
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin N → Bool)) [IsProbabilityMeasure ν] (R : ℝ) (t : Fin 3 → Fin N) :
    let p := fisherCellProb μ
      (tripletEvent (d := d) R t 0) (tripletEvent (d := d) R t 1)
    ∃ (G : ℕ) (s : Fin G → Finset ℕ)
      (n r q : Fin G → ℕ) (k : Fin G → ℝ),
      let c : Fin G → ℕ → ℝ := fun g x => fisherCellCoeff (n g) (r g) (q g) x
      let a : Fin G → ℕ → ℝ := fun g x =>
        k g * c g x * fisherCellWeight p (n g) (r g) (q g) x
      (∀ g, 0 ≤ k g) ∧
      (∀ g, ∀ x ∈ s g, x ≤ r g ∧ x ≤ q g ∧ r g + q g ≤ n g + x) ∧
      (∀ g, 0 < ∑ x ∈ s g, c g x) ∧
      (∑ g : Fin G, ∑ x ∈ s g, a g x) = 1 ∧
      (∀ α : ℝ,
        (Measure.pi fun _ : Fin M => μ.prod ν).real {x | tripletP R t x ≤ α} =
          ∑ g : Fin G,
            ∑ x ∈ (s g).filter (fun x =>
              (∑ z ∈ (s g).filter (fun z => z ≤ x), c g z) /
                (∑ z ∈ s g, c g z) ≤ α), a g x) := by
  classical
  let A := tripletEvent (d := d) R t 0
  let B := tripletEvent (d := d) R t 1
  let D : Set (Fin N → Bool) := {b | ∀ s : Fin 3, b (t s) = true}
  let p := fisherCellProb μ A B
  let π := ν.real D
  let G := Fintype.card (FisherMarginIndex M)
  let n : Fin G → ℕ := fun g => fisherMarginN (M := M) g
  let r : Fin G → ℕ := fun g => fisherMarginR (M := M) g
  let q : Fin G → ℕ := fun g => fisherMarginQ (M := M) g
  let s : Fin G → Finset ℕ := fun g => fisherCellSupport (n g) (r g) (q g)
  let k : Fin G → ℝ := fun g => fisherMarginFactor (M := M) π g
  let c : Fin G → ℕ → ℝ := fun g x => fisherCellCoeff (n g) (r g) (q g) x
  let a : Fin G → ℕ → ℝ := fun g x =>
    k g * c g x * fisherCellWeight p (n g) (r g) (q g) x
  have hA : MeasurableSet A := by
    change MeasurableSet {r : Config N d | ‖r (t 0) - r (t 1)‖ ≤ R}
    exact measurableSet_le (by fun_prop) measurable_const
  have hB : MeasurableSet B := by
    change MeasurableSet {r : Config N d | ‖r (t 1) - r (t 2)‖ ≤ R}
    exact measurableSet_le (by fun_prop) measurable_const
  have hD : MeasurableSet D := by
    have hD_eq :
        D = ⋂ s : Fin 3, {b : Fin N → Bool | b (t s) = true} := by
      ext b
      simp only [D, Set.mem_setOf_eq, Set.mem_iInter]
    rw [hD_eq]
    apply MeasurableSet.iInter
    intro s
    exact measurableSet_eq_fun (measurable_pi_apply (t s)) measurable_const
  have hπ : 0 ≤ π := ENNReal.toReal_nonneg
  have hπc : 0 ≤ 1 - π := by
    have hπ1 : π ≤ 1 := measureReal_le_one
    linarith only [hπ1]
  have hk (g : Fin G) : 0 ≤ k g := by
    dsimp only [k, fisherMarginFactor]
    positivity
  have hfeas (g : Fin G) (x : ℕ) (hx : x ∈ s g) :
      x ≤ r g ∧ x ≤ q g ∧ r g + q g ≤ n g + x := by
    have hx' : x ∈ fisherCellSupport (n g) (r g) (q g) := hx
    have h := Finset.mem_filter.mp hx'
    have hxq := Finset.mem_range.mp h.1
    exact ⟨h.2.1, by omega, h.2.2⟩
  have hC (g : Fin G) : 0 < ∑ x ∈ s g, c g x := by
    exact fisherCellSupport_sum_pos (n g) (r g) (q g)
      (fisherMarginR_le (M := M) g) (fisherMarginQ_le (M := M) g)
  have hformula :=
    fisher_fixed_margin_formula_aux hM μ ν A B D hA hB hD
  dsimp only at hformula
  have hlaw (α : ℝ) :
      (Measure.pi fun _ : Fin M => μ.prod ν).real {x | tripletP R t x ≤ α} =
        ∑ g : Fin G,
          ∑ x ∈ (s g).filter (fun x =>
            (∑ z ∈ (s g).filter (fun z => z ≤ x), c g z) /
              (∑ z ∈ s g, c g z) ≤ α), a g x := by
    exact hformula α
  have htail (g : Fin G) (x : ℕ) :
      (∑ z ∈ (s g).filter (fun z => z ≤ x), c g z) /
        (∑ z ∈ s g, c g z) ≤ 1 := by
    apply (div_le_one (hC g)).2
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      exact (Finset.mem_filter.mp hz).1
    · intro z hz hnot
      dsimp only [c, fisherCellCoeff]
      positivity
  have hfull (g : Fin G) :
      (s g).filter (fun x =>
        (∑ z ∈ (s g).filter (fun z => z ≤ x), c g z) /
          (∑ z ∈ s g, c g z) ≤ (1 : ℝ)) = s g := by
    ext x
    constructor
    · intro hx
      exact (Finset.mem_filter.mp hx).1
    · intro hx
      exact Finset.mem_filter.mpr ⟨hx, htail g x⟩
  have hall :
      {x : Fin M → Trace N d | tripletP R t x ≤ (1 : ℝ)} = Set.univ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    unfold tripletP
    exact (fisherP_mem _ _ _ _).2
  have hmass : (∑ g : Fin G, ∑ x ∈ s g, a g x) = 1 := by
    have h := hlaw 1
    rw [hall] at h
    simp only [hfull] at h
    have hu : (Measure.pi fun _ : Fin M => μ.prod ν).real Set.univ = 1 := by
      simp
    rw [hu] at h
    exact h.symm
  refine ⟨G, s, n, r, q, k, ?_⟩
  dsimp only
  exact ⟨hk, hfeas, hC, hmass, hlaw⟩

/-- Finite decomposition into fixed-margin groups, with the null cross-product inequality. -/
private lemma fisher_cell_decomposition_aux {N d M : ℕ} (hM : 0 < M)
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin N → Bool)) [IsProbabilityMeasure ν] (R : ℝ) (t : Fin 3 → Fin N)
    (hnull : pairProb μ (t 0) (t 1) R * pairProb μ (t 1) (t 2) R ≤
      wedgeProb μ (t 0) (t 1) (t 2) R R) :
    ∃ (p : Fin 4 → ℝ) (G : ℕ) (s : Fin G → Finset ℕ)
      (n r q : Fin G → ℕ) (k : Fin G → ℝ),
      let c : Fin G → ℕ → ℝ := fun g x => fisherCellCoeff (n g) (r g) (q g) x
      let a : Fin G → ℕ → ℝ := fun g x =>
        k g * c g x * fisherCellWeight p (n g) (r g) (q g) x
      (∀ i, 0 ≤ p i) ∧
      p 1 * p 2 ≤ p 0 * p 3 ∧
      (∀ g, 0 ≤ k g) ∧
      (∀ g, ∀ x ∈ s g, x ≤ r g ∧ x ≤ q g ∧ r g + q g ≤ n g + x) ∧
      (∀ g, 0 < ∑ x ∈ s g, c g x) ∧
      (∑ g : Fin G, ∑ x ∈ s g, a g x) = 1 ∧
      (∀ α : ℝ,
        (Measure.pi fun _ : Fin M => μ.prod ν).real {x | tripletP R t x ≤ α} =
          ∑ g : Fin G,
            ∑ x ∈ (s g).filter (fun x =>
              (∑ z ∈ (s g).filter (fun z => z ≤ x), c g z) /
                (∑ z ∈ s g, c g z) ≤ α), a g x) := by
  let A := tripletEvent (d := d) R t 0
  let B := tripletEvent (d := d) R t 1
  let p := fisherCellProb μ A B
  have hA : MeasurableSet A := by
    change MeasurableSet {r : Config N d | ‖r (t 0) - r (t 1)‖ ≤ R}
    exact measurableSet_le (by fun_prop) measurable_const
  have hB : MeasurableSet B := by
    change MeasurableSet {r : Config N d | ‖r (t 1) - r (t 2)‖ ≤ R}
    exact measurableSet_le (by fun_prop) measurable_const
  have hp : ∀ i, 0 ≤ p i :=
    (fisherCellProb_spec μ A B hA hB).1
  have hpq : p 1 * p 2 ≤ p 0 * p 3 :=
    (fisherCellProb_cross μ A B hA hB).mp hnull
  obtain ⟨G, s, n, r, q, k, hgroup⟩ :=
    fisher_cell_grouping_aux hM μ ν R t
  dsimp only at hgroup
  refine ⟨p, G, s, n, r, q, k, ?_⟩
  dsimp only
  exact ⟨hp, hpq, hgroup⟩

/-- The finite-cell conditioning argument for a positive sample size
and a significance threshold strictly between zero and one. -/
private lemma fisher_exact_interior_aux {N d M : ℕ} (hM : 0 < M)
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin N → Bool)) [IsProbabilityMeasure ν] (R : ℝ) (t : Fin 3 → Fin N)
    (hnull : pairProb μ (t 0) (t 1) R * pairProb μ (t 1) (t 2) R ≤
      wedgeProb μ (t 0) (t 1) (t 2) R R) (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin M => μ.prod ν).real {x | tripletP R t x ≤ α} ≤ α := by
  classical
  obtain ⟨p, G, s, n, r, q, k, hmodel⟩ :=
    fisher_cell_decomposition_aux hM μ ν R t hnull
  dsimp only at hmodel
  rcases hmodel with ⟨hp, hpq, hk, hfeas, hC, hmass, hlaw⟩
  let c : Fin G → ℕ → ℝ := fun g x => fisherCellCoeff (n g) (r g) (q g) x
  let W : Fin G → ℕ → ℝ := fun g x => fisherCellWeight p (n g) (r g) (q g) x
  let a : Fin G → ℕ → ℝ := fun g x => k g * c g x * W g x
  have hc_nonneg (g : Fin G) (x : ℕ) : 0 ≤ c g x := by
    dsimp only [c, fisherCellCoeff]
    positivity
  have hW_nonneg (g : Fin G) (x : ℕ) : 0 ≤ W g x := by
    have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    have h3 := hp 3
    dsimp only [W, fisherCellWeight]
    positivity
  have ha_nonneg (g : Fin G) (x : ℕ) : 0 ≤ a g x :=
    mul_nonneg (mul_nonneg (hk g) (hc_nonneg g x)) (hW_nonneg g x)
  have hcross (g : Fin G) (x : ℕ) (hx : x ∈ s g)
      (z : ℕ) (hz : z ∈ s g) (hxz : x ≤ z) :
      a g x * c g z ≤ c g x * a g z := by
    have hW : W g x ≤ W g z :=
      fisherCellWeight_mono p hp hpq (n g) (r g) (q g) x z hxz
        (hfeas g z hz).1 (hfeas g z hz).2.1 (hfeas g x hx).2.2
    have hfactor : 0 ≤ k g * c g x * c g z :=
      mul_nonneg (mul_nonneg (hk g) (hc_nonneg g x)) (hc_nonneg g z)
    calc
      a g x * c g z = (k g * c g x * c g z) * W g x := by
        dsimp only [a]
        ring
      _ ≤ (k g * c g x * c g z) * W g z :=
        mul_le_mul_of_nonneg_left hW hfactor
      _ = c g x * a g z := by
        dsimp only [a]
        ring
  have hmass' : (∑ g : Fin G, ∑ x ∈ s g, a g x) = 1 := hmass
  have hlaw' (β : ℝ) :
      (Measure.pi fun _ : Fin M => μ.prod ν).real {x | tripletP R t x ≤ β} =
        ∑ g : Fin G,
          ∑ x ∈ (s g).filter (fun x =>
            (∑ z ∈ (s g).filter (fun z => z ≤ x), c g z) /
              (∑ z ∈ s g, c g z) ≤ β), a g x :=
    hlaw β
  have hgroup (g : Fin G) :
      (∑ x ∈ (s g).filter (fun x =>
        (∑ z ∈ (s g).filter (fun z => z ≤ x), c g z) /
          (∑ z ∈ s g, c g z) ≤ α), a g x) ≤
        α * ∑ x ∈ s g, a g x :=
    finite_lower_tail_bound (s g) (a g) (c g)
      (fun x _ => ha_nonneg g x) (hC g)
      (fun x hx z hz hxz => hcross g x hx z hz hxz) α (le_of_lt hα.1)
  rw [hlaw' α]
  calc
    (∑ g : Fin G,
        ∑ x ∈ (s g).filter (fun x =>
          (∑ z ∈ (s g).filter (fun z => z ≤ x), c g z) /
            (∑ z ∈ s g, c g z) ≤ α), a g x) ≤
        ∑ g : Fin G, α * ∑ x ∈ s g, a g x :=
      Finset.sum_le_sum fun g _ => hgroup g
    _ = α * (∑ g : Fin G, ∑ x ∈ s g, a g x) := by
      simp only [Finset.mul_sum]
    _ = α := by rw [hmass', mul_one]

/-- **Theorem 6(1), Fisher's exact test.** For `M` independent traces with law `μ ⊗ ν` (detection
independent of the conformation) and `𝒬_{j;ik} ≥ 1`, written without division as
`P_ij P_jk ≤ P_{j;ik}`, the one-sided `p`-value of the triplet satisfies `ℙ(p ≤ α) ≤ α`. -/
public theorem fisher_exact_proof {N d M : ℕ} (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin N → Bool)) [IsProbabilityMeasure ν] (R : ℝ) (t : Fin 3 → Fin N)
    (hnull : pairProb μ (t 0) (t 1) R * pairProb μ (t 1) (t 2) R ≤
      wedgeProb μ (t 0) (t 1) (t 2) R R) (α : ℝ) (hα : 0 ≤ α) :
    (Measure.pi fun _ : Fin M => μ.prod ν).real {x | tripletP R t x ≤ α} ≤ α := by
  by_cases hsmall : α ≤ 0
  · have hpos (x : Fin M → Trace N d) : 0 < tripletP R t x := by
      unfold tripletP
      exact (fisherP_mem _ _ _ _).1
    have hempty :
        {x : Fin M → Trace N d | tripletP R t x ≤ α} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact not_le_of_gt (lt_of_le_of_lt hsmall (hpos x))
    rw [hempty]
    simpa using hα
  by_cases hlarge : 1 ≤ α
  · exact le_trans measureReal_le_one hlarge
  by_cases hM : M = 0
  · subst M
    have hp (x : Fin 0 → Trace N d) : tripletP R t x = 1 := by
      have hc (A : Set (Trace N d)) : count x A = 0 := by
        unfold count
        apply Finset.card_eq_zero.mpr
        ext i
        exact Fin.elim0 i
      simpa only [tripletP, hc] using
        (show fisherP 0 0 0 0 = (1 : ℝ) by norm_num [fisherP])
    have hempty :
        {x : Fin 0 → Trace N d | tripletP R t x ≤ α} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, hp x, Set.mem_empty_iff_false, iff_false]
      exact hlarge
    rw [hempty]
    simpa using hα
  · exact fisher_exact_interior_aux (Nat.pos_of_ne_zero hM) μ ν R t hnull α
      ⟨lt_of_not_ge hsmall, lt_of_not_ge hlarge⟩

end ChromatinGCI
