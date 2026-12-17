-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Polymer
public import ChromatinGCI.Proofs.GCI
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Integral.Indicator

/-! # Reduction of closed symmetric convex sets to finite strip systems

Following Latała and Matlak, *Royen's proof of the Gaussian correlation inequality*,
reduce the geometric statement to Theorem 2 there. Every strip can be taken
to have threshold one. The approximation also works for degenerate measures. -/

open MeasureTheory ProbabilityTheory Set Filter Topology

noncomputable section
namespace ChromatinGCI.Royen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]

/-- Separation and second countability give one countable system of strips. -/
public theorem strips {K : Set E} (hk : ContactBody K) :
    ∃ f : ℕ → StrongDual ℝ E, K = ⋂ i, {x | |f i x| ≤ 1} := by
  let I := {L : StrongDual ℝ E // ∀ x ∈ K, |L x| ≤ 1}
  have : Nonempty I := ⟨⟨0, fun _ _ => by simp⟩⟩
  let U := fun L : I => {x | |L.val x| ≤ 1}
  have hU : (⋂ L : I, U L) = K := by
    ext x
    rw [mem_iInter]
    refine ⟨fun hx => ?_, fun hx L => L.property x hx⟩
    by_contra h
    obtain ⟨L, b, hL, hsep⟩ := geometric_hahn_banach_closed_point hk.2.2.1 hk.2.1 h
    have hb : 0 < b := by simpa using hL 0 hk.zero
    have hsup (y : E) (hy : y ∈ K) : |(b⁻¹ • L) y| ≤ 1 := by
      have ht := hL (-y) (hk.2.2.2 y hy)
      rw [map_neg] at ht
      rw [smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hb), inv_mul_le_iff₀ hb, mul_one]
      exact abs_le.mpr ⟨neg_le.mp ht.le, (hL y hy).le⟩
    have hc : |(b⁻¹ • L) x| ≤ 1 := hx ⟨b⁻¹ • L, hsup⟩
    rw [smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hb), inv_mul_le_iff₀ hb, mul_one] at hc
    exact hsep.not_ge ((le_abs_self _).trans hc)
  obtain ⟨k,hk'⟩ := eq_closed_inter_nat U fun L => isClosed_le L.val.continuous.abs continuous_const
  exact ⟨fun i => (k i).val, (hk'.trans hU).symm⟩

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

private def cut (f : ℕ → StrongDual ℝ E) (n : ℕ) := {x | ∀ i : Fin n, |f i x| ≤ 1}

omit [SecondCountableTopology E] in
private theorem cut_meas (f : ℕ → StrongDual ℝ E) (n : ℕ) : MeasurableSet (cut f n) := by
  have he : cut f n = ⋂ i : Fin n, {x | |f i x| ≤ 1} := by ext; simp [cut]
  rw [he]
  exact (isClosed_iInter fun i : Fin n => isClosed_le (f i).continuous.abs (continuous_const (y := (1:ℝ)))).measurableSet

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem cut_eventually {K : Set E} (f : ℕ → StrongDual ℝ E)
    (he : K = ⋂ i, {x | |f i x| ≤ 1}) (x : E) :
    ∀ᶠ n in atTop, x ∈ cut f n ↔ x ∈ K := by
  rw [he]
  simp only [mem_iInter, mem_ofPred_eq]
  by_cases h : ∀ i, |f i x| ≤ 1
  · exact Eventually.of_forall fun n => iff_of_true (fun i => h i.val) h
  obtain ⟨i,hi⟩ := not_forall.mp h
  filter_upwards [eventually_gt_atTop i] with n hn
  exact iff_of_false (fun hx => hi (hx ⟨i,hn⟩)) h

/-- It suffices to establish correlation for two finite lists of equal length
of linear strips, without any nonsingularity or general-position condition. -/
public theorem of_finite_strips
    (hs : ∀ (n : ℕ) (f g : Fin n → StrongDual ℝ E),
      μ.real {x | ∀ i, |f i x| ≤ 1} * μ.real {x | ∀ i, |g i x| ≤ 1} ≤
        μ.real ({x | ∀ i, |f i x| ≤ 1} ∩ {x | ∀ i, |g i x| ≤ 1})) :
    Correlated μ := by
  intro K L hk hl
  obtain ⟨f,hf⟩ := strips hk
  obtain ⟨g,hg⟩ := strips hl
  have ht (A : Set E) (As : ℕ → Set E) (hA : MeasurableSet A)
      (hAs : ∀ n, MeasurableSet (As n)) (he : ∀ x, ∀ᶠ n in atTop, x ∈ As n ↔ x ∈ A) :
      Tendsto (fun n => μ.real (As n)) atTop (𝓝 (μ.real A)) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ A)).comp
      (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ hA hAs (ae_of_all μ he))
  have hK := ht K (cut f) hk.2.1.measurableSet (cut_meas f) (cut_eventually f hf)
  have hL := ht L (cut g) hl.2.1.measurableSet (cut_meas g) (cut_eventually g hg)
  have hKL := ht (K ∩ L) (fun n => cut f n ∩ cut g n) (hk.inter hl).2.1.measurableSet
    (fun n => (cut_meas f n).inter (cut_meas g n))
    (fun x => ((cut_eventually f hf x).and (cut_eventually g hg x)).mono
      fun _ h => and_congr h.1 h.2)
  exact le_of_tendsto_of_tendsto (hK.mul hL) hKL
    (Eventually.of_forall fun n => hs n (fun i => f i) (fun i => g i))

end ChromatinGCI.Royen
