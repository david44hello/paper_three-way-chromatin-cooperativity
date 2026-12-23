-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Main.Fisher
public import ChromatinGCI.Main.BenjaminiYekutieli

/-! # Theorem 6(1): the false discovery rate of the triplet scan -/

open MeasureTheory ProbabilityTheory Set Filter Topology

noncomputable section
namespace ChromatinGCI

private lemma scan_measurable_count {X : Type*} [MeasurableSpace X]
    {M : ℕ} {A : Set X} (hA : MeasurableSet A) :
    Measurable (fun x : Fin M → X => count x A) := by
  classical
  have hfin (s : Finset (Fin M)) :
      Measurable (fun x : Fin M → X =>
        (s.filter fun m => x m ∈ A).card) := by
    induction s using Finset.induction_on with
    | empty =>
        simpa using
          (measurable_const :
            Measurable (fun _ : Fin M → X => (0 : ℕ)))
    | @insert a s ha hs =>
        have hmem : MeasurableSet {x : Fin M → X | x a ∈ A} :=
          hA.preimage (measurable_pi_apply a)
        have hstep : Measurable (fun x : Fin M → X =>
            if x a ∈ A then (s.filter fun m => x m ∈ A).card + 1
            else (s.filter fun m => x m ∈ A).card) :=
          (hs.add measurable_const).ite hmem hs
        convert hstep using 1
        funext x
        by_cases hx : x a ∈ A <;>
          simp [Finset.filter_insert, hx, Finset.mem_filter, ha]
  simpa only [count] using hfin Finset.univ

private lemma scan_measurable_ball {N d : ℕ} (i j : Fin N) (R : ℝ) :
    MeasurableSet (ballEvent (d := d) i j R) := by
  change MeasurableSet {r : Config N d | ‖r i - r j‖ ≤ R}
  have hcont : Continuous (fun r : Config N d => ‖r i - r j‖) :=
    ((continuous_apply i).sub (continuous_apply j)).norm
  exact (isClosed_le hcont continuous_const).measurableSet

private lemma scan_measurable_detected {N d : ℕ} (t : Fin 3 → Fin N) :
    MeasurableSet (detected (d := d) t) := by
  have hcoord (s : Fin 3) :
      MeasurableSet {x : Trace N d | x.2 (t s) = true} :=
    (measurableSet_singleton true).preimage
      ((measurable_pi_apply (t s)).comp measurable_snd)
  have heq : detected (d := d) t =
      ⋂ s : Fin 3, {x : Trace N d | x.2 (t s) = true} := by
    ext x
    simp [detected]
  rw [heq]
  exact MeasurableSet.iInter hcoord

/-- Any real-valued function of four measurable natural-number statistics is measurable. -/
private lemma scan_measurable_nat4 {Ω : Type*} [MeasurableSpace Ω]
    (F : ℕ → ℕ → ℕ → ℕ → ℝ)
    {f₁ f₂ f₃ f₄ : Ω → ℕ}
    (h₁ : Measurable f₁) (h₂ : Measurable f₂)
    (h₃ : Measurable f₃) (h₄ : Measurable f₄) :
    Measurable (fun x => F (f₁ x) (f₂ x) (f₃ x) (f₄ x)) := by
  have hF : Measurable (fun c : ℕ × ℕ × ℕ × ℕ =>
      F c.1 c.2.1 c.2.2.1 c.2.2.2) :=
    Measurable.of_discrete
  exact hF.comp (h₁.prodMk (h₂.prodMk (h₃.prodMk h₄)))

set_option maxHeartbeats 2000000 in
private lemma scan_measurable_tripletP {N d M : ℕ}
    (R : ℝ) (t : Fin 3 → Fin N) :
    Measurable (fun x : Fin M → Trace N d => tripletP R t x) := by
  classical
  have hd : MeasurableSet (detected (d := d) t) :=
    scan_measurable_detected t
  have hA : MeasurableSet (tripletEvent (d := d) R t 0) := by
    simpa [tripletEvent] using
      (scan_measurable_ball (d := d) (t 0) (t 1) R)
  have hB : MeasurableSet (tripletEvent (d := d) R t 1) := by
    simpa [tripletEvent] using
      (scan_measurable_ball (d := d) (t 1) (t 2) R)
  dsimp only [tripletP]
  exact scan_measurable_nat4 (Ω := Fin M → Trace N d) fisherP
    (scan_measurable_count (M := M)
      (hd.inter ((hA.inter hB).preimage measurable_fst)))
    (scan_measurable_count (M := M)
      (hd.inter ((hA.diff hB).preimage measurable_fst)))
    (scan_measurable_count (M := M)
      (hd.inter ((hB.diff hA).preimage measurable_fst)))
    (scan_measurable_count (M := M)
      (hd.inter ((hA.union hB).compl.preimage measurable_fst)))

/-- **Theorem 6(1), the scan.** The Benjamini–Yekutieli procedure at level `q`, applied to Fisher's
`p`-values of a finite family of triplets, has false discovery rate at most `q |H₀| / m`. Here `H₀`
is any set of triplets of the family with `𝒬_{j;ik} ≥ 1`, written as `P_ij P_jk ≤ P_{j;ik}`, and only rejections in `H₀` count as false. -/
public theorem triplet_fdr_proof {N d M : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ] (ν : Measure (Fin N → Bool))
    [IsProbabilityMeasure ν] (R : ℝ) (t : ι → Fin 3 → Fin N) (H₀ : Finset ι)
    (hnull : ∀ s ∈ H₀, pairProb μ (t s 0) (t s 1) R * pairProb μ (t s 1) (t s 2) R ≤
      wedgeProb μ (t s 0) (t s 1) (t s 2) R R) (q : ℝ) (hq : 0 ≤ q) :
    Integrable (fun x => falseProp q (fun s => tripletP R (t s) x) H₀)
        (Measure.pi fun _ : Fin M => μ.prod ν) ∧
      ∫ x, falseProp q (fun s => tripletP R (t s) x) H₀ ∂(Measure.pi fun _ : Fin M => μ.prod ν) ≤
        q * H₀.card / Fintype.card ι := by
  exact benjamini_yekutieli_proof
    (Measure.pi fun _ : Fin M => μ.prod ν)
    (fun s x => tripletP R (t s) x)
    (fun s => scan_measurable_tripletP R (t s))
    H₀
    (fun s hs α hα =>
      fisher_exact_proof μ ν R (t s) (hnull s hs) α hα)
    q hq

end ChromatinGCI
