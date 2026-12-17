-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Polymer
public import ChromatinGCI.Proofs.ScaleMixture

/-! # From the two-set Gaussian inequality to polymer contact probabilities -/

open MeasureTheory ProbabilityTheory Set

noncomputable section
namespace ChromatinGCI

variable {N d : ℕ}

/-- Changing coordinates transports the Euclidean formulation of Royen's
inequality to the configuration space, including singular Gaussian laws. -/
public theorem IsCenteredGaussian.correlated {γ : Measure (Config N d)}
    (hγ : IsCenteredGaussian γ) (royen : RoyenGCI) : Correlated γ := by
  let n := Module.finrank ℝ (Config N d)
  let e : Config N d ≃L[ℝ] Space n :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let L := e.toContinuousLinearMap
  have : IsGaussian γ := hγ.1
  have hmean : (∫ x, x ∂γ.map L) = 0 := by
    rw [integral_map L.continuous.measurable.aemeasurable (show AEStronglyMeasurable (fun x => x) (γ.map L) from aestronglyMeasurable_id)]
    exact (e.integral_comp_comm (μ := γ) (fun x => x)).trans (by rw [hγ.2, map_zero])
  have h := royen n (γ.map L) inferInstance hmean
  intro A B hA hB
  have HA := hA.preimage e.symm.toContinuousLinearMap
  have HB := hB.preimage e.symm.toContinuousLinearMap
  have hmap (C : Set (Config N d)) (hc : ContactBody C) :
      (γ.map L).real (e.symm.toContinuousLinearMap ⁻¹' C) = γ.real C := by
    rw [measureReal_def, Measure.map_apply L.continuous.measurable
      (hc.preimage e.symm.toContinuousLinearMap).2.1.measurableSet, preimage_preimage]
    simp [L, measureReal_def]
  have hr := h _ _ HA HB
  rw [hmap A hA, hmap B hB, ← preimage_inter, hmap _ (hA.inter hB)] at hr
  exact hr

public theorem body_contact (i j : Fin N) (B : Set (Space d)) (hB : ContactBody B) :
    ContactBody (contactEvent i j B) := by
  let L := (ContinuousLinearMap.proj i : Config N d →L[ℝ] Space d) -
    (ContinuousLinearMap.proj j : Config N d →L[ℝ] Space d)
  have e : contactEvent i j B = L ⁻¹' B := by
    ext r
    simp [contactEvent, L]
  rw [e]
  exact hB.preimage L

public theorem body_ball (i j : Fin N) (R : ℝ) (hR : 0 < R) :
    ContactBody (ballEvent (d := d) i j R) := by
  have hb : ContactBody (Metric.closedBall (0 : Space d) R) := by
    refine ⟨⟨0, Metric.mem_closedBall_self hR.le⟩, Metric.isClosed_closedBall,
      convex_closedBall _ _, ?_⟩
    intro x hx
    simpa using hx
  simpa [contactEvent, ballEvent, Metric.closedBall, dist_zero_right]
    using body_contact i j _ hb

variable [NeZero N] {μ : Measure (Config N d)}

public lemma diff_meas : Measurable (diffVec : Config N d → Config N d) := by
  unfold diffVec
  fun_prop

public lemma diff_contact (i j : Fin N) (B : Set (Space d)) :
    diffVec ⁻¹' contactEvent i j B = contactEvent i j B := by
  ext r
  simp [contactEvent, diffVec]

public lemma diff_ball (i j : Fin N) (R : ℝ) :
    diffVec ⁻¹' ballEvent (d := d) i j R = ballEvent i j R := by
  ext r
  simp [ballEvent, diffVec]

/-- The partition and product inequalities depend on the law of differences
alone. No distributional hypothesis is made on the common translation. -/
public theorem diff_partition {ι : Type*} [DecidableEq ι] [IsProbabilityMeasure μ]
    (hμ : Correlated (μ.map diffVec))
    (u v : ι → Fin N) (B : ι → Set (Space d)) (hB : ∀ i, ContactBody (B i))
    (s t : Finset ι) (hst : Disjoint s t) :
    let A := fun i => contactEvent (u i) (v i) (B i)
    μ.real (⋂ i ∈ s, A i) * μ.real (⋂ i ∈ t, A i) ≤ μ.real (⋂ i ∈ s ∪ t, A i) ∧
      (∏ i ∈ s ∪ t, μ.real (A i)) ≤ μ.real (⋂ i ∈ s, A i) * μ.real (⋂ i ∈ t, A i) := by
  let A := fun i => contactEvent (u i) (v i) (B i)
  let L := fun i => (ContinuousLinearMap.proj (u i) : Config N d →L[ℝ] Space d) -
    ContinuousLinearMap.proj (v i)
  have ha : ∀ i, ContactBody (A i) := fun i => body_contact _ _ _ (hB i)
  have hm (w : Finset ι) :
      (μ.map diffVec).real (⋂ i ∈ w, A i) = μ.real (⋂ i ∈ w, A i) := by
    rw [measureReal_def, Measure.map_apply diff_meas
      (ContactBody.biInter ha w).2.1.measurableSet]
    simp only [A, preimage_iInter, diff_contact, measureReal_def]
  have hi (i : ι) : (μ.map diffVec).real (A i) = μ.real (A i) := by
    rw [measureReal_def, Measure.map_apply diff_meas (ha i).2.1.measurableSet,
      diff_contact, measureReal_def]
  have h := hμ.partition L B hB s t hst
  change (μ.map diffVec).real (⋂ i ∈ s, A i) * (μ.map diffVec).real (⋂ i ∈ t, A i) ≤
      (μ.map diffVec).real (⋂ i ∈ s ∪ t, A i) ∧
    (∏ i ∈ s ∪ t, (μ.map diffVec).real (A i)) ≤
      (μ.map diffVec).real (⋂ i ∈ s, A i) * (μ.map diffVec).real (⋂ i ∈ t, A i) at h
  simp only [hm, hi] at h
  exact h

public theorem diff_triplet (hμ : Correlated (μ.map diffVec))
    (i j k : Fin N) (R S T : ℝ) (hR : 0 < R) (hS : 0 < S) (hT : 0 < T) :
    (0 < pairProb μ i j R → 0 < pairProb μ j k S → 1 ≤ coop μ i j k R S) ∧
    pairProb μ i j R * pairProb μ j k S * pairProb μ i k T ≤ cliqueProb μ i j k R S T := by
  have hu := body_ball (d := d) i j R hR
  have hv := body_ball (d := d) j k S hS
  have hw := body_ball (d := d) i k T hT
  have hm {A : Set (Config N d)} (h : ContactBody A) :
      (μ.map diffVec).real A = μ.real (diffVec ⁻¹' A) := by
    rw [measureReal_def, Measure.map_apply diff_meas h.2.1.measurableSet, measureReal_def]
  have h := hμ.wedge hu hv
  have hc := hμ.clique hu hv hw
  simp only [hm hu, hm hv, hm hw, hm (hu.inter hv), hm ((hu.inter hv).inter hw),
    preimage_inter, diff_ball] at h hc
  exact ⟨h, hc⟩

public theorem diff_scale_correlated (royen : RoyenGCI)
    (ν : Measure (Ioi (0 : ℝ))) [IsProbabilityMeasure ν] (γ : Measure (Config N d))
    (hγ : IsCenteredGaussian γ) (hd : μ.map diffVec = scaleMixture ν γ) :
    Correlated (μ.map diffVec) := by
  have : IsGaussian γ := hγ.1
  rw [hd]
  exact correlated_scaleMixture ν γ (hγ.correlated royen)

end ChromatinGCI
