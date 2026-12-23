-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic

/-! # Sample means and uniform resampling -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction

noncomputable section
namespace ChromatinGCI

variable {κ : Type*} [Fintype κ]

/-- The mean of a finite sample. -/
@[expose] public def sampleMean {M : ℕ} (y : Fin M → EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  (M : ℝ)⁻¹ • ∑ m, y m

public instance isProbabilityMeasure_resample (M : ℕ) :
    IsProbabilityMeasure (uniformOn (univ : Set (Fin M → Fin M))) :=
  isProbabilityMeasure_uniformOn (toFinite _) ⟨id, mem_univ _⟩

end ChromatinGCI
