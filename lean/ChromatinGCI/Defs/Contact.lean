-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Convex.Basic


/-! # Contact bodies, correlation and random dilation -/

open MeasureTheory Set

noncomputable section
namespace ChromatinGCI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonempty closed convex set symmetric about the origin. -/
@[expose] public def ContactBody (A : Set E) : Prop :=
  A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧ ∀ x ∈ A, -x ∈ A

variable [MeasurableSpace E]

/-- The two-set conclusion of the Gaussian correlation inequality, formulated
as a property of a measure so its preservation can be proved independently. -/
@[expose] public def Correlated (μ : Measure E) : Prop :=
  ∀ A B : Set E, ContactBody A → ContactBody B → μ.real A * μ.real B ≤ μ.real (A ∩ B)

/-- The distribution after multiplying by an independent positive scale. -/
@[expose] public def scaleMixture (ν : Measure (Ioi (0 : ℝ))) (μ : Measure E) : Measure E :=
  (ν.prod μ).map fun p => p.1.val • p.2

end ChromatinGCI
