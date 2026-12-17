-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Polymer

/-! # Concrete models named in the paper

The tethered collinear example of Theorem 2(4).
-/

open MeasureTheory ProbabilityTheory Set

noncomputable section
namespace ChromatinGCI

/-- The collinear landmarks `𝛍_1 = (-L,0,0)`, `𝛍_2 = 0`, `𝛍_3 = (+L,0,0)` (loci `0, 1, 2`). -/
@[expose] public def landmark (L : ℝ) : Fin 3 → Space 3 :=
  ![EuclideanSpace.single 0 (-L), 0, EuclideanSpace.single 0 L]

/-- The tethered law: `𝐫_m = 𝛍_m + ε 𝐳_m` with `𝐳_m` i.i.d. standard Gaussian in `ℝ³`. -/
@[expose] public def tetherLaw (L ε : ℝ) : Measure (Config 3 3) :=
  (Measure.pi fun _ : Fin 3 => stdGaussian (Space 3)).map fun z m => landmark L m + ε • z m

end ChromatinGCI
