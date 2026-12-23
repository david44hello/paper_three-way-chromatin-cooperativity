-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Proofs.Kissing.Sphere

/-! # The kissing number of three-dimensional space

At most twelve unit vectors of `ℝ³` have pairwise distances of at least one. The proof follows
Musin, in the formalization of Marek Wrzos, with polynomial certificates that the kernel checks. -/

namespace ChromatinGCI

public theorem kissingThree_proof : KissingThree := by
  intro s hnorm hsep
  exact Kissing3D.kissingBound3 s hnorm fun x hx y hy hxy => by
    rw [dist_eq_norm]
    exact hsep x hx y hy hxy

end ChromatinGCI
