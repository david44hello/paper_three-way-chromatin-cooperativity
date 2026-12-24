-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Theorem 3: the `𝟏^⊥` spectral diagnostic `λ_min^⊥`

Kernel of the double-centered matrix, the `𝟏^⊥` form of positive semidefiniteness,
concavity of `λ_min^⊥`, and Jensen's inequality for it.
-/

open MeasureTheory Set Matrix

noncomputable section
namespace ChromatinGCI

/-- The index set of `λ_min^⊥`: unit vectors orthogonal to `𝟏`. -/
public abbrev PerpUnit (N : ℕ) : Type := {u : Fin N → ℝ // ∑ i, u i = 0 ∧ ∑ i, u i ^ 2 = 1}

/-- Expansion of a quadratic form as a double sum. -/
public theorem quad_eq_sum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) :
    u ⬝ᵥ A.mulVec u = ∑ i, ∑ j, u i * u j * A i j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Coordinates of a unit vector are bounded by one. -/
public theorem abs_coord_le_one {N : ℕ} (u : Fin N → ℝ) (hu : ∑ i, u i ^ 2 = 1) (i : Fin N) :
    |u i| ≤ 1 := by
  have h : u i ^ 2 ≤ 1 := by
    rw [← hu]
    exact Finset.single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg (u j))
      (Finset.mem_univ i)
  exact (sq_le_one_iff_abs_le_one _).1 h

/-- `|uᵀ A u| ≤ ∑ |A_ij|` whenever all `|u_i| ≤ 1`. -/
public theorem abs_quad_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ)
    (hu : ∀ i, |u i| ≤ 1) : |u ⬝ᵥ A.mulVec u| ≤ ∑ i, ∑ j, |A i j| := by
  rw [quad_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul]
  have h1 := hu i
  have h2 := hu j
  have h3 := abs_nonneg (A i j)
  have h4 := abs_nonneg (u i)
  have h5 := abs_nonneg (u j)
  calc |u i| * |u j| * |A i j| ≤ 1 * 1 * |A i j| := by gcongr
    _ = |A i j| := by ring

/-- The family defining `λ_min^⊥(A)` is bounded below. -/
public theorem bddBelow_quad {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    BddBelow (range fun u : PerpUnit N => u.1 ⬝ᵥ A.mulVec u.1) := by
  refine ⟨-(∑ i, ∑ j, |A i j|), ?_⟩
  rintro _ ⟨u, rfl⟩
  exact (abs_le.1 (abs_quad_le A u.1 (abs_coord_le_one u.1 u.2.2))).1

/-- `λ_min^⊥(A) ≤ uᵀ A u` for every admissible `u`. -/
public theorem lamMinPerp_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (u : PerpUnit N) :
    lamMinPerp A ≤ u.1 ⬝ᵥ A.mulVec u.1 :=
  ciInf_le (bddBelow_quad A) u

/-- When there are no admissible `u` (`N ≤ 1`), `λ_min^⊥ = 0`. -/
public theorem lamMinPerp_of_isEmpty {N : ℕ} [IsEmpty (PerpUnit N)]
    (A : Matrix (Fin N) (Fin N) ℝ) : lamMinPerp A = 0 :=
  Real.iInf_of_isEmpty _

/-- `|λ_min^⊥(A)| ≤ ∑ |A_ij|`. -/
public theorem abs_lamMinPerp_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    |lamMinPerp A| ≤ ∑ i, ∑ j, |A i j| := by
  have hnn : 0 ≤ ∑ i, ∑ j, |A i j| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  rcases isEmpty_or_nonempty (PerpUnit N) with hE | hE
  · rw [lamMinPerp_of_isEmpty, abs_zero]
    exact hnn
  · refine abs_le.2 ⟨?_, ?_⟩
    · exact le_ciInf fun u => (abs_le.1 (abs_quad_le A u.1 (abs_coord_le_one u.1 u.2.2))).1
    · obtain ⟨u⟩ := hE
      exact (lamMinPerp_le A u).trans
        (abs_le.1 (abs_quad_le A u.1 (abs_coord_le_one u.1 u.2.2))).2

/-! ## Theorem 3(3): `G 𝟏 = 0` -/

/-- `H 𝟏 = 0`. -/
public theorem centering_mulVec_one (N : ℕ) : (centering N).mulVec (fun _ => 1) = 0 := by
  rw [centering, Matrix.sub_mulVec, Matrix.one_mulVec]
  funext i
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos i).ne'
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.zero_apply,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **Theorem 3(3).** `G(P) 𝟏 = 0`. -/
public theorem thm3_3_kernel_proof {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) :
    (doubleCenter D).mulVec (fun _ => 1) = 0 := by
  rw [doubleCenter, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, centering_mulVec_one,
    Matrix.mulVec_zero, smul_zero]

/-! ## Theorem 3(1): the `𝟏^⊥` form of `G ⪰ 0` -/

/-- For symmetric `G` with `G 𝟏 = 0`, the quadratic form is invariant under shifts along `𝟏`. -/
theorem quad_shift {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm)
    (h1 : G.mulVec (fun _ => 1) = 0) (x : Fin N → ℝ) (c : ℝ) :
    x ⬝ᵥ G.mulVec x = (x - c • (fun _ => (1 : ℝ))) ⬝ᵥ G.mulVec (x - c • (fun _ => (1 : ℝ))) := by
  have hv : (fun _ => (1 : ℝ)) ᵥ* G = 0 := by
    rw [← Matrix.mulVec_transpose, hG.eq, h1]
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, h1, smul_zero, sub_zero, sub_dotProduct,
    smul_dotProduct, Matrix.dotProduct_mulVec (fun _ => (1 : ℝ)), hv, zero_dotProduct,
    smul_zero, sub_zero]

/-- Nonnegativity on `𝟏^⊥` from `λ_min^⊥ ≥ 0`. -/
theorem quad_nonneg_of_perp {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (h0 : 0 ≤ lamMinPerp G) (y : Fin N → ℝ) (hy : ∑ i, y i = 0) :
    0 ≤ y ⬝ᵥ G.mulVec y := by
  set s : ℝ := ∑ i, y i ^ 2 with hs_def
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg (y i)
  by_cases hs : s = 0
  · have hy0 : y = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (y j))).1 hs i
        (Finset.mem_univ i)
      simpa using this
    simp [hy0]
  · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    set t : ℝ := Real.sqrt s with ht_def
    have htpos : 0 < t := Real.sqrt_pos.2 hspos
    have ht2 : t ^ 2 = s := Real.sq_sqrt hs0
    set u : Fin N → ℝ := t⁻¹ • y with hu_def
    have hyu : y = t • u := by
      rw [hu_def, smul_smul, mul_inv_cancel₀ htpos.ne', one_smul]
    have hu0 : ∑ i, u i = 0 := by
      simp [hu_def, ← Finset.mul_sum, hy]
    have hu1 : ∑ i, u i ^ 2 = 1 := by
      have : ∑ i, u i ^ 2 = (t ^ 2)⁻¹ * s := by
        simp [hu_def, mul_pow, ← Finset.mul_sum, hs_def, inv_pow]
      rw [this, ht2, inv_mul_cancel₀ hs]
    have hq : 0 ≤ u ⬝ᵥ G.mulVec u := h0.trans (lamMinPerp_le G ⟨u, hu0, hu1⟩)
    rw [hyu, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    positivity

/-- **Theorem 3(1), the `𝟏^⊥` form.** -/
public theorem thm3_1_perp_iff_proof {N : ℕ} (_hN : 2 ≤ N) (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm)
    (h1 : G.mulVec (fun _ => 1) = 0) :
    G.PosSemidef ↔ 0 ≤ lamMinPerp G := by
  constructor
  · intro hpsd
    refine Real.iInf_nonneg fun u => ?_
    simpa using hpsd.dotProduct_mulVec_nonneg u.1
  · intro h0
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.2 hG) fun x => ?_
    rw [star_trivial]
    set c : ℝ := (∑ i, x i) / N
    have hNc : (N : ℝ) * c = ∑ i, x i := by
      rcases Nat.eq_zero_or_pos N with hN | hN
      · subst hN
        simp
      · have : (N : ℝ) ≠ 0 := by positivity
        show (N : ℝ) * ((∑ i, x i) / N) = ∑ i, x i
        field_simp
    rw [quad_shift G hG h1 x c]
    refine quad_nonneg_of_perp G h0 _ ?_
    simp [Finset.sum_sub_distrib, hNc]

/-! ## Theorem 3(3): concavity and Jensen -/

/-- **Theorem 3(3).** `A ↦ λ_min^⊥(A)` is concave. -/
public theorem thm3_3_concave_proof {N : ℕ} (_hN : 2 ≤ N) :
    ConcaveOn ℝ (univ : Set (Matrix (Fin N) (Fin N) ℝ)) lamMinPerp := by
  refine ⟨convex_univ, fun A _ B _ a b ha hb _ => ?_⟩
  rcases isEmpty_or_nonempty (PerpUnit N) with hE | hE
  · simp [lamMinPerp_of_isEmpty]
  · refine le_ciInf fun u => ?_
    have h1 := lamMinPerp_le A u
    have h2 := lamMinPerp_le B u
    simp only [smul_eq_mul, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- `λ_min^⊥` as a function on the plain function space, for measurability. -/
def lamMinFun (N : ℕ) (A : Fin N → Fin N → ℝ) : ℝ := lamMinPerp (Matrix.of A)

theorem lamMinFun_measurable (N : ℕ) : Measurable (lamMinFun N) := by
  have husc : UpperSemicontinuous (lamMinFun N) := by
    have hcont : ∀ u : PerpUnit N,
        UpperSemicontinuous fun A : Fin N → Fin N → ℝ => u.1 ⬝ᵥ (Matrix.of A).mulVec u.1 := by
      intro u
      have : (fun A : Fin N → Fin N → ℝ => u.1 ⬝ᵥ (Matrix.of A).mulVec u.1) =
          fun A => ∑ i, ∑ j, u.1 i * u.1 j * A i j := by
        funext A
        rw [quad_eq_sum]
        rfl
      rw [this]
      exact Continuous.upperSemicontinuous (by fun_prop)
    exact upperSemicontinuous_ciInf (fun A => bddBelow_quad (Matrix.of A)) hcont
  exact husc.measurable

/-- For `N ≥ 2` there are unit vectors orthogonal to `𝟏`. -/
theorem perpUnit_nonempty {N : ℕ} (hN : 2 ≤ N) : Nonempty (PerpUnit N) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
  have h2 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt two_pos.le]
  refine ⟨⟨Fin.append ![1 / √2, -(1 / √2)] fun _ => 0, ?_, ?_⟩⟩
  · rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, neg_sq, h2]
    norm_num

/-- **Theorem 3(3).** Jensen: `𝔼[λ_min^⊥(Ĝ)] ≤ λ_min^⊥(𝔼[Ĝ])`. -/
public theorem thm3_3_jensen_proof {N : ℕ} (hN : 2 ≤ N) {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω)
    [IsProbabilityMeasure Pr] (G : Ω → Matrix (Fin N) (Fin N) ℝ)
    (hG : ∀ i j, Integrable (fun ω => G ω i j) Pr) :
    Integrable (fun ω => lamMinPerp (G ω)) Pr ∧
      ∫ ω, lamMinPerp (G ω) ∂Pr ≤ lamMinPerp (Matrix.of fun i j => ∫ ω, G ω i j ∂Pr) := by
  haveI hE : Nonempty (PerpUnit N) := perpUnit_nonempty hN
  have hmeasG : AEMeasurable (fun ω => (fun i j => G ω i j : Fin N → Fin N → ℝ)) Pr :=
    aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.2 fun j => (hG i j).aemeasurable
  have hsm : AEStronglyMeasurable (fun ω => lamMinPerp (G ω)) Pr :=
    ((lamMinFun_measurable N).comp_aemeasurable hmeasG).aestronglyMeasurable
  have hbound : Integrable (fun ω => ∑ i, ∑ j, |G ω i j|) Pr :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hG i j).abs
  have hint : Integrable (fun ω => lamMinPerp (G ω)) Pr :=
    hbound.mono' hsm (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_lamMinPerp_le (G ω))
  refine ⟨hint, le_ciInf fun u => ?_⟩
  have hquad : ∀ ω, u.1 ⬝ᵥ (G ω).mulVec u.1 = ∑ i, ∑ j, u.1 i * u.1 j * G ω i j :=
    fun ω => quad_eq_sum _ _
  have hqint : Integrable (fun ω => u.1 ⬝ᵥ (G ω).mulVec u.1) Pr := by
    simp_rw [hquad]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hG i j).const_mul _
  calc ∫ ω, lamMinPerp (G ω) ∂Pr ≤ ∫ ω, u.1 ⬝ᵥ (G ω).mulVec u.1 ∂Pr :=
        integral_mono hint hqint fun ω => lamMinPerp_le (G ω) u
    _ = ∑ i, ∑ j, u.1 i * u.1 j * ∫ ω, G ω i j ∂Pr := by
        simp_rw [hquad]
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
          (hG i j).const_mul _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => (hG i j).const_mul _]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact integral_const_mul _ _
    _ = u.1 ⬝ᵥ (Matrix.of fun i j => ∫ ω, G ω i j ∂Pr).mulVec u.1 := by
        rw [quad_eq_sum]
        rfl

end ChromatinGCI
