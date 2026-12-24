-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Proofs.Response
import Mathlib.Probability.ConditionalProbability
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Interior realizability by exponential tilting

An interior point can be crossed in each nonzero tangent direction by a
realizable mean. Conditioning the reference law on an appropriate halfspace
retains a strict crossing and gives finite entropy. Each such law supplies
an affine lower bound on the objective by nonnegativity of relative entropy.
Compactness of the tangent unit sphere gives a bounded sublevel set.
-/

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Topology

noncomputable section
namespace ChromatinGCI

variable {X : Type*} [MeasurableSpace X] {m : ℕ}
    {μ : Measure X} [IsProbabilityMeasure μ] {C : X → Fin m → ℝ}
    {P : Fin m → ℝ}

private theorem cond_finite {s : Set X} (hs : MeasurableSet s) (hp : μ s ≠ 0) :
    klDiv μ[|s] μ ≠ ⊤ := by
  have := cond_isProbabilityMeasure hp
  refine klDiv_ne_top cond_absolutelyContinuous ?_
  have h1 : μ[|s] ≪ μ.restrict s := Measure.smul_absolutelyContinuous
  have h2 : μ.restrict s ≪ μ := Measure.restrict_le_self.absolutelyContinuous
  have h3 := llr_smul_left h2 (μ s)⁻¹
    (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (ENNReal.inv_ne_top.mpr hp)
  refine (integrable_const (log ((μ s)⁻¹).toReal)).congr ?_
  filter_upwards [h1.ae_le h3, (h1.trans h2).ae_le (Measure.rnDeriv_restrict_self μ hs),
    ae_cond_of_forall_mem (μ := μ) hs (p := fun x => x ∈ s) (fun _ hx => hx)] with x hx he hxs
  rw [ProbabilityTheory.cond, hx]
  simp [llr, he, hxs]

omit [IsProbabilityMeasure μ] in
private theorem cross (hP : P ∈ intrinsicInterior ℝ (realizable μ C))
    {v : Fin m → ℝ} (hv : v ∈ tangentSpace μ C) (hne : v ≠ 0) :
    ∃ Q ∈ realizable μ C, v ⬝ᵥ P < v ⬝ᵥ Q := by
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.mp hP
  let A := affineSpan ℝ (realizable μ C)
  let path : ℝ → A := fun t =>
    ⟨t • v + y.val, AffineSubspace.vadd_mem_of_mem_direction (A.direction.smul_mem t hv) y.property⟩
  have hc : Continuous path := by
    exact (show Continuous (fun t : ℝ => t • v + y.val) by fun_prop).subtype_mk _
  have h0 : path 0 = y := by ext; simp [path]
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), (path t).val ∈ realizable μ C := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have hh := hc.tendsto 0
    rw [h0] at hh
    exact hh (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨t, ht0, ht'⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from
    self_mem_nhdsWithin).and ht).exists
  have hpos : 0 < v ⬝ᵥ v := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hne))
  refine ⟨_, ht', ?_⟩
  change v ⬝ᵥ y.val < v ⬝ᵥ (t • v + y.val)
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact lt_add_of_pos_left _ (mul_pos ht0 hpos)

variable (hC : Measurable C) (hb : ∀ x a, C x a ∈ Icc (0 : ℝ) 1)
include hC hb

/-- Cross the target by a finite-entropy mean without assuming the original
realizing distribution has finite entropy. -/
private theorem finite_cross (hP : P ∈ intrinsicInterior ℝ (realizable μ C))
    {v : Fin m → ℝ} (hv : v ∈ tangentSpace μ C) (hne : v ≠ 0) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ klDiv ν μ ≠ ⊤ ∧ v ⬝ᵥ P < v ⬝ᵥ meanVec ν C := by
  obtain ⟨_, ⟨ν, hν, hac, rfl⟩, hlt⟩ := cross hP hv hne
  obtain ⟨b, hb1, hb2⟩ := exists_between hlt
  let s := {x | b < v ⬝ᵥ C x}
  have hs : MeasurableSet s := by
    unfold s dotProduct
    exact measurableSet_lt measurable_const (by fun_prop)
  have hp : μ s ≠ 0 := by
    intro hz
    have hale : ∀ᵐ x ∂ν, v ⬝ᵥ C x ≤ b := by
      rw [ae_iff]
      simp only [not_le]
      exact hac hz
    have hi := integral_mono_ae (score_integrable hC hb ν v) (integrable_const b) hale
    rw [integrate_score hC hb ν, integral_const, probReal_univ, one_smul] at hi
    exact hb2.not_ge hi
  have := cond_isProbabilityMeasure hp
  refine ⟨μ[|s], this, cond_finite hs hp, hb1.trans_le ?_⟩
  have ha : ∀ᵐ x ∂μ[|s], b ≤ v ⬝ᵥ C x :=
    ae_cond_of_forall_mem hs fun x hx => le_of_lt hx
  have h := integral_mono_ae (integrable_const b) (score_integrable hC hb μ[|s] v) ha
  rw [integrate_score hC hb μ[|s], integral_const, probReal_univ, one_smul] at h
  exact h


omit hC hb in
/-- A continuous function admitting a positive-slope affine minorant in
every nonzero direction attains a minimum, even on a zero-dimensional space. -/
private theorem attains {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → ℝ) (hf : Continuous f)
    (h : ∀ v : E, v ≠ 0 → ∃ g : E → ℝ, Continuous g ∧ 0 < g v ∧
      ∃ b : ℝ, ∀ (r : ℝ) (u : E), r * g u - b ≤ f (r • u)) :
    ∃ x, ∀ y, f x ≤ f y := by
  let := FiniteDimensional.proper ℝ E
  let S := Metric.sphere (0 : E) 1
  let q := fun T : Set E => ∃ R : ℝ, 0 ≤ R ∧ ∀ v ∈ T, ∀ r ≥ R, f 0 ≤ f (r • v)
  have hq : q S := by
    refine (isCompact_sphere (0 : E) 1).induction_on (p := q) ?_ ?_ ?_ ?_
    · exact ⟨0, le_rfl, by simp⟩
    · rintro s t hst ⟨R, hR, hr⟩
      exact ⟨R, hR, fun v hv => hr v (hst hv)⟩
    · rintro s t ⟨R, hR, hr⟩ ⟨T, _, ht⟩
      refine ⟨max R T, hR.trans (le_max_left _ _), ?_⟩
      rintro v (hv|hv) r h
      · exact hr v hv r ((le_max_left _ _).trans h)
      · exact ht v hv r ((le_max_right _ _).trans h)
    · intro v hv
      have hn : v ≠ 0 := by
        intro he
        simp [he] at hv
      obtain ⟨g, hg, hpos, b, hl⟩ := h v hn
      have hp : 0 < g v / 2 := half_pos hpos
      refine ⟨{u | g v / 2 < g u},
        mem_nhdsWithin_of_mem_nhds ((hg.tendsto v) (lt_mem_nhds (half_lt_self hpos))),
        max 0 ((f 0 + b) / (g v / 2)), le_max_left _ _, ?_⟩
      intro u hu r hr
      have h0 := (le_max_left _ _).trans hr
      have h1 := (div_le_iff₀ hp).mp ((le_max_right _ _).trans hr)
      exact (le_sub_iff_add_le.mpr
        (h1.trans (mul_le_mul_of_nonneg_left (le_of_lt hu) h0))).trans (hl r u)
  obtain ⟨R, hR, hr⟩ := hq
  have hz : (0 : E) ∈ Metric.closedBall (0 : E) R := Metric.mem_closedBall_self hR
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall (0 : E) R).exists_isMinOn ⟨0, hz⟩ hf.continuousOn
  refine ⟨x, fun y => ?_⟩
  by_cases hy : y ∈ Metric.closedBall (0 : E) R
  · exact hx hy
  have hRy : R < ‖y‖ := by simpa [Metric.mem_closedBall] using hy
  have hn := hR.trans_lt hRy
  have hunit : ‖y‖⁻¹ • y ∈ S := by
    simp [S, norm_smul, hn.ne']
  have hmin := hr _ hunit ‖y‖ hRy.le
  rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul] at hmin
  exact (hx hz).trans hmin


private def objective (μ : Measure X) (C : X → Fin m → ℝ) (P J : Fin m → ℝ) : ℝ :=
  log (∫ x, exp (∑ a, J a * C x a) ∂μ) - J ⬝ᵥ P

private def evalMean (P : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
  ∑ a, P a • (ContinuousLinearMap.proj a : (Fin m → ℝ) →L[ℝ] ℝ)

omit hC hb in
private lemma evalMean_apply (P J : Fin m → ℝ) : evalMean P J = J ⬝ᵥ P := by
  simp [evalMean, dotProduct, mul_comm]

private theorem objective_deriv (μ : Measure X) [IsProbabilityMeasure μ]
    (P J : Fin m → ℝ) :
    HasFDerivAt (objective μ C P)
      (evalMean (meanVec (pairFamily μ C J) C) - evalMean P) J := by
  refine ((log_partition_gradient hC hb μ J).sub (evalMean P).hasFDerivAt).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun K => by simp [objective, evalMean_apply]

private lemma entropy_support {ν : Measure X} [IsProbabilityMeasure ν]
    (hf : klDiv ν μ ≠ ⊤) (P J : Fin m → ℝ) :
    objective μ C P J =
      (klDiv ν (pairFamily μ C J)).toReal - (klDiv ν μ).toReal + J ⬝ᵥ (meanVec ν C - P) := by
  rw [objective, entropy_pair_formula hC hb hf, dotProduct_sub]
  unfold dotProduct
  ring

private theorem objective_min (hP : P ∈ intrinsicInterior ℝ (realizable μ C)) :
    ∃ J : tangentSpace μ C, ∀ K : tangentSpace μ C,
      objective μ C P J.val ≤ objective μ C P K.val := by
  have hc : Continuous (objective μ C P) :=
    continuous_iff_continuousAt.mpr fun J => (objective_deriv hC hb μ P J).continuousAt
  refine attains (fun J : tangentSpace μ C => objective μ C P J.val)
    (hc.comp continuous_subtype_val) ?_
  intro v hv
  have hv0 : v.val ≠ 0 := fun he => hv (Subtype.ext he)
  obtain ⟨ν, hν, hf, hlt⟩ := finite_cross hC hb hP v.property hv0
  refine ⟨fun u => u.val ⬝ᵥ (meanVec ν C - P),
    continuous_subtype_val.dotProduct continuous_const, ?_, (klDiv ν μ).toReal, ?_⟩
  · change 0 < v.val ⬝ᵥ (meanVec ν C - P)
    rw [dotProduct_sub]
    exact sub_pos.mpr hlt
  intro r u
  rw [entropy_support hC hb hf]
  change r * (u.val ⬝ᵥ (meanVec ν C - P)) - (klDiv ν μ).toReal ≤
    (klDiv ν (pairFamily μ C (r • u.val))).toReal - (klDiv ν μ).toReal +
    (r • u.val) ⬝ᵥ (meanVec ν C - P)
  rw [smul_dotProduct, smul_eq_mul]
  linarith only [ENNReal.toReal_nonneg (a := klDiv ν (pairFamily μ C (r • u.val)))]

private theorem mean_at_min (hP : P ∈ intrinsicInterior ℝ (realizable μ C))
    (J : tangentSpace μ C)
    (hJ : ∀ K : tangentSpace μ C, objective μ C P J.val ≤ objective μ C P K.val) :
    meanVec (pairFamily μ C J.val) C = P := by
  let V := tangentSpace μ C
  let Q := meanVec (pairFamily μ C J.val) C
  have hQ : Q ∈ realizable μ C :=
    ⟨_, pair_probability hC hb μ J.val, pair_ac μ J.val, rfl⟩
  have hv : Q - P ∈ V :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hQ)
      (subset_affineSpan ℝ _ (intrinsicInterior_subset hP))
  have hm : IsLocalMin (objective μ C P ∘ V.subtypeL) J :=
    Eventually.of_forall hJ
  have hder := (objective_deriv hC hb μ P J.val).comp J V.subtypeL.hasFDerivAt
  have hzero := DFunLike.congr_fun (hm.hasFDerivAt_eq_zero hder) (⟨Q - P, hv⟩ : V)
  change evalMean Q (Q - P) - evalMean P (Q - P) = 0 at hzero
  rw [evalMean_apply, evalMean_apply, ← dotProduct_sub] at hzero
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hzero)

/-- Identical mean maps imply identical laws by the entropy projection.
Distinct tangent parameters would then give the same entropy change even
for a distribution whose mean strictly separates them, a contradiction. -/
private theorem tangent_unique (hP : P ∈ intrinsicInterior ℝ (realizable μ C))
    {J K : Fin m → ℝ} (hJ : J ∈ tangentSpace μ C) (hK : K ∈ tangentSpace μ C)
    (hj : meanVec (pairFamily μ C J) C = P) (hk : meanVec (pairFamily μ C K) C = P) :
    J = K := by
  have := pair_probability hC hb μ J
  have := pair_probability hC hb μ K
  have fj := pair_entropy_finite hC hb μ J
  have fk := pair_entropy_finite hC hb μ K
  have hin := pair_minimum hC hb fj (hj.trans hk.symm)
  have hout := pair_minimum hC hb fk (hk.trans hj.symm)
  have heq := hin.2 (le_antisymm hout.1 hin.1)
  by_contra hne
  obtain ⟨ν, hν, hf, hlt⟩ := finite_cross hC hb hP
    ((tangentSpace μ C).sub_mem hJ hK) (sub_ne_zero.mpr hne)
  have he : objective μ C P J = objective μ C P K := by
    rw [entropy_support hC hb fj, entropy_support hC hb fj P K, hj, sub_self, heq,
      dotProduct_zero, dotProduct_zero]
  rw [entropy_support hC hb hf, entropy_support hC hb hf P K, heq] at he
  have hpos : 0 < (J - K) ⬝ᵥ (meanVec ν C - P) := by
    rw [dotProduct_sub]
    exact sub_pos.mpr hlt
  rw [sub_dotProduct] at hpos
  linarith only [he, hpos]

/-- Theorem 1(1). Every relatively interior target has a unique matching
coupling in the direction space of the affine hull. -/
public theorem interior_matching (hP : P ∈ intrinsicInterior ℝ (realizable μ C)) :
    ∃! J, J ∈ tangentSpace μ C ∧ meanVec (pairFamily μ C J) C = P := by
  obtain ⟨J, hJ⟩ := objective_min hC hb hP
  have hmean := mean_at_min hC hb hP J hJ
  exact ⟨J.val, ⟨J.property, hmean⟩, fun K hK =>
    tangent_unique hC hb hP hK.1 J.property hK.2 hmean⟩

end ChromatinGCI
