-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Loss of positive cooperativity for three noncentered Gaussian loci -/

open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section
namespace ChromatinGCI
namespace Tether

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Sample := Fin 3 → Space
private abbrev law : Measure Sample := Measure.pi (fun _ : Fin 3 => stdGaussian Space)
private abbrev axis (i : Fin 3) (z : Sample) := z i 0
private def below (i j : Fin 3) := {z : Sample | axis i z < axis j z}

private lemma axis_law (i : Fin 3) : MeasurePreserving (axis i) law (gaussianReal 0 1) := by
  have h : MeasurePreserving (fun x : Space => x 0) (stdGaussian Space) (gaussianReal 0 1) := by
    simpa [multivariateGaussian_zero_one] using
      (measurePreserving_eval_multivariateGaussian (μ := (0 : Space)) (i := 0)
        (Matrix.PosSemidef.one (n := Fin 3) (R := ℝ)))
  exact h.comp (measurePreserving_eval (fun _ : Fin 3 => stdGaussian Space) i)

private lemma below_meas (i j : Fin 3) : MeasurableSet (below i j) :=
  measurableSet_lt (axis_law i).measurable (axis_law j).measurable

/-- The first coordinates have no ties. -/
private lemma no_ties (i j : Fin 3) (hij : i ≠ j) :
    ∀ᵐ z ∂law, axis i z ≠ axis j z := by
  have hind : iIndepFun axis law :=
    iIndepFun_pi (μ := fun _ : Fin 3 => stdGaussian Space)
      (X := fun _ (z : Space) => z 0) (fun _ => by fun_prop)
  have hm : MeasurePreserving (fun z => (axis i z, axis j z)) law
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine ⟨(axis_law i).measurable.prodMk (axis_law j).measurable, ?_⟩
    rw [(hind.indepFun hij).map_prod_eq_prod_map_map
      (axis_law i).measurable.aemeasurable (axis_law j).measurable.aemeasurable,
      (axis_law i).map_eq, (axis_law j).map_eq]
  refine hm.quasiMeasurePreserving.ae (p := fun x => x.1 ≠ x.2) ?_
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [ae_iff]
  simp only [not_not]
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have h (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
    ext y
    simp [eq_comm]
  simp [h]

private lemma permute (e : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    MeasurableEquiv.piCongrLeft (fun _ => Space) e ⁻¹' below (e i) (e j) = below i j := by
  ext z
  simp only [mem_preimage, below, mem_ofPred_eq, axis, MeasurableEquiv.piCongrLeft_apply_apply]

private lemma order_invariant (e : Equiv.Perm (Fin 3)) (i j k : Fin 3) :
    law.real (below (e i) (e j) ∩ below (e j) (e k)) =
      law.real (below i j ∩ below j k) := by
  have h := (measurePreserving_piCongrLeft (fun _ => stdGaussian Space) e).measure_preimage
    (((below_meas (e i) (e j)).inter (below_meas (e j) (e k))).nullMeasurableSet)
  rw [preimage_inter, permute, permute] at h
  exact congrArg ENNReal.toReal h.symm

private lemma half (i j : Fin 3) (hij : i ≠ j) : law.real (below i j) = 1 / 2 := by
  have hs := (measurePreserving_piCongrLeft (fun _ => stdGaussian Space)
    (Equiv.swap i j)).measure_preimage
      ((below_meas (Equiv.swap i j i) (Equiv.swap i j j)).nullMeasurableSet)
  rw [permute, Equiv.swap_apply_left, Equiv.swap_apply_right] at hs
  have he : law.real (below i j) = law.real (below j i) := congrArg ENNReal.toReal hs
  have hc : below j i =ᵐ[law] (below i j)ᶜ := by
    filter_upwards [no_ties i j hij] with z hz
    exact propext (show axis j z < axis i z ↔ ¬ axis i z < axis j z by
      rw [not_lt, lt_iff_le_and_ne]
      exact and_iff_left (Ne.symm hz))
  rw [measureReal_congr hc, measureReal_compl (below_meas i j), probReal_univ] at he
  linarith only [he]

/-- Split one ordering of the first two coordinates by the rank of the third. -/
private lemma sixth : law.real (below 2 1 ∩ below 1 0) = 1 / 6 := by
  let A := below 2 1 ∩ below 1 0
  let B := below 1 2 ∩ below 2 0
  let C := below 1 0 ∩ below 0 2
  have hab : law.real B = law.real A := by
    simpa [A, B, Equiv.swap_apply_def] using order_invariant (Equiv.swap 1 2) 2 1 0
  have hbc : law.real C = law.real B := by
    simpa [B, C, Equiv.swap_apply_def] using order_invariant (Equiv.swap 0 2) 1 2 0
  have hdis : Disjoint A B := by
    rw [Set.disjoint_left]
    intro z hz hw
    exact lt_asymm (show axis 2 z < axis 1 z from hz.1) hw.1
  have hdis' : Disjoint (A ∪ B) C := by
    rw [Set.disjoint_left]
    rintro z (hz | hz) hw
    · exact lt_asymm (lt_trans (show axis 2 z < axis 1 z from hz.1)
        (show axis 1 z < axis 0 z from hz.2)) hw.2
    · exact lt_asymm (show axis 2 z < axis 0 z from hz.2) hw.2
  have hall : below 1 0 =ᵐ[law] (A ∪ B) ∪ C := by
    filter_upwards [no_ties 2 1 (by decide), no_ties 2 0 (by decide)] with z h₁ h₂
    apply propext
    change axis 1 z < axis 0 z ↔
      ((axis 2 z < axis 1 z ∧ axis 1 z < axis 0 z) ∨
      (axis 1 z < axis 2 z ∧ axis 2 z < axis 0 z)) ∨
      (axis 1 z < axis 0 z ∧ axis 0 z < axis 2 z)
    constructor
    · intro h
      rcases h₁.lt_or_gt with h₁ | h₁
      · exact .inl (.inl ⟨h₁, h⟩)
      rcases h₂.lt_or_gt with h₂ | h₂
      · exact .inl (.inr ⟨h₁, h₂⟩)
      exact .inr ⟨h, h₂⟩
    · rintro ((h|h)|h)
      · exact h.2
      · exact h.1.trans h.2
      · exact h.1
  have hmB : MeasurableSet B := (below_meas 1 2).inter (below_meas 2 0)
  have hmC : MeasurableSet C := (below_meas 1 0).inter (below_meas 0 2)
  have hp := half 1 0 (by decide)
  rw [measureReal_congr hall, measureReal_union hdis' hmC, measureReal_union hdis hmB,
    hbc, hab] at hp
  change law.real A = 1 / 6
  linarith only [hp]


private def contact (L : ℝ) (i j : Fin 3) (ε : ℝ) :=
  {z : Sample | ‖EuclideanSpace.single 0 L + ε • (z j - z i)‖ ≤ L}

private lemma contact_meas (L : ℝ) (i j : Fin 3) (ε : ℝ) :
    MeasurableSet (contact L i j ε) := by
  unfold contact
  exact measurableSet_le (by fun_prop) measurable_const

private lemma contact_iff (L : ℝ) (hL : 0 < L) (i j : Fin 3) (z : Sample)
    (ε : ℝ) (hε : 0 < ε) :
    z ∈ contact L i j ε ↔ 2 * L * (axis j z - axis i z) + ε * ‖z j - z i‖ ^ 2 ≤ 0 := by
  change ‖EuclideanSpace.single 0 L + ε • (z j - z i)‖ ≤ L ↔ _
  have hn : ‖(EuclideanSpace.single 0 L : Space)‖ = L := by
    simp [EuclideanSpace.single, PiLp.norm_single, abs_of_pos hL]
  rw [← sq_le_sq₀ (norm_nonneg _) hL.le, norm_add_sq_real, hn,
    inner_smul_right, EuclideanSpace.inner_single_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  change L ^ 2 + 2 * (ε * (L * (axis j z - axis i z))) + (ε * ‖z j - z i‖) ^ 2 ≤ L ^ 2 ↔ _
  rw [← mul_le_mul_iff_right₀ hε (b := 2 * L * (axis j z - axis i z) + ε * ‖z j - z i‖ ^ 2)]
  constructor <;> intro h <;> linarith only [h]

private lemma contact_eventually (L : ℝ) (hL : 0 < L) (i j : Fin 3) (hij : i ≠ j) :
    ∀ᵐ z ∂law, ∀ᶠ ε in 𝓝[>] (0 : ℝ), z ∈ contact L i j ε ↔ z ∈ below j i := by
  filter_upwards [no_ties j i (Ne.symm hij)] with z hz
  let x := 2 * L * (axis j z - axis i z)
  have ht : Tendsto (fun ε : ℝ => x + ε * ‖z j - z i‖ ^ 2) (𝓝[>] 0) (𝓝 x) := by
    simpa using (show Continuous (fun ε : ℝ => x + ε * ‖z j - z i‖ ^ 2)
      from by fun_prop).continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  rcases hz.lt_or_gt with hz | hz
  · have hx : x < 0 := mul_neg_of_pos_of_neg (mul_pos two_pos hL) (sub_neg.mpr hz)
    filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hx)] with ε he h
    exact (contact_iff L hL i j z ε he).trans (iff_of_true h.le hz)
  · have hx : 0 < x := mul_pos (mul_pos two_pos hL) (sub_pos.mpr hz)
    filter_upwards [self_mem_nhdsWithin, ht.eventually (lt_mem_nhds hx)] with ε he h
    exact (contact_iff L hL i j z ε he).trans (iff_of_false (not_le.mpr h) (not_lt.mpr hz.le))

private lemma limit_real {A : Set Sample} {As : ℝ → Set Sample}
    (hA : MeasurableSet A) (hAs : ∀ ε, MeasurableSet (As ε))
    (he : ∀ᵐ z ∂law, ∀ᶠ ε in 𝓝[>] (0 : ℝ), z ∈ As ε ↔ z ∈ A) :
    Tendsto (fun ε => law.real (As ε)) (𝓝[>] 0) (𝓝 (law.real A)) :=
  (ENNReal.tendsto_toReal (measure_ne_top law A)).comp
    (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ hA hAs he)

private lemma pair_limit (L : ℝ) (hL : 0 < L) (i j : Fin 3) (hij : i ≠ j) :
    Tendsto (fun ε => law.real (contact L i j ε)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  rw [← half j i (Ne.symm hij)]
  exact limit_real (below_meas j i) (contact_meas L i j) (contact_eventually L hL i j hij)

private lemma wedge_limit (L : ℝ) (hL : 0 < L) :
    Tendsto (fun ε => law.real (contact L 0 1 ε ∩ contact L 1 2 ε)) (𝓝[>] 0) (𝓝 (1 / 6)) := by
  rw [← sixth, inter_comm (below 2 1)]
  refine limit_real ((below_meas 1 0).inter (below_meas 2 1))
    (fun ε => (contact_meas L 0 1 ε).inter (contact_meas L 1 2 ε)) ?_
  filter_upwards [contact_eventually L hL 0 1 (by decide),
    contact_eventually L hL 1 2 (by decide)] with z hz hw
  filter_upwards [hz, hw] with ε he hf
  exact and_congr he hf

/-- Theorem 2(4). The two adjacent displacement vectors have deterministic
part (L,0,0) and noise ε times the difference of the corresponding draws. -/
public theorem tether_limit (L : ℝ) (hL : 0 < L) :
    let μ := Measure.pi (fun _ : Fin 3 => stdGaussian (EuclideanSpace ℝ (Fin 3)))
    let A := fun ε : ℝ => {z : Fin 3 → EuclideanSpace ℝ (Fin 3) |
      ‖EuclideanSpace.single 0 L + ε • (z 1 - z 0)‖ ≤ L}
    let B := fun ε : ℝ => {z : Fin 3 → EuclideanSpace ℝ (Fin 3) |
      ‖EuclideanSpace.single 0 L + ε • (z 2 - z 1)‖ ≤ L}
    Tendsto (fun ε => μ.real (A ε)) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
    Tendsto (fun ε => μ.real (B ε)) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
    Tendsto (fun ε => μ.real (A ε ∩ B ε)) (𝓝[>] 0) (𝓝 (1 / 6)) ∧
    Tendsto (fun ε => μ.real (A ε ∩ B ε) / (μ.real (A ε) * μ.real (B ε)))
      (𝓝[>] 0) (𝓝 (2 / 3)) := by
  have hA := pair_limit L hL 0 1 (by decide)
  have hB := pair_limit L hL 1 2 (by decide)
  have hAB := wedge_limit L hL
  refine ⟨hA, hB, hAB, ?_⟩
  rw [show (2:ℝ) / 3 = (1 / 6) / ((1 / 2) * (1 / 2)) by norm_num]
  exact hAB.div (hA.mul hB) (by norm_num)

/-- Thus every sufficiently small positive noise level gives a well-defined
cooperativity ratio strictly below one. -/
public theorem tether_violation (L : ℝ) (hL : 0 < L) :
    let μ := Measure.pi (fun _ : Fin 3 => stdGaussian (EuclideanSpace ℝ (Fin 3)))
    let A := fun ε : ℝ => {z : Fin 3 → EuclideanSpace ℝ (Fin 3) |
      ‖EuclideanSpace.single 0 L + ε • (z 1 - z 0)‖ ≤ L}
    let B := fun ε : ℝ => {z : Fin 3 → EuclideanSpace ℝ (Fin 3) |
      ‖EuclideanSpace.single 0 L + ε • (z 2 - z 1)‖ ≤ L}
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < μ.real (A ε) ∧ 0 < μ.real (B ε) ∧
      μ.real (A ε ∩ B ε) / (μ.real (A ε) * μ.real (B ε)) < 1 := by
  obtain ⟨ha, hb, _, hq⟩ := tether_limit L hL
  exact (ha.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
    ((hb.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (hq.eventually (gt_mem_nhds (by norm_num : (2 : ℝ) / 3 < 1))))

end Tether
end ChromatinGCI
