-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Main.PolarA
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Products of functions of independent Gaussian vectors -/

open MeasureTheory ProbabilityTheory Set Filter Topology

noncomputable section
namespace ChromatinGCI

/-- `N` independent standard Gaussian vectors. -/
@[expose] public def gaussVectors (N d : ℕ) : Measure (Config N d) :=
  Measure.pi fun _ : Fin N => stdGaussian (Space d)

public instance (N d : ℕ) : IsProbabilityMeasure (gaussVectors N d) := by
  unfold gaussVectors; infer_instance

theorem pi_absolutelyContinuous (d : ℕ) : ∀ N : ℕ,
    (Measure.pi fun _ : Fin N => stdGaussian (Space d)) ≪
      Measure.pi fun _ : Fin N => (volume : Measure (Space d))
  | 0 => by
    rw [Measure.pi_of_empty (fun _ : Fin 0 => stdGaussian (Space d)) (fun i => i.elim0),
      Measure.pi_of_empty (fun _ : Fin 0 => (volume : Measure (Space d))) (fun i => i.elim0)]
  | N + 1 => by
    have h0 : stdGaussian (Space d) ≪ volume := by
      rw [stdGaussian_eq_withDensity]
      exact withDensity_absolutelyContinuous _ _
    have h1 := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (N + 1) => stdGaussian (Space d)) 0).symm
    have h2 := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (N + 1) => (volume : Measure (Space d))) 0).symm
    rw [← h1.map_eq, ← h2.map_eq]
    exact (h0.prod (pi_absolutelyContinuous d N)).map h1.measurable

public theorem gaussVectors_absolutelyContinuous (N d : ℕ) : gaussVectors N d ≪ volume :=
  pi_absolutelyContinuous d N

/-- The law of an invertible linear image has a density. -/
public theorem gaussVectors_map_absolutelyContinuous {N d : ℕ}
    (T : Config N d ≃L[ℝ] Config N d) : (gaussVectors N d).map T ≪ volume := by
  refine ((gaussVectors_absolutelyContinuous N d).map T.continuous.measurable).trans ?_
  haveI := T.isAddHaarMeasure_map (volume : Measure (Config N d))
  exact Measure.absolutelyContinuous_isAddHaarMeasure _ _

public instance gaussVectors_isGaussian (N d : ℕ) : IsGaussian (gaussVectors N d) := by
  have h1 : iIndepFun (fun (i : Fin N) (z : Config N d) => z i) (gaussVectors N d) :=
    iIndepFun_pi (μ := fun _ : Fin N => stdGaussian (Space d)) (X := fun _ x => x)
      fun _ => aemeasurable_id
  have h2 : ∀ i : Fin N, HasGaussianLaw (fun z : Config N d => z i) (gaussVectors N d) := by
    intro i
    refine { aemeasurable := (measurable_pi_apply i).aemeasurable, isGaussian_map := ?_ }
    have h := (measurePreserving_eval (fun _ : Fin N => stdGaussian (Space d)) i).map_eq
    change IsGaussian ((Measure.pi fun _ : Fin N => stdGaussian (Space d)).map (Function.eval i))
    rw [h]
    infer_instance
  have h3 := (iIndepFun.hasGaussianLaw h2 h1).isGaussian_map
  have h4 : (gaussVectors N d).map (fun z : Config N d => (z · : Fin N → Space d)) =
      gaussVectors N d := Measure.map_id
  rwa [h4] at h3

public theorem gaussVectors_mean (N d : ℕ) : ∫ z, z ∂gaussVectors N d = 0 := by
  have hint : Integrable (fun z : Config N d => z) (gaussVectors N d) := IsGaussian.integrable_id
  funext i
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Space d) i).integral_comp_comm
    hint
  have hmp := measurePreserving_eval (fun _ : Fin N => stdGaussian (Space d)) i
  have h2 : ∫ z : Config N d, z i ∂gaussVectors N d = ∫ x, x ∂stdGaussian (Space d) := by
    have h := integral_map (μ := gaussVectors N d) (φ := Function.eval i) (f := fun x : Space d => x)
      hmp.measurable.aemeasurable (by fun_prop)
    have h' : (gaussVectors N d).map (Function.eval i) = stdGaussian (Space d) := hmp.map_eq
    rw [h'] at h
    exact h.symm
  have h3 : ∫ x, x ∂stdGaussian (Space d) = 0 := integral_id_stdGaussian
  exact h1.symm.trans (h2.trans h3)

/-- Functions of two different vectors are independent. -/
public theorem gaussVectors_pair {N d : ℕ} {a b : Fin N} (hab : a ≠ b) (f g : Space d → ℝ) :
    ∫ z, f (z a) * g (z b) ∂gaussVectors N d =
      (∫ x, f x ∂stdGaussian (Space d)) * ∫ x, g x ∂stdGaussian (Space d) := by
  set F : Fin N → Space d → ℝ := fun i => if i = a then f else if i = b then g else 1 with hF
  have hFa : F a = f := by simp [hF]
  have hFb : F b = g := by simp [hF, hab.symm]
  have hFo : ∀ i, i ≠ a ∧ i ≠ b → F i = 1 := fun i hi => by simp [hF, hi.1, hi.2]
  have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin N => stdGaussian (Space d)) F
  have h1 : ∀ z : Config N d, ∏ i, F i (z i) = f (z a) * g (z b) := by
    intro z
    rw [Finset.prod_eq_mul a b hab (fun i _ hi => by rw [hFo i hi]; rfl) (by simp) (by simp),
      hFa, hFb]
  have h2 : ∏ i, ∫ x, F i x ∂stdGaussian (Space d) =
      (∫ x, f x ∂stdGaussian (Space d)) * ∫ x, g x ∂stdGaussian (Space d) := by
    rw [Finset.prod_eq_mul a b hab (fun i _ hi => by rw [hFo i hi]; simp) (by simp) (by simp),
      hFa, hFb]
  rw [← h2, ← h]
  exact integral_congr_ae (.of_forall fun z => (h1 z).symm)

/-- A centered function of one vector times a function of the others has mean zero; here for a product
over a finite set of vectors. -/
public theorem gaussVectors_finset_zero {N d : ℕ} (S : Finset (Fin N)) (hS : S.Nonempty)
    (f : Space d → ℝ) (hf : ∫ x, f x ∂stdGaussian (Space d) = 0) :
    ∫ z, ∏ i ∈ S, f (z i) ∂gaussVectors N d = 0 := by
  classical
  have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin N => stdGaussian (Space d))
    fun i => if i ∈ S then f else 1
  obtain ⟨a, ha⟩ := hS
  have h1 : ∏ i : Fin N, ∫ x, (if i ∈ S then f else 1) x ∂stdGaussian (Space d) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    rw [ite_eq_left ha]
    exact hf
  have h2 : ∀ z : Config N d, ∏ i, (if i ∈ S then f else 1) (z i) = ∏ i ∈ S, f (z i) := by
    intro z
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
    have h3 : ∏ i ∈ Finset.univ.filter (· ∈ S), (if i ∈ S then f else 1) (z i) =
        ∏ i ∈ S, f (z i) := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.prod_congr rfl fun i hi => by rw [ite_eq_left hi]
    have h4 : ∏ i ∈ Finset.univ.filter (¬ · ∈ S), (if i ∈ S then f else 1) (z i) = 1 :=
      Finset.prod_eq_one fun i hi => by rw [ite_eq_right (Finset.mem_filter.1 hi).2]; rfl
    rw [h3, h4, mul_one]
  rw [h1] at h
  rw [← h]
  exact integral_congr_ae (.of_forall fun z => (h2 z).symm)

end ChromatinGCI
