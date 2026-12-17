-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Proofs.GCI
import Mathlib.Tactic.Linarith

/-! # Stability of convex-set correlation under independent random dilation -/

open MeasureTheory Set

noncomputable section
namespace ChromatinGCI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

section Association
variable {S : Type*} [LinearOrder S] [MeasurableSpace S]
    {ν : Measure S} [IsProbabilityMeasure ν] {f g : S → ℝ}

/-- Integrate the pointwise product-of-differences inequality twice. -/
public theorem antitone_association (hf : Antitone f) (hg : Antitone g)
    (ifn : Integrable f ν) (ign : Integrable g ν) (ip : Integrable (fun s => f s * g s) ν) :
    (∫ s, f s ∂ν) * (∫ s, g s ∂ν) ≤ ∫ s, f s * g s ∂ν := by
  have inner (s : S) :
      f s * (∫ t, g t ∂ν) + (∫ t, f t ∂ν) * g s ≤ f s * g s + ∫ t, f t * g t ∂ν := by
    have h : ∀ t, f s * g t + f t * g s ≤ f s * g s + f t * g t := by
      intro t
      rcases le_total s t with h | h
      · nlinarith only [mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))]
      · nlinarith only [mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))]
    have hi := integral_mono ((ign.const_mul (f s)).add (ifn.mul_const (g s)))
      ((integrable_const (f s * g s)).add ip) h
    simp only [Pi.add_apply] at hi
    rw [integral_add (ign.const_mul _) (ifn.mul_const _), integral_const_mul,
        integral_mul_const, integral_add (integrable_const _) ip, integral_const,
        probReal_univ, one_smul] at hi
    exact hi
  have hi := integral_mono ((ifn.mul_const (∫ t, g t ∂ν)).add (ign.const_mul (∫ t, f t ∂ν)))
    (ip.add (integrable_const (∫ t, f t * g t ∂ν))) inner
  simp only [Pi.add_apply] at hi
  rw [integral_add (ifn.mul_const _) (ign.const_mul _), integral_mul_const,
      integral_const_mul, integral_add ip (integrable_const _), integral_const,
      probReal_univ, one_smul] at hi
  linarith only [hi]

end Association

variable (ν : Measure (Ioi (0 : ℝ))) [IsProbabilityMeasure ν] (μ : Measure E) [IsProbabilityMeasure μ]

private def slice (A : Set E) (s : Ioi (0 : ℝ)) : ℝ :=
  μ.real {x | s.val • x ∈ A}

private theorem slice_antitone {A : Set E} (h : ContactBody A) :
    Antitone (slice μ A) := by
  intro s t hst
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro x hx
  change t.val • x ∈ A at hx
  change s.val • x ∈ A
  have hmem : s.val / t.val ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_pos s.property t.property).le, (div_le_one t.property).2 hst⟩
  have hh := h.2.2.1.smul_mem_of_zero_mem h.zero hx hmem
  rwa [smul_smul, div_mul_cancel₀ _ (ne_of_gt t.property)] at hh

private theorem slice_bound (A : Set E) (s : Ioi (0 : ℝ)) : ‖slice μ A s‖ ≤ 1 := by
  rw [slice, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (subset_univ _) (measure_ne_top μ univ)).trans_eq probReal_univ

private theorem slice_integrable {A : Set E} (h : ContactBody A) :
    Integrable (slice μ A) ν :=
  Integrable.of_bound (slice_antitone μ h).measurable.aestronglyMeasurable 1
    (ae_of_all ν (slice_bound μ A))

variable [BorelSpace E] [SecondCountableTopology E]

omit [IsProbabilityMeasure ν] in
private theorem mixture_eq {A : Set E} (h : ContactBody A) :
    (scaleMixture ν μ).real A = ∫ s, slice μ A s ∂ν := by
  have hm : Measurable (fun p : Ioi (0 : ℝ) × E => p.1.val • p.2) :=
    ((continuous_subtype_val.comp continuous_fst).smul continuous_snd).measurable
  have hs := hm h.2.1.measurableSet
  rw [measureReal_def, scaleMixture, Measure.map_apply hm h.2.1.measurableSet,
    Measure.prod_apply hs]
  exact (integral_toReal (measurable_measure_prodMk_left (ν := μ) hs).aemeasurable
    (ae_of_all ν fun _ => measure_lt_top μ _)).symm

/-- Two-set correlation is preserved by arbitrary independent positive mixing. -/
public theorem correlated_scaleMixture (hμ : Correlated μ) :
    Correlated (scaleMixture ν μ) := by
  intro A B hA hB
  rw [mixture_eq ν μ hA, mixture_eq ν μ hB, mixture_eq ν μ (hA.inter hB)]
  have ia := slice_integrable ν μ hA
  have ib := slice_integrable ν μ hB
  have iab := ib.bdd_mul ia.aestronglyMeasurable (ae_of_all ν (slice_bound μ A))
  refine (antitone_association (slice_antitone μ hA) (slice_antitone μ hB)
    ia ib iab).trans (integral_mono iab (slice_integrable ν μ (hA.inter hB)) ?_)
  intro s
  let L : E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ s.val
  exact hμ _ _ (hA.preimage L) (hB.preimage L)

end ChromatinGCI
