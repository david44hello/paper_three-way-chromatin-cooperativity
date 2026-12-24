-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Main.Resample
public import ChromatinGCI.Main.ClipCount
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Independence.InfinitePi

/-! # The sign of a smooth contrast of two nested frequencies -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction

noncomputable section
namespace ChromatinGCI

theorem gaussian_neg_half {v : NNReal} (hv : v ≠ 0) :
    gaussianReal 0 v (Iio 0) = ENNReal.ofReal (1 / 2) := by
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have h1 : (gaussianReal 0 v).real (Ici 0) = (gaussianReal 0 v).real (Iio 0) := by
    have h := gaussianReal_map_neg (μ := 0) (v := v)
    rw [neg_zero] at h
    have h2 : (gaussianReal 0 v).real (Iio 0) = (gaussianReal 0 v).real (Ioi 0) := by
      conv_lhs => rw [← h]
      rw [map_measureReal_apply (by fun_prop) measurableSet_Iio]
      congr 1
      ext x
      simp
    rw [h2]
    exact (measureReal_congr Ioi_ae_eq_Ici).symm
  have h3 := probReal_compl_eq_one_sub (μ := gaussianReal 0 v) (s := Iio (0 : ℝ)) measurableSet_Iio
  rw [compl_Iio, h1] at h3
  rw [← ofReal_measureReal]
  congr 1
  linarith

section
variable {X : Type*} [MeasurableSpace X]

/-- The two indicators as a vector. -/
def pairVec (A B : Set X) (r : X) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![A.indicator 1 r, B.indicator 1 r]

theorem pairVec_measurable {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Measurable (pairVec A B) := by
  have h1 : Measurable fun r => (![A.indicator (1 : X → ℝ) r, B.indicator 1 r] : Fin 2 → ℝ) := by
    refine measurable_pi_iff.2 fun i => ?_
    fin_cases i
    · exact measurable_one.indicator hA
    · exact measurable_one.indicator hB
  exact (WithLp.measurable_toLp 2 _).comp h1

theorem indicator_one_mem (A : Set X) (r : X) : A.indicator (1 : X → ℝ) r ∈ Icc (0 : ℝ) 1 := by
  by_cases h : r ∈ A <;> simp [h]

theorem pairVec_bound (A B : Set X) (r : X) : ‖pairVec A B r‖ ≤ 2 := by
  refine abs_le_of_sq_le_sq' ?_ two_pos.le |>.2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h1 := indicator_one_mem A r
  have h2 := indicator_one_mem B r
  simp only [pairVec, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  nlinarith [h1.1, h1.2, h2.1, h2.2]

theorem sampleMean_pairVec (A B : Set X) {M : ℕ} (x : Fin M → X) :
    (sampleMean fun m => pairVec A B (x m)) 0 = count x A / M ∧
      (sampleMean fun m => pairVec A B (x m)) 1 = count x B / M := by
  classical
  have h : ∀ A : Set X, ∑ m, A.indicator (1 : X → ℝ) (x m) = count x A := by
    intro A
    unfold count
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : x m ∈ A <;> simp [hm]
  constructor
  · rw [sampleMean, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
      ← h A, div_eq_inv_mul]
    rfl
  · rw [sampleMean, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
      ← h B, div_eq_inv_mul]
    rfl

/-- The contrast `4 f(v_0) - f(v_1)` as a vector with one coordinate. -/
def contrastVec (f : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ => 4 * f (v 0) - f (v 1)

def contrastDeriv (a b : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).symm : (Fin 1 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp
    (ContinuousLinearMap.pi fun _ => (4 * a) • (EuclideanSpace.proj 0 : _ →L[ℝ] ℝ) -
      b • (EuclideanSpace.proj 1 : _ →L[ℝ] ℝ))

theorem contrastDeriv_apply (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    contrastDeriv a b v 0 = 4 * a * v 0 - b * v 1 := rfl

theorem contrastVec_strictDeriv {f : ℝ → ℝ} {a b : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (hf : HasStrictDerivAt f a (v 0)) (hf' : HasStrictDerivAt f b (v 1)) :
    HasStrictFDerivAt (contrastVec f) (contrastDeriv a b) v := by
  rw [hasStrictFDerivAt_euclidean]
  intro i
  have h0 : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => f (x 0))
      (a • (EuclideanSpace.proj 0 : _ →L[ℝ] ℝ)) v :=
    hf.comp_hasStrictFDerivAt v (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasStrictFDerivAt
  have h1 : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => f (x 1))
      (b • (EuclideanSpace.proj 1 : _ →L[ℝ] ℝ)) v :=
    hf'.comp_hasStrictFDerivAt v (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasStrictFDerivAt
  refine ((h0.const_mul 4).fun_sub h1).congr_fderiv ?_
  ext x
  change 4 * (a * x 0) - b * x 1 = 4 * a * x 0 - b * x 1
  ring

variable (μ : Measure X) [IsProbabilityMeasure μ]

theorem integral_pairVec {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫ r, pairVec A B r ∂μ) 0 = μ.real A ∧ (∫ r, pairVec A B r ∂μ) 1 = μ.real B := by
  have hint : Integrable (pairVec A B) μ :=
    Integrable.of_bound (pairVec_measurable hA hB).aestronglyMeasurable 2
      (.of_forall (pairVec_bound A B))
  constructor
  · rw [← integral_indicator_one hA]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integral_comp_comm hint).symm
  · rw [← integral_indicator_one hB]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).integral_comp_comm hint).symm

/-- The second moment of a contrast of nested indicators. -/
theorem nested_variance {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : ∀ᵐ r ∂μ, r ∈ B → r ∈ A) (c b : ℝ) :
    ∫ r, (c * (A.indicator 1 r - μ.real A) - b * (B.indicator 1 r - μ.real B)) ^ 2 ∂μ =
      μ.real B * (c - b) ^ 2 + (μ.real A - μ.real B) * c ^ 2 -
        (μ.real A * c - μ.real B * b) ^ 2 := by
  set p := μ.real A
  set q := μ.real B
  have hiA : Integrable (A.indicator (1 : X → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hA
  have hiB : Integrable (B.indicator (1 : X → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hB
  have h1 : (fun r => (c * (A.indicator 1 r - p) - b * (B.indicator 1 r - q)) ^ 2) =ᵐ[μ]
      fun r => (c ^ 2 - 2 * c * (c * p - b * q)) * A.indicator (1 : X → ℝ) r +
        (b ^ 2 - 2 * c * b + 2 * b * (c * p - b * q)) * B.indicator (1 : X → ℝ) r +
          (c * p - b * q) ^ 2 := by
    filter_upwards [hAB] with r hr
    by_cases hB' : r ∈ B
    · simp only [indicator_of_mem hB', indicator_of_mem (hr hB'), Pi.one_apply]
      ring
    · by_cases hA' : r ∈ A
      · simp only [indicator_of_notMem hB', indicator_of_mem hA', Pi.one_apply]
        ring
      · simp only [indicator_of_notMem hB', indicator_of_notMem hA']
        ring
  rw [integral_congr_ae h1]
  refine (integral_add ((hiA.const_mul _).add (hiB.const_mul _)) (integrable_const _)).trans ?_
  rw [integral_add' (hiA.const_mul _) (hiB.const_mul _), integral_const_mul,
    integral_const_mul, integral_indicator_one hA, integral_indicator_one hB, integral_const]
  simp only [probReal_univ, one_smul]
  ring

theorem integral_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : X → E}
    (hh : AEStronglyMeasurable h μ) :
    ∫ ω : ℕ → X, h (ω 0) ∂Measure.infinitePi (fun _ => μ) = ∫ r, h r ∂μ := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0
  have h1 := integral_map (μ := Measure.infinitePi fun _ : ℕ => μ) (φ := Function.eval 0) (f := h)
    hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hh)
  rw [hmp.map_eq] at h1
  exact h1.symm

theorem contrast_measurable {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (f : ℝ → ℝ)
    (M : ℕ) : Measurable fun x : Fin M → X =>
      4 * f ((count x A : ℝ) / M) - f ((count x B : ℝ) / M) := by
  have h1 : Measurable fun n : ℕ => f ((n : ℝ) / M) := measurable_from_top
  have h2 : Measurable fun x : Fin M → X => f ((count x A : ℝ) / M) :=
    h1.comp (count_measurable hA M)
  have h3 : Measurable fun x : Fin M → X => f ((count x B : ℝ) / M) :=
    h1.comp (count_measurable hB M)
  exact (h2.const_mul 4).sub h3

theorem contrastVec_sampleMean (A B : Set X) (f : ℝ → ℝ) {M : ℕ} (x : Fin M → X) :
    contrastVec f (sampleMean fun m => pairVec A B (x m)) =
      WithLp.toLp 2 fun _ => 4 * f ((count x A : ℝ) / M) - f ((count x B : ℝ) / M) := by
  obtain ⟨h1, h2⟩ := sampleMean_pairVec A B x
  unfold contrastVec
  rw [h1, h2]

theorem prefix_measurable (M : ℕ) : Measurable fun (ω : ℕ → X) (m : Fin M) => ω m := by
  fun_prop

/-- The limit law of the contrast, with positive variance. -/
theorem nested_limit {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : ∀ᵐ r ∂μ, r ∈ B → r ∈ A) {f : ℝ → ℝ} {a b : ℝ} (hf : HasStrictDerivAt f a (μ.real A))
    (hf' : HasStrictDerivAt f b (μ.real B))
    (hvar : 0 < μ.real B * (4 * a - b) ^ 2 + (μ.real A - μ.real B) * (4 * a) ^ 2 -
      (μ.real A * (4 * a) - μ.real B * b) ^ 2) :
    ∃ Sig : Matrix (Fin 1) (Fin 1) ℝ, Sig.PosSemidef ∧ 0 < Sig 0 0 ∧
      TendstoInDistribution (fun (M : ℕ) (ω : ℕ → X) => √(M : ℝ) •
        (contrastVec f (sampleMean fun m : Fin M => pairVec A B (ω m)) -
          contrastVec f (∫ r, pairVec A B r ∂μ))) atTop id
        (fun _ => Measure.infinitePi fun _ : ℕ => μ) (multivariateGaussian 0 Sig) := by
  have hpm := pairVec_measurable hA hB
  have hmp : ∀ m : ℕ, MeasurePreserving (Function.eval m) (Measure.infinitePi fun _ : ℕ => μ) μ :=
    fun m => measurePreserving_eval_infinitePi (fun _ : ℕ => μ) m
  have hident : ∀ m : ℕ, IdentDistrib (fun ω : ℕ → X => pairVec A B (ω m))
      (fun ω : ℕ → X => pairVec A B (ω 0)) (Measure.infinitePi fun _ : ℕ => μ)
      (Measure.infinitePi fun _ : ℕ => μ) := fun m => by
    have h : IdentDistrib (Function.eval m : (ℕ → X) → X) (Function.eval 0)
        (Measure.infinitePi fun _ : ℕ => μ) (Measure.infinitePi fun _ : ℕ => μ) :=
      ⟨(hmp m).measurable.aemeasurable, (hmp 0).measurable.aemeasurable,
        (hmp m).map_eq.trans (hmp 0).map_eq.symm⟩
    exact h.comp hpm
  have hmean := integral_first μ hpm.aestronglyMeasurable
  obtain ⟨hm0, hm1⟩ := integral_pairVec μ hA hB
  have hg : HasStrictFDerivAt (contrastVec f) (contrastDeriv a b)
      (∫ ω : ℕ → X, pairVec A B (ω 0) ∂Measure.infinitePi fun _ : ℕ => μ) := by
    rw [hmean]
    exact contrastVec_strictDeriv (by rwa [hm0]) (by rwa [hm1])
  have hgm : ∀ M : ℕ, Measurable fun ω : ℕ → X =>
      contrastVec f (sampleMean fun m : Fin M => pairVec A B (ω m)) := by
    intro M
    have h1 : Measurable fun x : Fin M → X =>
        contrastVec f (sampleMean fun m : Fin M => pairVec A B (x m)) := by
      simp only [contrastVec_sampleMean]
      exact (WithLp.measurable_toLp 2 _).comp
        (measurable_pi_iff.2 fun _ => contrast_measurable hA hB f M)
    exact h1.comp (prefix_measurable M)
  obtain ⟨Sig, hSig, hSigval, hlim, -⟩ := delta_and_bootstrap
    (Pr := Measure.infinitePi fun _ : ℕ => μ) (fun m (ω : ℕ → X) => pairVec A B (ω m))
    (fun m => hpm.comp (measurable_pi_apply m))
    (iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => pairVec A B) fun _ => hpm) hident
    (fun m ω => pairVec_bound A B (ω m)) (contrastVec f) (contrastDeriv a b) hg
    fun M => (hgm M).aemeasurable
  refine ⟨Sig, hSig, ?_, ?_⟩
  · have h2 : ∀ r, contrastDeriv a b (pairVec A B r - ∫ r, pairVec A B r ∂μ) 0 =
        4 * a * (A.indicator 1 r - μ.real A) - b * (B.indicator 1 r - μ.real B) := by
      intro r
      rw [contrastDeriv_apply, PiLp.sub_apply, PiLp.sub_apply, hm0, hm1]
      rfl
    have hAm : Measurable (A.indicator (1 : X → ℝ)) := measurable_one.indicator hA
    have hBm : Measurable (B.indicator (1 : X → ℝ)) := measurable_one.indicator hB
    have h3 : Measurable fun r => (4 * a * (A.indicator (1 : X → ℝ) r - μ.real A) -
        b * (B.indicator (1 : X → ℝ) r - μ.real B)) ^ 2 := by fun_prop
    rw [hSigval, hmean]
    simp only [h2, ← sq]
    rw [integral_first μ h3.aestronglyMeasurable, nested_variance μ hA hB hAB]
    exact hvar
  · rw [hmean] at hlim
    exact hlim

/-- **A contrast at its zero.** Nested events `B ⊆ A`, and a function `f` that is strictly
differentiable at both probabilities, with `4 f(μ(A)) = f(μ(B))` and a limit law of positive variance.
Then `4 f(M_A/M) - f(M_B/M)` is negative with probability at least `1/2 - η` for large `M`. -/
public theorem nested_contrast_negative {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : ∀ᵐ r ∂μ, r ∈ B → r ∈ A) {f : ℝ → ℝ} {a b : ℝ} (hf : HasStrictDerivAt f a (μ.real A))
    (hf' : HasStrictDerivAt f b (μ.real B)) (h0 : 4 * f (μ.real A) - f (μ.real B) = 0)
    (hvar : 0 < μ.real B * (4 * a - b) ^ 2 + (μ.real A - μ.real B) * (4 * a) ^ 2 -
      (μ.real A * (4 * a) - μ.real B * b) ^ 2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ M : ℕ in atTop, 1 / 2 - η ≤ (Measure.pi fun _ : Fin M => μ).real
      {x | 4 * f ((count x A : ℝ) / M) - f ((count x B : ℝ) / M) < 0} := by
  obtain ⟨Sig, hSig, hSigpos, hlim⟩ := nested_limit μ hA hB hAB hf hf' hvar
  obtain ⟨hm0, hm1⟩ := integral_pairVec μ hA hB
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 1) | v 0 < 0} :=
    isOpen_lt (by fun_prop) continuous_const
  have hhalf : multivariateGaussian 0 Sig {v : EuclideanSpace ℝ (Fin 1) | v 0 < 0} =
      ENNReal.ofReal (1 / 2) := by
    have h1 := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 1)))
      hSig (i := 0)
    have h2 := h1.measure_preimage (s := Iio 0) measurableSet_Iio.nullMeasurableSet
    rw [PiLp.zero_apply, gaussian_neg_half (Real.toNNReal_pos.2 hSigpos).ne'] at h2
    exact h2
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim.tendsto hopen
  have hlt : ENNReal.ofReal (1 / 2 - η) < ENNReal.ofReal (1 / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)
  have hev := eventually_lt_of_lt_liminf (lt_of_lt_of_le hlt (by
    refine le_trans (le_of_eq ?_) hport
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id]
    exact hhalf.symm))
  filter_upwards [hev] with M hM
  simp only [ProbabilityMeasure.coe_mk] at hM
  rw [Measure.map_apply_of_aemeasurable (hlim.forall_aemeasurable M) hopen.measurableSet] at hM
  have hset : MeasurableSet {x : Fin M → X | 4 * f ((count x A : ℝ) / M) -
      f ((count x B : ℝ) / M) < 0} :=
    measurableSet_lt (contrast_measurable hA hB f M) measurable_const
  have hlaw : (Measure.infinitePi fun _ : ℕ => μ).map (fun (ω : ℕ → X) (m : Fin M) => ω m) =
      Measure.pi fun _ : Fin M => μ := by
    have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ)
      (f := fun m : Fin M => (m : ℕ)) Fin.val_injective
    rw [h, Measure.infinitePi_eq_pi]
  rw [← hlaw, map_measureReal_apply (prefix_measurable M) hset]
  refine le_trans ?_ (measureReal_mono (s₁ := (fun ω : ℕ → X => √(M : ℝ) •
    (contrastVec f (sampleMean fun m : Fin M => pairVec A B (ω m)) -
      contrastVec f (∫ r, pairVec A B r ∂μ))) ⁻¹' {v : EuclideanSpace ℝ (Fin 1) | v 0 < 0}) ?_)
  · rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hM.le
  · intro ω hω
    rw [mem_preimage, contrastVec_sampleMean A B f fun m : Fin M => ω m] at hω
    have h1 : √(M : ℝ) * ((4 * f ((count (fun m : Fin M => ω m) A : ℝ) / M) -
        f ((count (fun m : Fin M => ω m) B : ℝ) / M)) -
          (4 * f ((∫ r, pairVec A B r ∂μ) 0) - f ((∫ r, pairVec A B r ∂μ) 1))) < 0 := hω
    rw [hm0, hm1, h0, sub_zero] at h1
    exact neg_of_mul_neg_right h1 (Real.sqrt_nonneg _)

end

end ChromatinGCI
