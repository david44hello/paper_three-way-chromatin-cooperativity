-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Main.Quantile
public import ChromatinGCI.Main.WedgeDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Smoothness of `𝒬^{Gauss}` in the three pair probabilities -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction

noncomputable section
namespace ChromatinGCI

/-- The wedge probability is positive. -/
public theorem wedgeGauss_pos {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ρ : ℝ) :
    0 < wedgeGauss d a b ρ := by
  haveI : (stdGaussian (Space d)).IsOpenPosMeasure :=
    ⟨fun U hU hne => (stdGaussian_pos_of_isOpen hU hne).ne'⟩
  have h1 : Continuous fun p : Space d × Space d => ‖p.1‖ := by fun_prop
  have h2 : Continuous fun p : Space d × Space d => ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ := by fun_prop
  have hU : IsOpen {p : Space d × Space d | ‖p.1‖ < a ∧ ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ < b} :=
    (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)
  have hpos := hU.measure_pos ((stdGaussian (Space d)).prod (stdGaussian (Space d)))
    ⟨(0, 0), by simp [ha, hb]⟩
  have hle := measure_mono (μ := (stdGaussian (Space d)).prod (stdGaussian (Space d)))
    (show {p : Space d × Space d | ‖p.1‖ < a ∧ ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ < b} ⊆
      {p | ‖p.1‖ ≤ a ∧ ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ ≤ b} from fun p hp => ⟨hp.1.le, hp.2.le⟩)
  exact ENNReal.toReal_pos (hpos.trans_le hle).ne' (measure_ne_top _ _)

theorem pairRadius_pos {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    0 < pairRadius d p := Real.sqrt_pos.2 (chiSq_quantile_spec hd hp).1

theorem pairRadius_contDiffAt {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 1 (pairRadius d) p := by
  have h : ContDiffAt ℝ 1 (chiSqInv d) p :=
    ((chiSqInv_contDiffOn hd).contDiffAt (isOpen_Ioo.mem_nhds hp)).of_le (by exact_mod_cast le_top)
  exact h.sqrt (chiSq_quantile_spec hd hp).1.ne'

theorem cosineRho_contDiffAt {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ContDiffAt ℝ 1 (fun v : ℝ × ℝ × ℝ => cosineRho v.1 v.2.1 v.2.2) (a, b, c) := by
  have h1 : ContDiffAt ℝ 1 (fun v : ℝ × ℝ × ℝ => v.1⁻¹) (a, b, c) :=
    contDiffAt_fst.inv ha.ne'
  have h2 : ContDiffAt ℝ 1 (fun v : ℝ × ℝ × ℝ => v.2.1⁻¹) (a, b, c) :=
    (contDiffAt_fst.comp (a, b, c) contDiffAt_snd).inv hb.ne'
  have h3 : ContDiffAt ℝ 1 (fun v : ℝ × ℝ × ℝ => v.2.2⁻¹) (a, b, c) :=
    (contDiffAt_snd.comp (a, b, c) contDiffAt_snd).inv hc.ne'
  unfold cosineRho
  refine (((h1.pow 2).add (h2.pow 2)).sub (h3.pow 2)).div ((contDiffAt_const.mul h1).mul h2) ?_
  have := inv_pos.2 ha
  have := inv_pos.2 hb
  simp only
  positivity

/-- `(P_ij, P_jk, P_ik) ↦ log 𝒬^{Gauss}` is strictly differentiable at every triple of pair
probabilities in `(0,1)` with `|ρ| < 1`. -/
public theorem log_coopGauss_strictDiff {d : ℕ} (hd : 1 ≤ d) {p q s : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) (hρ : |pairRho d p q s| < 1) :
    0 < coopGauss d p q s ∧
      ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ, HasStrictFDerivAt
        (fun v : ℝ × ℝ × ℝ => Real.log (coopGauss d v.1 v.2.1 v.2.2)) L (p, q, s) := by
  haveI : NeZero d := ⟨by omega⟩
  have hap := pairRadius_pos hd hp
  have hbp := pairRadius_pos hd hq
  have hcp := pairRadius_pos hd hs
  have hpos : 0 < coopGauss d p q s :=
    div_pos (wedgeGauss_pos hap hbp _) (mul_pos hp.1 hq.1)
  refine ⟨hpos, ?_⟩
  have h1 : ContDiffAt ℝ 1 (fun v : ℝ × ℝ × ℝ => pairRadius d v.1) (p, q, s) :=
    ContDiffAt.comp (p, q, s) (g := pairRadius d) (f := fun v : ℝ × ℝ × ℝ => v.1)
      (pairRadius_contDiffAt hd hp) contDiffAt_fst
  have h2 : ContDiffAt ℝ 1 (fun v : ℝ × ℝ × ℝ => pairRadius d v.2.1) (p, q, s) :=
    ContDiffAt.comp (p, q, s) (g := pairRadius d) (f := fun v : ℝ × ℝ × ℝ => v.2.1)
      (pairRadius_contDiffAt hd hq)
      (contDiffAt_fst.comp (p, q, s) contDiffAt_snd)
  have h3 : ContDiffAt ℝ 1 (fun v : ℝ × ℝ × ℝ => pairRadius d v.2.2) (p, q, s) :=
    ContDiffAt.comp (p, q, s) (g := pairRadius d) (f := fun v : ℝ × ℝ × ℝ => v.2.2)
      (pairRadius_contDiffAt hd hs)
      (contDiffAt_snd.comp (p, q, s) contDiffAt_snd)
  have h4 : ContDiffAt ℝ 1 (fun v : ℝ × ℝ × ℝ => pairRho d v.1 v.2.1 v.2.2) (p, q, s) :=
    ContDiffAt.comp (p, q, s) (g := fun v : ℝ × ℝ × ℝ => cosineRho v.1 v.2.1 v.2.2)
      (f := fun v : ℝ × ℝ × ℝ => (pairRadius d v.1, pairRadius d v.2.1, pairRadius d v.2.2))
      (cosineRho_contDiffAt hap hbp hcp) (h1.prodMk (h2.prodMk h3))
  have hO : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ |p.2.2| < 1} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
        (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have h5 : ContDiffAt ℝ 1 (fun v : ℝ × ℝ × ℝ =>
      wedgeGauss d (pairRadius d v.1) (pairRadius d v.2.1) (pairRho d v.1 v.2.1 v.2.2)) (p, q, s) :=
    ContDiffAt.comp (p, q, s) (g := fun p : ℝ × ℝ × ℝ => wedgeGauss d p.1 p.2.1 p.2.2)
      (f := fun v : ℝ × ℝ × ℝ => (pairRadius d v.1, pairRadius d v.2.1, pairRho d v.1 v.2.1 v.2.2))
      ((wedgeGauss_contDiffOn (d := d)).contDiffAt (hO.mem_nhds ⟨hap, hbp, hρ⟩))
      (h1.prodMk (h2.prodMk h4))
  have h6 : ContDiffAt ℝ 1 (fun v : ℝ × ℝ × ℝ => v.1 * v.2.1) (p, q, s) :=
    contDiffAt_fst.mul (contDiffAt_fst.comp (p, q, s) contDiffAt_snd)
  have h7 : ContDiffAt ℝ 1 (fun v : ℝ × ℝ × ℝ => coopGauss d v.1 v.2.1 v.2.2) (p, q, s) :=
    h5.div h6 (mul_pos hp.1 hq.1).ne'
  exact ⟨_, (h7.log hpos.ne').hasStrictFDerivAt one_ne_zero⟩

end ChromatinGCI
