-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Main.Ingster
public import ChromatinGCI.Main.BlockModel

/-! # Theorem 6(2): too few observations for any test -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction

noncomputable section
namespace ChromatinGCI

/-- The lower bound: any test with error sum at most `γ < 1` needs
`M ≥ ((1-p₀)²/p₀²) log(1 + 4 K (1-γ)²) / Δ²`, already against alternatives with a density. For
`γ = 3/4` the logarithm is `log(1 + K/4)`. -/
public theorem minimax_lower_proof {N d K : ℕ} [NeZero N] (hd : 1 ≤ d) (hK : 1 ≤ K) {R p₀ Δ γ : ℝ}
    (hR : 0 < R) (hp : p₀ ∈ Ioc (0 : ℝ) (1 / 4)) (hΔ : Δ ∈ Ioc (0 : ℝ) (1 / 2)) (hγ : γ < 1)
    (t : Fin K → Fin 3 → Fin N) (ht : Function.Injective (Function.uncurry t)) (M : ℕ)
    (hM : Testable (nullLaws N d) (altLaws R p₀ Δ t ∩ {μ | μ ≪ volume}) γ M) :
    (1 - p₀) ^ 2 / p₀ ^ 2 * Real.log (1 + 4 * K * (1 - γ) ^ 2) / Δ ^ 2 ≤ M := by
  obtain ⟨P₀, L, B, hnull, hvol, hLm, hL0, hLB, hL1, hcross, halt⟩ :=
    gaussian_block_model hd hR hp hΔ t ht
  haveI : IsProbabilityMeasure P₀ := hnull.1
  have hp1 : (0 : ℝ) < 1 - p₀ := by linarith [hp.2]
  have hp0 := hp.1
  have hΔ0 := hΔ.1
  have hM' : Testable {P₀} (range fun r => P₀.withDensity fun x => ENNReal.ofReal (L r x)) γ M := by
    obtain ⟨φ, hφ, hφ01, h⟩ := hM
    refine ⟨φ, hφ, hφ01, ?_⟩
    rintro _ rfl _ ⟨r, rfl⟩
    exact h _ hnull _ ⟨halt r, (withDensity_absolutelyContinuous _ _).trans hvol⟩
  have h := ingster_bound P₀ hK L hLm hL0 hLB hL1 (by positivity) hcross hγ M hM'
  rw [div_le_iff₀ (by positivity)]
  calc (1 - p₀) ^ 2 / p₀ ^ 2 * Real.log (1 + 4 * K * (1 - γ) ^ 2)
      ≤ (1 - p₀) ^ 2 / p₀ ^ 2 * (M * (Δ ^ 2 * p₀ ^ 2 / (1 - p₀) ^ 2)) := by gcongr
    _ = M * Δ ^ 2 := by field_simp

end ChromatinGCI
