-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.ExpFamily
public import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Dimension of the space of incident perturbations -/

namespace ChromatinGCI

/-- Restrict a perturbation to its incident edges. This is injective, and
the opposite endpoint gives an injection of those edges into the other loci. -/
public theorem anchor_dimension {N m : ℕ} (edge : Fin m → Fin N × Fin N)
    (hinj : Function.Injective fun e => Sym2.mk (edge e).1 (edge e).2) (hloop : ∀ e, (edge e).1 ≠ (edge e).2)
    (a : Fin N) :
    Module.finrank ℝ (anchorCouplings edge a) ≤ N - 1 := by
  let I := {e : Fin m // a = (edge e).1 ∨ a = (edge e).2}
  let V := anchorCouplings edge a
  let π : V →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun δ e => δ.val e.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπ : Function.Injective π := by
    intro u v huv
    apply Subtype.ext
    funext e
    by_cases h : a = (edge e).1 ∨ a = (edge e).2
    · exact congrFun huv (⟨e, h⟩ : I)
    · have hn := not_or.mp h
      exact (u.property e hn.1 hn.2).trans (v.property e hn.1 hn.2).symm
  let other (e : I) := if a = (edge e.val).1 then (edge e.val).2 else (edge e.val).1
  have hn (e : I) : other e ≠ a := by
    dsimp [other]
    split
    · next h => exact fun he => hloop e.val (h.symm.trans he.symm)
    · next h => exact Ne.symm h
  have hpair (e : I) : Sym2.mk (edge e.val).1 (edge e.val).2 = Sym2.mk a (other e) := by
    rw [Sym2.eq_iff]
    unfold other
    split
    · next h => exact .inl ⟨h.symm, rfl⟩
    · next h => exact .inr ⟨rfl, (e.property.resolve_left h).symm⟩
  let f : I → {i : Fin N // i ≠ a} := fun e => ⟨other e, hn e⟩
  have hf : Function.Injective f := by
    intro e k h
    have he : other e = other k := congrArg Subtype.val h
    apply Subtype.ext
    apply hinj
    exact (hpair e).trans (by rw [he, ← hpair k])
  calc
    _ ≤ Module.finrank ℝ (I → ℝ) := LinearMap.finrank_le_finrank_of_injective hπ
    _ = Fintype.card I := Module.finrank_pi ℝ
    _ ≤ Fintype.card {i : Fin N // i ≠ a} := Fintype.card_le_of_injective f hf
    _ = N - 1 := by rw [Fintype.card_subtype_compl (fun x => x = a)]; simp

end ChromatinGCI
