-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Polymer
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Theorem 5(1): the 3D packing inequality, separation, dimension and mixtures

The deterministic core: for one configuration in `ℝ³`, the loci within `R` of `𝐫_o` that are
pairwise out of contact have directions (seen from `𝐫_o`) pairwise at chord distance `≥ 1`
on the unit sphere, so there are at most `12` of them by `KissingThree`. Deleting one endpoint
of each contact inside the ball gives the packing inequality for every contact vector, and
linearity passes it to the convex hull `𝒰_3(N)`.
-/

open Set Finset

namespace ChromatinGCI

/-! ## Geometry: the law-of-cosines step -/

/-- Two nonzero vectors of length at most `R` that are more than `R` apart have unit
directions at chord distance at least `1` (their angle exceeds `60°`). -/
public theorem one_le_norm_sub_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} {R : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hxR : ‖x‖ ≤ R) (hyR : ‖y‖ ≤ R)
    (hxy : R < ‖x - y‖) : 1 ≤ ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ := by
  have ha : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hb : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hxy2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have hR0 : 0 < R := lt_of_lt_of_le ha hxR
  have hRsq : R ^ 2 < ‖x - y‖ ^ 2 := by
    have := norm_nonneg (x - y)
    nlinarith
  have hcos : 2 * inner ℝ x y < ‖x‖ * ‖y‖ := by
    by_contra hcon
    push_neg at hcon
    rcases le_total ‖x‖ ‖y‖ with hab | hab
    · nlinarith [mul_le_mul_of_nonneg_left hab ha.le, mul_le_mul hyR hyR hb.le hR0.le]
    · nlinarith [mul_le_mul_of_nonneg_left hab hb.le, mul_le_mul hxR hxR ha.le hR0.le]
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ ha.ne']
  have hv : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hb.ne']
  have hinner : inner ℝ (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) = inner ℝ x y / (‖x‖ * ‖y‖) := by
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp
  have hsq : ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ^ 2 = 2 - 2 * (inner ℝ x y / (‖x‖ * ‖y‖)) := by
    rw [norm_sub_sq_real, hu, hv, hinner]
    ring
  have hlt : inner ℝ x y / (‖x‖ * ‖y‖) < 1 / 2 := by
    rw [div_lt_iff₀ (mul_pos ha hb)]
    linarith
  have hn := norm_nonneg (‖x‖⁻¹ • x - ‖y‖⁻¹ • y)
  nlinarith

/-! ## Independent sets in a ball have at most 12 points -/

/-- Points within `R` of `x₀` that are pairwise more than `R` apart number at most `12`. -/
public theorem card_le_twelve_of_indep (hK : KissingThree) {ι : Type*} [DecidableEq ι]
    (R : ℝ) (x₀ : Space 3) (x : ι → Space 3) (T : Finset ι)
    (hnear : ∀ i ∈ T, ‖x i - x₀‖ ≤ R)
    (hind : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → R < ‖x i - x j‖) : T.card ≤ 12 := by
  by_cases hT : T.card ≤ 1
  · omega
  push_neg at hT
  have hne : ∀ i ∈ T, x i - x₀ ≠ 0 := by
    intro i hi h0
    obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne hT i
    have h1 := hind j hj i hi hji
    have h2 := hnear j hj
    rw [sub_eq_zero.1 h0] at h1
    linarith
  have hfar : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      1 ≤ ‖‖x i - x₀‖⁻¹ • (x i - x₀) - ‖x j - x₀‖⁻¹ • (x j - x₀)‖ := by
    intro i hi j hj hij
    apply one_le_norm_sub_unit (hne i hi) (hne j hj) (hnear i hi) (hnear j hj)
    rw [sub_sub_sub_cancel_right]
    exact hind i hi j hj hij
  have hinj : Set.InjOn (fun i => ‖x i - x₀‖⁻¹ • (x i - x₀)) T := by
    intro i hi j hj hij
    by_contra hne'
    have := hfar i hi j hj hne'
    simp only at hij
    rw [hij, sub_self, norm_zero] at this
    linarith
  rw [← Finset.card_image_of_injOn hinj]
  apply hK
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne i hi))]
  · intro y hy z hz hyz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
    have hij : i ≠ j := by
      rintro rfl
      exact hyz rfl
    exact hfar i hi j hj hij

/-! ## The deterministic packing inequality -/

public theorem contactVec_nonneg {N d : ℕ} (R : ℝ) (r : Config N d) (i j : Fin N) :
    0 ≤ contactVec R r i j := by
  unfold contactVec
  split_ifs <;> norm_num

public theorem contactVec_le_one {N d : ℕ} (R : ℝ) (r : Config N d) (i j : Fin N) :
    contactVec R r i j ≤ 1 := by
  unfold contactVec
  split_ifs <;> norm_num

/-- The ordered pair sum `∑_{i<j in T} P_ij` in product form. -/
public theorem pairSum_eq_product {N : ℕ} (T : Finset (Fin N)) (P : Fin N → Fin N → ℝ) :
    ∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), P i j =
      ∑ p ∈ T ×ˢ T, (if p.1 < p.2 then P p.1 p.2 else 0) := by
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]

/-- For a single configuration: if every locus of `T` is within `R` of `𝐫_o`, then
`|T| - #(contacts inside T) ≤ 12` (delete one endpoint of a contact and induct). -/
public theorem card_sub_pairSum_le {N : ℕ} (hK : KissingThree) (R : ℝ) (r : Config N 3)
    (o : Fin N) : ∀ n : ℕ, ∀ T : Finset (Fin N), T.card = n → (∀ i ∈ T, ‖r i - r o‖ ≤ R) →
      (T.card : ℝ) - ∑ p ∈ T ×ˢ T, (if p.1 < p.2 then contactVec R r p.1 p.2 else 0) ≤ 12 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hTn hnear
  have hnn : ∀ p ∈ T ×ˢ T, (0 : ℝ) ≤ (if p.1 < p.2 then contactVec R r p.1 p.2 else 0) := by
    intro p _
    split_ifs
    · exact contactVec_nonneg R r _ _
    · exact le_rfl
  by_cases hc : ∃ i ∈ T, ∃ j ∈ T, i < j ∧ ‖r i - r j‖ ≤ R
  · obtain ⟨i, hi, j, hj, hij, hcon⟩ := hc
    have hcard : (T.erase j).card + 1 = T.card := Finset.card_erase_add_one hj
    have ih' := ih (T.erase j).card (by omega) (T.erase j) rfl
      (fun k hk => hnear k (Finset.mem_of_mem_erase hk))
    have hsub : insert (i, j) (T.erase j ×ˢ T.erase j) ⊆ T ×ˢ T := by
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact Finset.mem_product.2 ⟨hi, hj⟩
      · exact Finset.product_subset_product (Finset.erase_subset _ _)
          (Finset.erase_subset _ _) hp
    have hnotin : (i, j) ∉ T.erase j ×ˢ T.erase j := by
      intro h
      exact (Finset.notMem_erase j T) (Finset.mem_product.1 h).2
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hnn p hp)
    rw [Finset.sum_insert hnotin] at hle
    have hval : (if (i, j).1 < (i, j).2 then contactVec R r (i, j).1 (i, j).2 else 0) = 1 := by
      simp [hij, contactVec, hcon]
    rw [hval] at hle
    have hcR : (T.card : ℝ) = ((T.erase j).card : ℝ) + 1 := by exact_mod_cast hcard.symm
    linarith
  · push_neg at hc
    have hcardT : T.card ≤ 12 := card_le_twelve_of_indep hK R (r o) r T hnear (by
      intro i hi j hj hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact hc i hi j hj h
      · rw [norm_sub_rev]
        exact hc j hj i hi h)
    have h0 : 0 ≤ ∑ p ∈ T ×ˢ T, (if p.1 < p.2 then contactVec R r p.1 p.2 else 0) :=
      Finset.sum_nonneg hnn
    have : (T.card : ℝ) ≤ 12 := by exact_mod_cast hcardT
    linarith

/-- The packing inequality for the contact vector of one configuration in `ℝ³`. -/
public theorem packing_contactVec {N : ℕ} (hK : KissingThree) (R : ℝ) (r : Config N 3)
    (o : Fin N) (S : Finset (Fin N)) :
    ∑ i ∈ S, contactVec R r o i -
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), contactVec R r i j ≤ 12 := by
  classical
  have h1 : ∑ i ∈ S, contactVec R r o i =
      ((S.filter (fun i => ‖r o - r i‖ ≤ R)).card : ℝ) := by
    simp only [contactVec]
    rw [Finset.sum_boole]
  have h2 : ∑ p ∈ S.filter (fun i => ‖r o - r i‖ ≤ R) ×ˢ S.filter (fun i => ‖r o - r i‖ ≤ R),
        (if p.1 < p.2 then contactVec R r p.1 p.2 else 0) ≤
      ∑ p ∈ S ×ˢ S, (if p.1 < p.2 then contactVec R r p.1 p.2 else 0) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    · intro p _ _
      split_ifs
      · exact contactVec_nonneg R r _ _
      · exact le_rfl
  have h3 := card_sub_pairSum_le hK R r o _ (S.filter (fun i => ‖r o - r i‖ ≤ R)) rfl
    (fun i hi => by
      rw [norm_sub_rev]
      exact (Finset.mem_filter.1 hi).2)
  rw [pairSum_eq_product, h1]
  linarith

/-- The packing half-space is convex (the functional is linear in `P`). -/
public theorem convex_packing_halfSpace {N : ℕ} (o : Fin N) (S : Finset (Fin N)) :
    Convex ℝ {P : Fin N → Fin N → ℝ |
      ∑ i ∈ S, P o i - ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), P i j ≤ 12} := by
  refine convex_halfSpace_le (𝕜 := ℝ)
    (f := fun P : Fin N → Fin N → ℝ =>
      ∑ i ∈ S, P o i - ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), P i j) ⟨?_, ?_⟩ 12
  · intro P Q
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  · intro c P
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring

/-- **Theorem 5(1), packing inequality.** -/
public theorem thm5_1_packing_proof (hK : KissingThree) {N : ℕ} (R : ℝ) (hR : 0 < R)
    (P : Fin N → Fin N → ℝ) (hP : P ∈ contactPolytope N 3 R) (o : Fin N) (S : Finset (Fin N))
    (ho : o ∉ S) :
    ∑ i ∈ S, P o i - ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), P i j ≤ 12 := by
  have hsub : contactPolytope N 3 R ⊆ {P : Fin N → Fin N → ℝ |
      ∑ i ∈ S, P o i - ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), P i j ≤ 12} := by
    refine convexHull_min ?_ (convex_packing_halfSpace o S)
    rintro _ ⟨r, rfl⟩
    exact packing_contactVec hK R r o S
  exact hsub hP

/-! ## The cube and the star configuration -/

public theorem contactVec_mem_cube {N d : ℕ} {R : ℝ} (hR : 0 ≤ R) (r : Config N d) :
    contactVec R r ∈ contactCube N := by
  refine ⟨fun i j => ?_, fun i => ?_, fun i j => ⟨contactVec_nonneg R r i j,
    contactVec_le_one R r i j⟩⟩
  · show (if ‖r i - r j‖ ≤ R then (1 : ℝ) else 0) = if ‖r j - r i‖ ≤ R then 1 else 0
    rw [norm_sub_rev]
  · show (if ‖r i - r i‖ ≤ R then (1 : ℝ) else 0) = 1
    simp [hR]

public theorem convex_contactCube (N : ℕ) : Convex ℝ (contactCube N) := by
  intro P hP Q hQ a b ha hb hab
  obtain ⟨hPs, hPd, hPI⟩ := hP
  obtain ⟨hQs, hQd, hQI⟩ := hQ
  refine ⟨fun i j => ?_, fun i => ?_, fun i j => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hPs i j, hQs i j]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hPd i, hQd i, mul_one, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    obtain ⟨h1, h2⟩ := hPI i j
    obtain ⟨h3, h4⟩ := hQI i j
    constructor <;> nlinarith

/-- The star configuration in `ℝ¹³` (locus `0` at the origin, loci `1, …, 13` at `R e_k`)
has packing functional `13`. -/
public theorem exists_star (N : ℕ) (hN : 14 ≤ N) (R : ℝ) (hR : 0 < R) :
    ∃ (r : Config N 13) (o : Fin N) (S : Finset (Fin N)), o ∉ S ∧
      ∑ i ∈ S, contactVec R r o i -
        ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), contactVec R r i j = 13 := by
  classical
  let s : Fin 13 ↪ Fin N := ⟨fun k => ⟨k.val + 1, by omega⟩, by
    intro k l h
    simp only [Fin.mk.injEq, add_left_inj] at h
    exact Fin.ext h⟩
  have hs : ∀ k : Fin 13, (s k).val = k.val + 1 := fun _ => rfl
  let o : Fin N := ⟨0, by omega⟩
  let r : Config N 13 := fun i =>
    if h : 1 ≤ i.val ∧ i.val ≤ 13 then EuclideanSpace.single (⟨i.val - 1, by omega⟩ : Fin 13) R
    else 0
  have hr_o : r o = 0 := by
    simp [r, o]
  have hr_s : ∀ k : Fin 13, r (s k) = EuclideanSpace.single k R := by
    intro k
    have hk := k.isLt
    have hcond : 1 ≤ (s k).val ∧ (s k).val ≤ 13 := by
      rw [hs]
      omega
    simp only [r, dif_pos hcond]
    congr 1
  have hcontact : ∀ k : Fin 13, contactVec R r o (s k) = 1 := by
    intro k
    simp [contactVec, hr_o, hr_s, abs_of_pos hR]
  have hfar : ∀ k l : Fin 13, k ≠ l → contactVec R r (s k) (s l) = 0 := by
    intro k l hkl
    have hsq : ‖EuclideanSpace.single k R - EuclideanSpace.single l R‖ ^ 2 = 2 * R ^ 2 := by
      rw [norm_sub_sq_real, EuclideanSpace.inner_single_left]
      simp [hkl, Real.norm_eq_abs, sq_abs]
      ring
    have hgt : R < ‖EuclideanSpace.single k R - EuclideanSpace.single l R‖ := by
      by_contra hle
      push_neg at hle
      have hn := norm_nonneg (EuclideanSpace.single k R - EuclideanSpace.single l R)
      nlinarith
    simp [contactVec, hr_s, not_le.2 hgt]
  refine ⟨r, o, Finset.univ.map s, ?_, ?_⟩
  · intro ho
    obtain ⟨k, -, hk⟩ := Finset.mem_map.1 ho
    have := congrArg Fin.val hk
    rw [hs] at this
    simp [o] at this
  · have hsum1 : ∑ i ∈ Finset.univ.map s, contactVec R r o i = 13 := by
      rw [Finset.sum_map]
      simp [hcontact]
    have hsum2 : ∑ i ∈ Finset.univ.map s,
        ∑ j ∈ (Finset.univ.map s).filter (fun j => i < j), contactVec R r i j = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      obtain ⟨hj', hij⟩ := Finset.mem_filter.1 hj
      obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hi
      obtain ⟨l, -, rfl⟩ := Finset.mem_map.1 hj'
      have hkl : k ≠ l := by
        rintro rfl
        exact lt_irrefl _ hij
      exact hfar k l hkl
    rw [hsum1, hsum2]
    norm_num

/-- **Theorem 5(1), separation.** -/
public theorem thm5_1_strict_cube_proof (hK : KissingThree) {N : ℕ} (hN : 14 ≤ N) (R : ℝ)
    (hR : 0 < R) :
    contactPolytope N 3 R ⊆ contactCube N ∧ contactPolytope N 3 R ≠ contactCube N := by
  refine ⟨convexHull_min ?_ (convex_contactCube N), ?_⟩
  · rintro _ ⟨r, rfl⟩
    exact contactVec_mem_cube hR.le r
  · intro heq
    obtain ⟨r, o, S, ho, h13⟩ := exists_star N hN R hR
    have hmem : contactVec R r ∈ contactPolytope N 3 R := by
      rw [heq]
      exact contactVec_mem_cube hR.le r
    have := thm5_1_packing_proof hK R hR _ hmem o S ho
    linarith

/-! ## Dimension: `𝒰_3(14) ⊊ 𝒰_13(14)` -/

/-- Every contact vector of a configuration in `ℝ³` is one of a configuration in `ℝ¹³`
(isometric coordinate embedding). -/
public theorem exists_config13 {N : ℕ} (R : ℝ) (r : Config N 3) :
    ∃ r' : Config N 13, contactVec R r' = contactVec R r := by
  let emb : Space 3 → Space 13 := fun x =>
    WithLp.toLp 2 ![x 0, x 1, x 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have hemb : ∀ x y : Space 3, ‖emb x - emb y‖ = ‖x - y‖ := by
    intro x y
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [emb, Fin.sum_univ_succ]
  refine ⟨fun i => emb (r i), ?_⟩
  funext i j
  simp only [contactVec, hemb]

/-- **Theorem 5(1), dimension.** -/
public theorem thm5_1_strict_dim13_proof (hK : KissingThree) (R : ℝ) (hR : 0 < R) :
    contactPolytope 14 3 R ⊆ contactPolytope 14 13 R ∧
      contactPolytope 14 3 R ≠ contactPolytope 14 13 R := by
  refine ⟨convexHull_mono ?_, ?_⟩
  · rintro _ ⟨r, rfl⟩
    obtain ⟨r', hr'⟩ := exists_config13 R r
    exact ⟨r', hr'⟩
  · intro heq
    obtain ⟨r, o, S, ho, h13⟩ := exists_star 14 le_rfl R hR
    have hmem : contactVec R r ∈ contactPolytope 14 3 R := by
      rw [heq]
      exact subset_convexHull ℝ _ ⟨r, rfl⟩
    have := thm5_1_packing_proof hK R hR _ hmem o S ho
    linarith

/-! ## Mixtures -/

/-- **Theorem 5(1), mixtures.** -/
public theorem thm5_1_mixture_proof (hK : KissingThree) {N K : ℕ} (R : ℝ) (hR : 0 < R)
    (w : Fin K → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) (r : Fin K → Config N 3)
    (o : Fin N) (I : Finset (Fin N)) (hoI : o ∉ I)
    (hpos : ∀ i ∈ I, 0 < ∑ a, w a * contactVec R (r a) o i)
    (hzero : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∑ a, w a * contactVec R (r a) i j = 0) :
    ⌈(I.card : ℝ) / 12⌉₊ ≤ K := by
  classical
  -- `T a`: loci of `I` in contact with `o` in conformation `a`, for weights `w a > 0`.
  let T : Fin K → Finset (Fin N) := fun a => I.filter (fun i => 0 < w a ∧ ‖r a o - r a i‖ ≤ R)
  have hterm : ∀ a i j, 0 ≤ w a * contactVec R (r a) i j := fun a i j =>
    mul_nonneg (hw0 a) (contactVec_nonneg R (r a) i j)
  have hcover : I ⊆ Finset.univ.biUnion T := by
    intro i hi
    by_contra hnot
    have hz : ∀ a, w a * contactVec R (r a) o i = 0 := by
      intro a
      by_contra hne
      apply hnot
      rw [Finset.mem_biUnion]
      refine ⟨a, Finset.mem_univ _, Finset.mem_filter.2 ⟨hi, ?_, ?_⟩⟩
      · rcases (hw0 a).lt_or_eq with h | h
        · exact h
        · exact absurd (by rw [← h, zero_mul]) hne
      · by_contra hfar
        apply hne
        simp [contactVec, hfar]
    have hsum : ∑ a, w a * contactVec R (r a) o i = 0 := Finset.sum_eq_zero fun a _ => hz a
    linarith [hpos i hi]
  have hcardT : ∀ a, (T a).card ≤ 12 := by
    intro a
    apply card_le_twelve_of_indep hK R (r a o) (r a) (T a)
    · intro i hi
      rw [norm_sub_rev]
      exact (Finset.mem_filter.1 hi).2.2
    · intro i hi j hj hij
      have hi' := Finset.mem_filter.1 hi
      have hj' := Finset.mem_filter.1 hj
      have hz := hzero i hi'.1 j hj'.1 hij
      have h0 : w a * contactVec R (r a) i j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hterm b i j)).1 hz a (Finset.mem_univ _)
      have hc : contactVec R (r a) i j = 0 := by
        rcases mul_eq_zero.1 h0 with h | h
        · exact absurd h hi'.2.1.ne'
        · exact h
      by_contra hle
      push_neg at hle
      simp [contactVec, hle] at hc
  have hI : I.card ≤ 12 * K := by
    calc I.card ≤ (Finset.univ.biUnion T).card := Finset.card_le_card hcover
      _ ≤ ∑ a, (T a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a : Fin K, 12 := Finset.sum_le_sum fun a _ => hcardT a
      _ = 12 * K := by simp [mul_comm]
  rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℝ) < 12)]
  have : (I.card : ℝ) ≤ 12 * K := by exact_mod_cast hI
  linarith

end ChromatinGCI
