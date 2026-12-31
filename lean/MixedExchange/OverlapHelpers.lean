
import MixedExchange.HistoricalLiteral

open scoped BigOperators Matrix
namespace MixedExchange
noncomputable section

variable {F R : Type} [Field F] [Fintype R] [DecidableEq R]

/-- Deleting shared identity columns and their rows preserves determinant. -/
theorem shared_restriction_det (K : Matrix R R F) (C : Finset R)
    (hC : ∀ i c, c ∈ C → K i c = (1 : Matrix R R F) i c) :
    (K.submatrix (Subtype.val : ↥(Finset.univ \ C) → R) Subtype.val).det = K.det := by
  classical
  let H : Finset R := Finset.univ \ C
  have hp : Matrix.of (H.piecewise K.transpose.row (Matrix.row (1 : Matrix R R F))) =
      K.transpose := by
    ext i j
    by_cases hi : i ∈ H
    · simp [hi]
    · have hiC : i ∈ C := by simpa [H] using hi
      change (H.piecewise K.transpose.row (Matrix.row (1 : Matrix R R F)) i) j = K j i
      rw [Finset.piecewise_eq_of_notMem _ _ _ hi,hC j i hiC]
      simp [Matrix.one_apply,eq_comm]
  have hd := Matrix.det_piecewise_one_eq_submatrix_det K.transpose H
  rw [hp] at hd
  change K.transpose.det =
      ((K.submatrix (Subtype.val : ↥H → R) Subtype.val).transpose).det at hd
  simpa only [Matrix.det_transpose] using hd.symm

/-- The inverse transition restricted off the shared columns is the
inverse of the restricted transition. -/
theorem shared_restriction_inv (K : Matrix R R F) (hK : K.det ≠ 0)
    (C : Finset R)
    (hC : ∀ i c, c ∈ C → K i c = (1 : Matrix R R F) i c) :
    K⁻¹.submatrix (Subtype.val : ↥(Finset.univ \ C) → R)
      (Subtype.val : ↥(Finset.univ \ C) → R) =
      (K.submatrix (Subtype.val : ↥(Finset.univ \ C) → R)
        (Subtype.val : ↥(Finset.univ \ C) → R))⁻¹ := by
  classical
  let H : Finset R := Finset.univ \ C
  let K₀ : Matrix ↥H ↥H F := K.submatrix Subtype.val Subtype.val
  let Q : Matrix ↥H ↥H F := K⁻¹.submatrix Subtype.val Subtype.val
  have hK₀ : K₀.det ≠ 0 := by
    change (K.submatrix (Subtype.val : ↥(Finset.univ \ C) → R) Subtype.val).det ≠ 0
    rwa [shared_restriction_det K C hC]
  have hp : K₀ * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ x : ↥H, K i.val x.val * K⁻¹ x.val j.val) =
      (1 : Matrix ↥H ↥H F) i j
    rw [Finset.sum_coe_sort H (fun x => K i.val x * K⁻¹ x j.val)]
    have hs : (∑ x ∈ H, K i.val x * K⁻¹ x j.val) =
        ∑ x ∈ Finset.univ, K i.val x * K⁻¹ x j.val := by
      apply Finset.sum_subset (Finset.subset_univ H)
      intro x _ hx
      have hxC : x ∈ C := by simpa [H] using hx
      have hne : i.val ≠ x := fun hh => (Finset.mem_sdiff.mp i.property).2 (hh.symm ▸ hxC)
      simp [hC i.val x hxC,Matrix.one_apply,hne]
    rw [hs]
    have hh := congrArg (fun M : Matrix R R F => M i.val j.val)
      (Matrix.mul_nonsing_inv K (isUnit_iff_ne_zero.mpr hK))
    rw [Matrix.mul_apply,Matrix.one_apply] at hh
    rw [Matrix.one_apply]
    by_cases h : i = j
    · subst j
      simpa only [if_pos rfl] using hh
    · have hn : i.val ≠ j.val := fun h' => h (Subtype.ext h')
      simpa only [if_neg h,if_neg hn] using hh
  have he := congrArg (fun M : Matrix ↥H ↥H F => K₀⁻¹ * M) hp
  rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hK₀),
    Matrix.one_mul,Matrix.mul_one] at he
  exact he

theorem map_complement_in_subtype (H : Finset R) (S : Finset ↥H) :
    (Finset.univ \ S).map (finsetInclusion H) =
      H \ S.map (finsetInclusion H) := by
  classical
  ext j
  constructor
  · intro hj
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hj
    have him : i.val ∈ H := i.property
    change i.val = j at he
    refine Finset.mem_sdiff.mpr ⟨he ▸ him,?_⟩
    intro hh
    obtain ⟨i',hi',he'⟩ := Finset.mem_map.mp hh
    have ee : i' = i := (finsetInclusion H).injective (he'.trans he.symm)
    exact (Finset.mem_sdiff.mp hi).2 (ee ▸ hi')
  · intro hj
    obtain ⟨hjH,hjS⟩ := Finset.mem_sdiff.mp hj
    let i : ↥H := ⟨j,hjH⟩
    refine Finset.mem_map.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    intro hi
    exact hjS (Finset.mem_map.mpr ⟨i,hi,rfl⟩)

/-- The rank of the projected joint A/B columns is bounded by their
original joint-column rank. No representability assumption beyond K itself. -/
theorem projected_joint_rank_le (K : Matrix R R F) (H : Finset R)
    (X₀ Y₀ : Finset ↥H) (X Y : Finset R)
    (hX : ∀ x ∈ X₀, x.val ∈ X) (hY : ∀ y ∈ Y₀, y.val ∈ Y) :
    (jointMatrix (K.submatrix (Subtype.val : ↥H → R) Subtype.val) X₀ Y₀).rank ≤
      (jointMatrix K X Y).rank := by
  classical
  let a : ↥X₀ → ↥X := fun x => ⟨x.val.val,hX x.val x.property⟩
  let b : ↥Y₀ → ↥Y := fun y => ⟨y.val.val,hY y.val y.property⟩
  have he : (jointMatrix K X Y).submatrix (Subtype.val : ↥H → R) (Sum.map a b) =
      jointMatrix (K.submatrix (Subtype.val : ↥H → R) Subtype.val) X₀ Y₀ := by
    ext i j
    cases j with
    | inl x => rfl
    | inr y =>
      change (if i.val = y.val.val then (1 : F) else 0) =
        (if i = y.val then 1 else 0)
      by_cases h : i = y.val
      · simp [h]
      · have hn : i.val ≠ y.val.val := fun hh => h (Subtype.ext hh)
        simp [h,hn]
  have hr := Matrix.rank_submatrix_le (jointMatrix K X Y)
    (Subtype.val : ↥H → R) (Sum.map a b)
  rwa [he] at hr

#print axioms shared_restriction_det
#print axioms shared_restriction_inv
#print axioms map_complement_in_subtype
#print axioms projected_joint_rank_le

end
end MixedExchange

