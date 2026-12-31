
import MixedExchange.Core
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.Sum

open scoped BigOperators Matrix

namespace MixedExchange
noncomputable section
variable {F R : Type} [Field F] [Fintype R] [DecidableEq R]

/-- Columns from the A-copy indexed by X and standard B-copy columns
indexed by Y. The two summands of the index type distinguish the copies. -/
def jointMatrix (K : Matrix R R F) (X Y : Finset R) :
    Matrix R (↥X ⊕ ↥Y) F :=
  Matrix.of fun i j => match j with
    | Sum.inl x => K i x.val
    | Sum.inr y => if i = y.val then 1 else 0

theorem joint_mulVec_apply (K : Matrix R R F) (X Y : Finset R)
    (v : (↥X ⊕ ↥Y) → F) (i : R) :
    (jointMatrix K X Y).mulVecLin v i =
      (∑ x : ↥X, K i x.val * v (Sum.inl x)) +
      if h : i ∈ Y then v (Sum.inr ⟨i,h⟩) else 0 := by
  classical
  change (∑ d : (↥X ⊕ ↥Y), jointMatrix K X Y i d * v d) = _
  rw [Fintype.sum_sum_type]
  change (∑ x : ↥X, K i x.val * v (Sum.inl x)) +
      (∑ y : ↥Y, (if i = y.val then (1 : F) else 0) * v (Sum.inr y)) = _
  congr 1
  by_cases hi : i ∈ Y
  · rw [dif_pos hi,Finset.sum_eq_single ⟨i,hi⟩]
    · simp
    · intro y _ hy
      have hn : i ≠ y.val := fun h => hy (Subtype.ext h.symm)
      simp [hn]
    · simp
  · rw [dif_neg hi]
    apply Finset.sum_eq_zero
    intro y _
    have hn : i ≠ y.val := fun h => hi (h.symm ▸ y.property)
    simp [hn]

/-- Literal rank identity for projecting away the fixed B-columns Y.
The kernel of the full joint column matrix is linearly equivalent to
the kernel of its projected A-column matrix on the complementary rows. -/
theorem jointMatrix_rank (K : Matrix R R F) (X Y : Finset R) :
    (jointMatrix K X Y).rank =
      Y.card + (K.submatrix
        (Subtype.val : ↥(Finset.univ \ Y) → R)
        (Subtype.val : ↥X → R)).rank := by
  classical
  let H : Finset R := Finset.univ \ Y
  let L : Matrix ↥H ↥X F := K.submatrix Subtype.val Subtype.val
  let M := jointMatrix K X Y
  let e : LinearMap.ker M.mulVecLin ≃ₗ[F] LinearMap.ker L.mulVecLin := {
    toFun := fun v => ⟨fun x => v.val (Sum.inl x), by
      apply LinearMap.mem_ker.mpr
      funext i
      have hh := congrFun (LinearMap.mem_ker.mp v.property) i.val
      change (jointMatrix K X Y).mulVecLin v.val i.val = 0 at hh
      rw [joint_mulVec_apply,dif_neg ((Finset.mem_sdiff.mp i.property).2),add_zero] at hh
      exact hh⟩
    invFun := fun w => ⟨Sum.elim w.val (fun y => -(∑ x : ↥X, K y.val x.val * w.val x)), by
      apply LinearMap.mem_ker.mpr
      funext i
      change (jointMatrix K X Y).mulVecLin
        (Sum.elim w.val (fun y => -(∑ x : ↥X, K y.val x.val * w.val x))) i = 0
      rw [joint_mulVec_apply]
      by_cases hi : i ∈ Y
      · rw [dif_pos hi]
        change (∑ x : ↥X, K i x.val * w.val x) +
          -(∑ x : ↥X, K i x.val * w.val x) = 0
        exact add_neg_cancel _
      · rw [dif_neg hi,add_zero]
        have hhi : i ∈ H := by simp [H,hi]
        exact congrFun (LinearMap.mem_ker.mp w.property) ⟨i,hhi⟩⟩
    left_inv := by
      intro v
      apply Subtype.ext
      funext d
      cases d with
      | inl x => rfl
      | inr y =>
        have hh := congrFun (LinearMap.mem_ker.mp v.property) y.val
        change (jointMatrix K X Y).mulVecLin v.val y.val = 0 at hh
        rw [joint_mulVec_apply,dif_pos y.property] at hh
        change -(∑ x : ↥X, K y.val x.val * v.val (Sum.inl x)) =
          v.val (Sum.inr y)
        linear_combination -hh
    right_inv := by
      intro w
      apply Subtype.ext
      rfl
    map_add' := by
      intro v w
      apply Subtype.ext
      rfl
    map_smul' := by
      intro a v
      apply Subtype.ext
      rfl
  }
  have hM := M.mulVecLin.finrank_range_add_finrank_ker
  have hL := L.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hM hL
  change M.rank + Module.finrank F (LinearMap.ker M.mulVecLin) =
    Fintype.card (↥X ⊕ ↥Y) at hM
  change L.rank + Module.finrank F (LinearMap.ker L.mulVecLin) =
    Fintype.card ↥X at hL
  have he := LinearEquiv.finrank_eq e
  simp only [Fintype.card_sum,Fintype.card_coe] at hM hL
  change M.rank = Y.card + L.rank
  omega

#print axioms joint_mulVec_apply
#print axioms jointMatrix_rank

end
end MixedExchange

