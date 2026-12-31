
import MixedExchange.Core

open scoped BigOperators Matrix

namespace MixedExchange
noncomputable section
variable {F R J : Type} [Field F] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

/-- Deleting columns lowers rank by no more than the number deleted.
The proof injects the smaller column-map kernel by zero extension. -/
theorem restrict_columns_rank_drop (A : Matrix R J F)
    (X W : Finset J) (hWX : W ⊆ X) :
    (A.submatrix id (Subtype.val : ↥X → J)).rank ≤
      (A.submatrix id (Subtype.val : ↥W → J)).rank + (X.card - W.card) := by
  classical
  let M : Matrix R ↥X F := A.submatrix id Subtype.val
  let N : Matrix R ↥W F := A.submatrix id Subtype.val
  let ext (v : ↥W → F) (j : J) : F := if h : j ∈ W then v ⟨j,h⟩ else 0
  have hExt (v : ↥W → F) (i : R) :
      M.mulVecLin (fun x => ext v x.val) i = N.mulVecLin v i := by
    change (∑ x : ↥X, A i x.val * ext v x.val) =
      ∑ x : ↥W, A i x.val * v x
    rw [Finset.sum_coe_sort X (fun x => A i x * ext v x)]
    have hsum : (∑ j ∈ W, A i j * ext v j) = ∑ j ∈ X, A i j * ext v j := by
      apply Finset.sum_subset hWX
      intro j hj hn
      simp [ext,hn]
    rw [←hsum,←Finset.sum_coe_sort W (fun x => A i x * ext v x)]
    apply Finset.sum_congr rfl
    intro x _
    simp [ext,x.property]
  let l : LinearMap.ker N.mulVecLin →ₗ[F] LinearMap.ker M.mulVecLin := {
    toFun := fun v => ⟨fun x => ext v.val x.val, by
      apply LinearMap.mem_ker.mpr
      funext i
      rw [hExt]
      exact congrFun (LinearMap.mem_ker.mp v.property) i⟩
    map_add' := by
      intro v w
      apply Subtype.ext
      funext x
      by_cases hx : x.val ∈ W <;> simp [ext,hx]
    map_smul' := by
      intro a v
      apply Subtype.ext
      funext x
      by_cases hx : x.val ∈ W <;> simp [ext,hx]
  }
  have hinj : Function.Injective l := by
    intro v w hv
    apply Subtype.ext
    funext x
    have hh : x.val ∈ X := hWX x.property
    have he := congrArg (fun z : LinearMap.ker M.mulVecLin => z.val ⟨x.val,hh⟩) hv
    change ext v.val x.val = ext w.val x.val at he
    simpa only [ext,dif_pos x.property,Subtype.eta] using he
  have hk := LinearMap.finrank_le_finrank_of_injective (f := l) hinj
  have hM := M.mulVecLin.finrank_range_add_finrank_ker
  have hN := N.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hM hN
  change M.rank + Module.finrank F (LinearMap.ker M.mulVecLin) = Fintype.card ↥X at hM
  change N.rank + Module.finrank F (LinearMap.ker N.mulVecLin) = Fintype.card ↥W at hN
  rw [Fintype.card_coe] at hM hN
  have hcard := Finset.card_le_card hWX
  change M.rank ≤ N.rank + (X.card - W.card)
  omega

#print axioms restrict_columns_rank_drop

end
end MixedExchange

