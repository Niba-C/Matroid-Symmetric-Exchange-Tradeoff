import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Powerset

namespace MixedExchange
noncomputable section
open scoped Matrix

variable {K R J : Type*} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

/-- The principal Gram matrix associated with a finite label set. -/
def principalGram (A : Matrix R J K) (B : Matrix J R K) (S : Finset J) :
    Matrix ↥S ↥S K :=
  B.submatrix Subtype.val id * A.submatrix id Subtype.val

theorem principalGram_eq (A : Matrix R J K) (B : Matrix J R K) (S : Finset J) :
    principalGram A B S = (B * A).submatrix Subtype.val Subtype.val := by
  ext i j
  simp [principalGram, Matrix.mul_apply]

theorem principalGram_empty (A : Matrix R J K) (B : Matrix J R K) :
    principalGram A B (∅ : Finset J) = 1 := by
  ext i j
  exact False.elim (Finset.notMem_empty i.val i.property)

theorem exists_max_principalGram (A : Matrix R J K) (B : Matrix J R K)
    (Z : Finset J) :
    ∃ S : Finset J, S ⊆ Z ∧ (principalGram A B S).det ≠ 0 ∧
      ∀ T : Finset J, T ⊆ Z → (principalGram A B T).det ≠ 0 →
        T.card ≤ S.card := by
  classical
  let F := Z.powerset.filter (fun S => (principalGram A B S).det ≠ 0)
  have hF : F.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [F, principalGram_empty]
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image F Finset.card hF
  have hm := Finset.mem_filter.mp hS
  refine ⟨S, Finset.mem_powerset.mp hm.1, hm.2, ?_⟩
  intro T hT ht
  exact hmax T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT, ht⟩)

/-- Index a disjoint union by the sum of the two subtype index sets. -/
def disjointUnionEquiv (S T : Finset J) (hST : Disjoint S T) :
    (↥S ⊕ ↥T) ≃ ↥(S ∪ T) :=
  Equiv.ofBijective
    (Sum.elim (fun s : ↥S => ⟨s.val, Finset.mem_union_left T s.property⟩)
      (fun t : ↥T => ⟨t.val, Finset.mem_union_right S t.property⟩)) (by
        constructor
        · intro x y he
          cases x with
          | inl s =>
            cases y with
            | inl t =>
              have he' : s.val = t.val := congrArg (fun x : ↥(S ∪ T) => x.val) he
              exact congrArg Sum.inl (Subtype.ext he')
            | inr t =>
              have he' : s.val = t.val := congrArg (fun x : ↥(S ∪ T) => x.val) he
              exact False.elim ((Finset.disjoint_left.mp hST) s.property
                (he'.symm ▸ t.property))
          | inr s =>
            cases y with
            | inl t =>
              have he' : s.val = t.val := congrArg (fun x : ↥(S ∪ T) => x.val) he
              exact False.elim ((Finset.disjoint_left.mp hST) t.property
                (he' ▸ s.property))
            | inr t =>
              have he' : s.val = t.val := congrArg (fun x : ↥(S ∪ T) => x.val) he
              exact congrArg Sum.inr (Subtype.ext he')
        · intro x
          rcases Finset.mem_union.mp x.property with hs | ht
          · exact ⟨Sum.inl ⟨x.val, hs⟩, rfl⟩
          · exact ⟨Sum.inr ⟨x.val, ht⟩, rfl⟩)

theorem principalGram_union_blocks (A : Matrix R J K) (B : Matrix J R K)
    (S T : Finset J) (hST : Disjoint S T) :
    let e := disjointUnionEquiv S T hST
    let AS : Matrix R ↥S K := A.submatrix id Subtype.val
    let BS : Matrix ↥S R K := B.submatrix Subtype.val id
    let AT : Matrix R ↥T K := A.submatrix id Subtype.val
    let BT : Matrix ↥T R K := B.submatrix Subtype.val id
    (principalGram A B (S ∪ T)).submatrix e e =
      Matrix.fromBlocks (BS * AS) (BS * AT) (BT * AS) (BT * AT) := by
  classical
  dsimp only
  ext i j
  cases i <;> cases j <;> rfl

/-- Lifting a nonsingular Gram submatrix of the Schur residual. -/
theorem principalGram_union_ne_zero (A : Matrix R J K) (B : Matrix J R K)
    (S T : Finset J) (hST : Disjoint S T)
    (hS : (principalGram A B S).det ≠ 0)
    (hT : let AS : Matrix R ↥S K := A.submatrix id Subtype.val
          let BS : Matrix ↥S R K := B.submatrix Subtype.val id
          let AT : Matrix R ↥T K := A.submatrix id Subtype.val
          let BT : Matrix ↥T R K := B.submatrix Subtype.val id
          (BT * (1 - AS * (BS * AS)⁻¹ * BS) * AT).det ≠ 0) :
    (principalGram A B (S ∪ T)).det ≠ 0 := by
  classical
  let AS : Matrix R ↥S K := A.submatrix id Subtype.val
  let BS : Matrix ↥S R K := B.submatrix Subtype.val id
  let AT : Matrix R ↥T K := A.submatrix id Subtype.val
  let BT : Matrix ↥T R K := B.submatrix Subtype.val id
  have hS' : (BS * AS).det ≠ 0 := hS
  letI := Matrix.invertibleOfIsUnitDet (BS * AS) (isUnit_iff_ne_zero.mpr hS')
  have hSchur :
      BT * AT - (BT * AS) * (BS * AS)⁻¹ * (BS * AT) =
        BT * (1 - AS * (BS * AS)⁻¹ * BS) * AT := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hblock := Matrix.det_fromBlocks₁₁ (BS * AS) (BS * AT) (BT * AS) (BT * AT)
  rw [Matrix.invOf_eq_nonsing_inv, hSchur] at hblock
  have hB : (Matrix.fromBlocks (BS * AS) (BS * AT) (BT * AS) (BT * AT)).det ≠ 0 := by
    rw [hblock]
    exact mul_ne_zero hS' hT
  have hE := principalGram_union_blocks A B S T hST
  change (principalGram A B (S ∪ T)).submatrix (disjointUnionEquiv S T hST)
      (disjointUnionEquiv S T hST) =
    Matrix.fromBlocks (BS * AS) (BS * AT) (BT * AS) (BT * AT) at hE
  rw [← hE, Matrix.det_submatrix_equiv_self] at hB
  exact hB

end
end MixedExchange

#print axioms MixedExchange.exists_max_principalGram
#print axioms MixedExchange.principalGram_union_ne_zero

