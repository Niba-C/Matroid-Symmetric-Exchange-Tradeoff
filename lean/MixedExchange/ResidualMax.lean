import MixedExchange.MaxGram
import MixedExchange.NilpotentSubset
import MixedExchange.ContractionGram

namespace MixedExchange
noncomputable section
open scoped Matrix

variable {K R J R' : Type} [Field K]
  [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
  [Fintype R'] [DecidableEq R']

/-- A maximal nonsingular principal Gram set leaves no nonsingular
nonempty principal Gram set in the normalized Schur residual. -/
theorem residual_no_principal (A : Matrix R J K) (B : Matrix J R K)
    (Z S : Finset J) (C : Contraction A B S R')
    (hSZ : S ⊆ Z) (hS : (principalGram A B S).det ≠ 0)
    (hC : (C.L * C.Rm).det ≠ 0)
    (hMax : ∀ T : Finset J, T ⊆ Z → (principalGram A B T).det ≠ 0 →
        T.card ≤ S.card) :
    let L := (C.L * C.Rm)⁻¹ * C.L
    let A' := L * A
    let B' := B * C.Rm
    NoSmallPrincipal (B' * A') (Z \ S) (Z \ S).card := by
  classical
  let L := (C.L * C.Rm)⁻¹ * C.L
  let A' := L * A
  let B' := B * C.Rm
  change NoSmallPrincipal (B' * A') (Z \ S) (Z \ S).card
  intro T hT ht _
  have hTZ : T ⊆ Z := fun j hj => (Finset.mem_sdiff.mp (hT hj)).1
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro j hs hj
    exact (Finset.mem_sdiff.mp (hT hj)).2 hs
  have hSTZ : S ∪ T ⊆ Z := Finset.union_subset hSZ hTZ
  by_contra hn
  rw [← principalGram_eq A' B' T] at hn
  let AS : Matrix R ↥S K := A.submatrix id Subtype.val
  let BS : Matrix ↥S R K := B.submatrix Subtype.val id
  let AT : Matrix R ↥T K := A.submatrix id Subtype.val
  let BT : Matrix ↥T R K := B.submatrix Subtype.val id
  have hAT : A'.submatrix id (Subtype.val : ↥T → J) = L * AT := by
    ext i j
    simp [A', AT, Matrix.mul_apply]
  have hBT : B'.submatrix (Subtype.val : ↥T → J) id = BT * C.Rm := by
    ext i j
    simp [B', BT, Matrix.mul_apply]
  have heq : principalGram A' B' T =
      BT * (1 - AS * (BS * AS)⁻¹ * BS) * AT := by
    unfold principalGram
    rw [hAT, hBT]
    calc
      (BT * C.Rm) * (L * AT) = BT * (C.Rm * (C.L * C.Rm)⁻¹ * C.L) * AT := by
        simp only [L, Matrix.mul_assoc]
      _ = _ := by rw [C.projection_formula hS hC]
  have hg : (principalGram A B (S ∪ T)).det ≠ 0 :=
    principalGram_union_ne_zero A B S T hST hS (by simpa only [heq] using hn)
  have hm := hMax (S ∪ T) hSTZ hg
  rw [Finset.card_union_of_disjoint hST] at hm
  omega

/-- Removing a common left factor preserves the existence of nonsingular
donor minors in the direction used for lifting. -/
theorem paired_remove_left (A : Matrix R J K) (B : Matrix J R K)
    (M : Matrix R R K) (T : Finset J) (h : Paired (M * A) B T) :
    Paired A B T := by
  obtain ⟨f,hf,hA,hB⟩ := h
  refine ⟨f,hf,?_,hB⟩
  intro hz
  apply hA
  rw [show (M * A).submatrix id f = M * A.submatrix id f from
    Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.det_mul, hz, mul_zero]

end
end MixedExchange

#print axioms MixedExchange.residual_no_principal
#print axioms MixedExchange.paired_remove_left

