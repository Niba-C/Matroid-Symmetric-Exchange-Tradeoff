import MixedExchange.ProtectedMain
import MixedExchange.ExtractMinor

namespace MixedExchange
noncomputable section
open scoped Matrix

variable {K R J : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

def realLabelDecode (X : Finset J) :
    ↥(realLabels X : Finset (J ⊕ R)) → ↥X := fun j =>
  match j with
  | ⟨Sum.inl x,hx⟩ => ⟨x,(mem_realLabels_inl X x).mp hx⟩
  | ⟨Sum.inr r,hr⟩ => False.elim (not_mem_realLabels_inr X r hr)

theorem rank_real_augmented_le (A : Matrix R J K) (X : Finset J) :
    ((augmentedA A).submatrix id
      (Subtype.val : ↥(realLabels X : Finset (J ⊕ R)) → J ⊕ R)).rank ≤
        (A.submatrix id (Subtype.val : ↥X → J)).rank := by
  let AX : Matrix R ↥X K := A.submatrix id Subtype.val
  let AX' : Matrix R ↥(realLabels X : Finset (J ⊕ R)) K :=
    (augmentedA A).submatrix id Subtype.val
  have he : AX' = AX.submatrix id (realLabelDecode X) := by
    ext i j
    rcases j with ⟨j,hj⟩
    cases j with
    | inl j => rfl
    | inr r => exact False.elim (not_mem_realLabels_inr X r hj)
  rw [show ((augmentedA A).submatrix id
    (Subtype.val : ↥(realLabels X : Finset (J ⊕ R)) → J ⊕ R)).rank = AX'.rank from rfl,
    he]
  exact Matrix.rank_submatrix_le AX id (realLabelDecode X)

theorem aggregate_univ_eq (A : Matrix R J K) (B : Matrix J R K) :
    aggregate A B Finset.univ = A * B := by
  ext i j
  simp [aggregate_apply, Matrix.mul_apply]

/-- An all-field rank-floor exact exchange for rectangular factors with
identity product. The selected rows and selected donor labels are literal,
with both nonsingular minors using the same embedding. -/
theorem rectangular_rank_exchange
    (A : Matrix R J K) (B : Matrix J R K) (hAB : A * B = 1)
    (X Z : Finset J) (hXZ : Disjoint X Z) (hAll : X ∪ Z = Finset.univ)
    (k : ℕ) (hk : k + Z.card ≤ Fintype.card R) :
    ∃ I : Finset R, ∃ f : ↥I ↪ J,
      (A.submatrix Subtype.val f).det ≠ 0 ∧
      (B.submatrix f Subtype.val).det ≠ 0 ∧
      ((Finset.univ.map f) ∩ X).card = k ∧
      Fintype.card R ≤ (A.submatrix id (Subtype.val : ↥X → J)).rank +
        ((Finset.univ.map f) ∩ Z).card := by
  classical
  let X' : Finset (J ⊕ R) := realLabels X
  let Z' : Finset (J ⊕ R) := realLabels Z
  let D' : Finset (J ⊕ R) := dummyLabels
  let A' := augmentedA A
  let B' := augmentedB B
  have hXZ' : Disjoint X' Z' := realLabels_disjoint hXZ
  have hXD' : Disjoint X' D' := real_dummy_disjoint X
  have hZD' : Disjoint Z' D' := real_dummy_disjoint Z
  have hAll' : aggregate A' B' (X' ∪ Z') = 1 := by
    change aggregate (augmentedA A) (augmentedB B) (realLabels X ∪ realLabels Z) = 1
    rw [← realLabels_union, hAll, aggregate_realLabels, aggregate_univ_eq, hAB]
  have hD' : aggregate A' B' D' = 1 := aggregate_dummyLabels A B
  have hk' : k + Z'.card ≤ Fintype.card R := by simpa [Z'] using hk
  obtain ⟨T,hT,_,hCount,hRank⟩ :=
    protected_exchange A' B' X' Z' D' hXZ' hXD' hZD' hAll' hD' k hk'
  obtain ⟨I,f,hf,hA,hB⟩ := augmented_paired_minor A B T hT
  have hRank' := rank_real_augmented_le A X
  change ((augmentedA A).submatrix id
    (Subtype.val : ↥X' → J ⊕ R)).rank ≤ _ at hRank'
  change (T ∩ realLabels X).card = k at hCount
  rw [real_inter_card] at hCount
  have hZ : (T ∩ Z').card = (realPart T ∩ Z).card := real_inter_card T Z
  rw [hZ] at hRank
  refine ⟨I,f,hA,hB,?_,?_⟩
  · rw [hf]
    exact hCount
  · rw [hf]
    change Fintype.card R ≤ ((augmentedA A).submatrix id
      (Subtype.val : ↥X' → J ⊕ R)).rank + (realPart T ∩ Z).card at hRank
    exact le_trans hRank (Nat.add_le_add_right hRank' _)

end
end MixedExchange

#print axioms MixedExchange.rectangular_rank_exchange

