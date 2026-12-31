import MixedExchange.TradeoffQuota
import MixedExchange.RectangularRank

namespace MixedExchange
noncomputable section
open scoped Matrix

variable {K R J : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

/-- A cardinal-maximum principal Gram set on the protected side can be
included while prescribing the opposite-side count. Dummy elimination
returns actual simultaneous nonzero minors, with no auxiliary labels. -/
theorem rectangular_protected_count
    (A : Matrix R J K) (B : Matrix J R K) (hAB : A * B = 1)
    (X Z : Finset J) (hXZ : Disjoint X Z) (hAll : X ∪ Z = Finset.univ)
    (S : Finset (J ⊕ R)) (hSZ : S ⊆ realLabels Z)
    (hS : (principalGram (augmentedA A) (augmentedB B) S).det ≠ 0)
    (hMax : ∀ T : Finset (J ⊕ R), T ⊆ realLabels Z →
      (principalGram (augmentedA A) (augmentedB B) T).det ≠ 0 → T.card ≤ S.card)
    (k : ℕ) (hk : k ≤ Fintype.card R - S.card) :
    ∃ I : Finset R, ∃ f : ↥I ↪ J,
      (A.submatrix Subtype.val f).det ≠ 0 ∧
      (B.submatrix f Subtype.val).det ≠ 0 ∧
      ((Finset.univ.map f) ∩ X).card = k ∧
      S.card ≤ ((Finset.univ.map f) ∩ Z).card := by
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
  obtain ⟨T,hT,_,hCount,_,hFloor⟩ :=
    protected_max_exchange A' B' X' Z' D' hXZ' hXD' hZD' hAll' hD' S hSZ hS hMax k hk
  obtain ⟨I,f,hf,hA,hB⟩ := augmented_paired_minor A B T hT
  change (T ∩ realLabels X).card = k at hCount
  rw [real_inter_card] at hCount
  change S.card ≤ (T ∩ realLabels Z).card at hFloor
  rw [real_inter_card] at hFloor
  refine ⟨I,f,hA,hB,?_,?_⟩
  · rw [hf]
    exact hCount
  · rw [hf]
    exact hFloor

end
end MixedExchange

#print axioms MixedExchange.rectangular_protected_count

