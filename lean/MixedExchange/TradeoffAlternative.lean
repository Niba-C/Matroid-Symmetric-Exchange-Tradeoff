import MixedExchange.TradeoffRect
import MixedExchange.TradeoffLiteral

namespace MixedExchange
noncomputable section
open scoped Matrix

variable {K R J : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

/-- Either achieve an arbitrary exact opposite count, or obtain a large
exchange using only the protected side. The additive form of the size
inequality covers also p greater than the row rank. -/
theorem rectangular_protected_or_quota
    (A : Matrix R J K) (B : Matrix J R K) (hAB : A * B = 1)
    (Y₁ Y₂ : Finset J) (hDis : Disjoint Y₁ Y₂) (hAll : Y₁ ∪ Y₂ = Finset.univ)
    (p : ℕ) :
    ∃ I : Finset R, ∃ f : ↥I ↪ J,
      (A.submatrix Subtype.val f).det ≠ 0 ∧
      (B.submatrix f Subtype.val).det ≠ 0 ∧
      ((Finset.univ.map f ⊆ Y₁ ∧ Fintype.card R + 1 ≤ (Finset.univ.map f).card + p) ∨
        ((Finset.univ.map f) ∩ Y₂).card = p) := by
  classical
  let Z : Finset (J ⊕ R) := realLabels Y₁
  obtain ⟨S,hSZ,hS,hMax⟩ := exists_max_principalGram (augmentedA A) (augmentedB B) Z
  have hRev : Y₂ ∪ Y₁ = Finset.univ := by rwa [Finset.union_comm]
  by_cases hp : p ≤ Fintype.card R - S.card
  · obtain ⟨I,f,hA,hB,hCount,_⟩ :=
      rectangular_protected_count A B hAB Y₂ Y₁ hDis.symm hRev S hSZ hS hMax p hp
    exact ⟨I,f,hA,hB,Or.inr hCount⟩
  · obtain ⟨I,f,hA,hB,hCount,hFloor⟩ :=
      rectangular_protected_count A B hAB Y₂ Y₁ hDis.symm hRev S hSZ hS hMax 0 (Nat.zero_le _)
    have he : (Finset.univ.map f) ∩ Y₂ = ∅ := Finset.card_eq_zero.mp hCount
    have hSub : Finset.univ.map f ⊆ Y₁ := by
      intro j hj
      have hmem : j ∈ Y₁ ∪ Y₂ := by rw [hAll]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp hmem with h | h
      · exact h
      · have h0 : j ∈ (Finset.univ.map f) ∩ Y₂ := Finset.mem_inter.mpr ⟨hj,h⟩
        rw [he] at h0
        exact False.elim (Finset.notMem_empty j h0)
    have hcard : ((Finset.univ.map f) ∩ Y₁).card ≤ (Finset.univ.map f).card :=
      Finset.card_le_card Finset.inter_subset_left
    exact ⟨I,f,hA,hB,Or.inl ⟨hSub,by omega⟩⟩

/-- Literal normalized-square form of the arbitrary quota alternative. -/
theorem literal_protected_or_quota
    (K₀ : Matrix R R K) (hK₀ : K₀.det ≠ 0)
    (X Y₁ Y₂ : Finset R) (hDis : Disjoint Y₁ Y₂) (hAll : Y₁ ∪ Y₂ = Finset.univ)
    (p : ℕ) :
    ∃ E : TradeoffExchange K₀ X,
      (E.V ⊆ Y₁ ∧ X.card + 1 ≤ E.V.card + p) ∨ (E.V ∩ Y₂).card = p := by
  classical
  let A : Matrix ↥X R K := K₀⁻¹.submatrix Subtype.val id
  let B : Matrix R ↥X K := K₀.submatrix id Subtype.val
  have hAB : A * B = 1 := by
    have he := Matrix.nonsing_inv_mul K₀ (isUnit_iff_ne_zero.mpr hK₀)
    ext i j
    have hh := congrArg (fun M : Matrix R R K => M i.val j.val) he
    simpa [A,B,Matrix.mul_apply,Matrix.one_apply] using hh
  obtain ⟨I,f,hA,hB,hAlt⟩ := rectangular_protected_or_quota A B hAB Y₁ Y₂ hDis hAll p
  let t : ↥I ↪ R := (finsetInclusion I).trans (finsetInclusion X)
  obtain ⟨E,_,hV⟩ := tradeoff_exchange_of_minors K₀ hK₀ X t f
    (fun i => i.val.property) hB hA
  refine ⟨E,?_⟩
  rw [hV]
  simpa using hAlt

end
end MixedExchange

#print axioms MixedExchange.rectangular_protected_or_quota
#print axioms MixedExchange.literal_protected_or_quota

