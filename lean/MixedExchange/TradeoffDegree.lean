import MixedExchange.TradeoffLower
import MixedExchange.MaxGram
import MixedExchange.Core

namespace MixedExchange
noncomputable section
open scoped Matrix

variable {K R J : Type} [Field K]
  [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]

/-- A bound on nonsingular principal Gram subsets of ambient labels Y
also bounds all nonsingular principal minors of the Gram matrix on Y. -/
theorem gram_subset_principal_zero (A : Matrix R J K) (B : Matrix J R K)
    (Y : Finset J) (m : ℕ)
    (h : ∀ S : Finset J, S ⊆ Y → (principalGram A B S).det ≠ 0 →
      S.card ≤ m)
    (S : Finset ↥Y) (hs : m < S.card) :
    ((principalGram A B Y).submatrix (Subtype.val : ↥S → ↥Y) Subtype.val).det = 0 := by
  classical
  let f : ↥Y ↪ J := ⟨Subtype.val, Subtype.val_injective⟩
  let T := S.map f
  let g : ↥S → ↥T := fun s =>
    ⟨f s.val, Finset.mem_map.mpr ⟨s.val,s.property,rfl⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply f.injective
      exact congrArg (fun t : ↥T => (t : J)) hab
    · intro t
      obtain ⟨s,hs,he⟩ := Finset.mem_map.mp t.property
      exact ⟨⟨s,hs⟩,Subtype.ext he⟩
  let e : ↥S ≃ ↥T := Equiv.ofBijective g hg
  have hTY : T ⊆ Y := by
    intro j hj
    obtain ⟨s,_,rfl⟩ := Finset.mem_map.mp hj
    exact s.property
  have hTcard : T.card = S.card := by simp [T]
  have hT : (principalGram A B T).det = 0 := by
    by_contra hn
    have hh := h T hTY hn
    omega
  have he : (principalGram A B T).submatrix e e =
      (principalGram A B Y).submatrix (Subtype.val : ↥S → ↥Y) Subtype.val := by
    ext i j
    rfl
  rw [← he, Matrix.det_submatrix_equiv_self, hT]

/-- The sum of the maximal feasible principal Gram sizes of two
complementary rank-one operators is at least the frame dimension. -/
theorem gram_max_card_sum (A : Matrix R J K) (B : Matrix J R K)
    (Y1 Y2 : Finset J) (hSum : aggregate A B Y1 + aggregate A B Y2 = 1)
    (a1 a2 : ℕ) (ha1 : a1 ≤ Y1.card) (ha2 : a2 ≤ Y2.card)
    (h1 : ∀ S : Finset J, S ⊆ Y1 → (principalGram A B S).det ≠ 0 →
      S.card ≤ a1)
    (h2 : ∀ S : Finset J, S ⊆ Y2 → (principalGram A B S).det ≠ 0 →
      S.card ≤ a2) :
    Fintype.card R ≤ a1 + a2 := by
  let A1 : Matrix R ↥Y1 K := A.submatrix id Subtype.val
  let B1 : Matrix ↥Y1 R K := B.submatrix Subtype.val id
  let A2 : Matrix R ↥Y2 K := A.submatrix id Subtype.val
  let B2 : Matrix ↥Y2 R K := B.submatrix Subtype.val id
  have hG1 : ∀ S : Finset ↥Y1, a1 < S.card →
      ((B1 * A1).submatrix (Subtype.val : ↥S → ↥Y1) Subtype.val).det = 0 :=
    gram_subset_principal_zero A B Y1 a1 h1
  have hG2 : ∀ S : Finset ↥Y2, a2 < S.card →
      ((B2 * A2).submatrix (Subtype.val : ↥S → ↥Y2) Subtype.val).det = 0 :=
    gram_subset_principal_zero A B Y2 a2 h2
  have hCard : a1 ≤ Fintype.card ↥Y1 := by simpa using ha1
  have hLow := detPencil_complement_lower A1 B1 a1 hCard hG1
  have hComp : 1 - A1 * B1 = A2 * B2 := by
    change A1 * B1 + A2 * B2 = 1 at hSum
    rw [← hSum, add_sub_cancel_left]
  rw [hComp] at hLow
  have hUp : (detPencil (A2 * B2)).natDegree ≤ a2 := by
    rw [detPencil_mul_comm]
    exact detPencil_degree_le (B2 * A2) a2 hG2
  omega

end
end MixedExchange

#print axioms MixedExchange.gram_max_card_sum

