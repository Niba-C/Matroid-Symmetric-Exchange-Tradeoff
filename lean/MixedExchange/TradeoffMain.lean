import MixedExchange.TradeoffRect
import MixedExchange.TradeoffDegree

namespace MixedExchange
noncomputable section
open scoped Matrix

variable {K R J : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

/-- All-field two-sided exact-count tradeoff. Each of two common rectangular
minors has its own prescribed opposite-side count; together their protected
side counts cover the entire row rank. This is an endpoint statement. -/
theorem rectangular_count_tradeoff
    (A : Matrix R J K) (B : Matrix J R K) (hAB : A * B = 1)
    (Y₁ Y₂ : Finset J) (hDis : Disjoint Y₁ Y₂) (hAll : Y₁ ∪ Y₂ = Finset.univ)
    (p₁ p₂ : ℕ) (hp₁ : p₁ ≤ Fintype.card R - Y₁.card)
    (hp₂ : p₂ ≤ Fintype.card R - Y₂.card) :
    ∃ I₁ : Finset R, ∃ f₁ : ↥I₁ ↪ J,
      ∃ I₂ : Finset R, ∃ f₂ : ↥I₂ ↪ J,
      (A.submatrix Subtype.val f₁).det ≠ 0 ∧
      (B.submatrix f₁ Subtype.val).det ≠ 0 ∧
      (A.submatrix Subtype.val f₂).det ≠ 0 ∧
      (B.submatrix f₂ Subtype.val).det ≠ 0 ∧
      ((Finset.univ.map f₁) ∩ Y₂).card = p₁ ∧
      ((Finset.univ.map f₂) ∩ Y₁).card = p₂ ∧
      Fintype.card R ≤ ((Finset.univ.map f₁) ∩ Y₁).card +
        ((Finset.univ.map f₂) ∩ Y₂).card := by
  classical
  let Z₁ : Finset (J ⊕ R) := realLabels Y₁
  let Z₂ : Finset (J ⊕ R) := realLabels Y₂
  let A' := augmentedA A
  let B' := augmentedB B
  obtain ⟨S₁,hS₁Z,hS₁,hMax₁⟩ := exists_max_principalGram A' B' Z₁
  obtain ⟨S₂,hS₂Z,hS₂,hMax₂⟩ := exists_max_principalGram A' B' Z₂
  have ha₁ : S₁.card ≤ Z₁.card := Finset.card_le_card hS₁Z
  have ha₂ : S₂.card ≤ Z₂.card := Finset.card_le_card hS₂Z
  have hAgg : aggregate A' B' Z₁ + aggregate A' B' Z₂ = 1 := by
    rw [← aggregate_union (realLabels_disjoint hDis : Disjoint Z₁ Z₂)]
    change aggregate (augmentedA A) (augmentedB B) (realLabels Y₁ ∪ realLabels Y₂) = 1
    rw [← realLabels_union,hAll,aggregate_realLabels,aggregate_univ_eq,hAB]
  have hDegree : Fintype.card R ≤ S₁.card + S₂.card :=
    gram_max_card_sum A' B' Z₁ Z₂ hAgg S₁.card S₂.card ha₁ ha₂ hMax₁ hMax₂
  have hq₁ : p₁ ≤ Fintype.card R - S₁.card := by
    change S₁.card ≤ (realLabels Y₁ : Finset (J ⊕ R)).card at ha₁
    rw [card_realLabels] at ha₁
    omega
  have hq₂ : p₂ ≤ Fintype.card R - S₂.card := by
    change S₂.card ≤ (realLabels Y₂ : Finset (J ⊕ R)).card at ha₂
    rw [card_realLabels] at ha₂
    omega
  have hAllRev : Y₂ ∪ Y₁ = Finset.univ := by rwa [Finset.union_comm]
  obtain ⟨I₁,f₁,hA₁,hB₁,hCount₁,hFloor₁⟩ :=
    rectangular_protected_count A B hAB Y₂ Y₁ hDis.symm hAllRev S₁ hS₁Z hS₁ hMax₁ p₁ hq₁
  obtain ⟨I₂,f₂,hA₂,hB₂,hCount₂,hFloor₂⟩ :=
    rectangular_protected_count A B hAB Y₁ Y₂ hDis hAll S₂ hS₂Z hS₂ hMax₂ p₂ hq₂
  exact ⟨I₁,f₁,I₂,f₂,hA₁,hB₁,hA₂,hB₂,hCount₁,hCount₂,
    hDegree.trans (Nat.add_le_add hFloor₁ hFloor₂)⟩

end
end MixedExchange

#print axioms MixedExchange.rectangular_count_tradeoff

