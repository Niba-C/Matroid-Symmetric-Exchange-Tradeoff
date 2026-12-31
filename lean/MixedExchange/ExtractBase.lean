import MixedExchange.Frame
import MixedExchange.MaxGram
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace MixedExchange
noncomputable section
open scoped Matrix

variable {K R J : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

/-- Nonvanishing under independent equivalences of rows and columns. -/
theorem det_reindex_ne_zero {R' : Type} [Fintype R'] [DecidableEq R']
    (M : Matrix R R K) (e f : R' ≃ R) (hM : M.det ≠ 0) :
    (M.submatrix e f).det ≠ 0 := by
  classical
  have hMone := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)
  have hp : (M.submatrix e f) * (M⁻¹.submatrix f e) = 1 := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ f.bijective, hMone]
    ext i j
    simp [Matrix.one_apply, e.injective.eq_iff]
  have hd := congrArg Matrix.det hp
  rw [Matrix.det_mul, Matrix.det_one] at hd
  intro hn
  rw [hn, zero_mul] at hd
  exact zero_ne_one hd

/-- Embeddings with the same literal finite image differ by an index
equivalence. -/
theorem embedding_equiv_of_map_eq {R' W : Type}
    [Fintype R'] [DecidableEq R'] [DecidableEq W]
    (f : R' ↪ W) (g : R ↪ W)
    (h : Finset.univ.map f = Finset.univ.map g) :
    ∃ e : R' ≃ R, ∀ i, g (e i) = f i := by
  classical
  have hex (i : R') : ∃ j : R, g j = f i := by
    have hm : f i ∈ Finset.univ.map g := by
      rw [← h]
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hm
    exact ⟨j,hj⟩
  choose u hu using hex
  have hi : Function.Injective u := by
    intro a b hab
    apply f.injective
    rw [← hu a, ← hu b, hab]
  have hs : Function.Surjective u := by
    intro j
    have hm : g j ∈ Finset.univ.map f := by
      rw [h]
      exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hm
    exact ⟨i,g.injective ((hu i).trans hi)⟩
  exact ⟨Equiv.ofBijective u ⟨hi,hs⟩, hu⟩

def realPart (T : Finset (J ⊕ R)) : Finset J :=
  Finset.univ.filter (fun j => Sum.inl j ∈ T)
def dummyPart (T : Finset (J ⊕ R)) : Finset R :=
  Finset.univ.filter (fun i => Sum.inr i ∈ T)

@[simp] theorem mem_realPart (T : Finset (J ⊕ R)) (j : J) :
    j ∈ realPart T ↔ Sum.inl j ∈ T := by simp [realPart]
@[simp] theorem mem_dummyPart (T : Finset (J ⊕ R)) (i : R) :
    i ∈ dummyPart T ↔ Sum.inr i ∈ T := by simp [dummyPart]

theorem labels_parts (T : Finset (J ⊕ R)) :
    realLabels (realPart T) ∪ (dummyPart T).map dummyEmbedding = T := by
  ext x
  cases x <;> simp [dummyEmbedding, Finset.mem_map]

theorem card_parts (T : Finset (J ⊕ R)) :
    T.card = (realPart T).card + (dummyPart T).card := by
  have hd : Disjoint (realLabels (realPart T)) ((dummyPart T).map dummyEmbedding) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    cases x <;> simp [dummyEmbedding, Finset.mem_map] at hx hy
  calc
    T.card = (realLabels (realPart T) ∪ (dummyPart T).map dummyEmbedding).card :=
      congrArg Finset.card (labels_parts T).symm
    _ = (realPart T).card + (dummyPart T).card := by
      rw [Finset.card_union_of_disjoint hd, card_realLabels, Finset.card_map]

theorem real_inter_card (T : Finset (J ⊕ R)) (S : Finset J) :
    (T ∩ realLabels S).card = (realPart T ∩ S).card := by
  have ha : T ∩ realLabels S = realLabels (realPart T ∩ S) := by
    ext x
    cases x <;> simp
  rw [ha, card_realLabels]

theorem realPart_mono {T U : Finset (J ⊕ R)} (h : T ⊆ U) :
    realPart T ⊆ realPart U := by
  intro j hj
  exact (mem_realPart U j).mpr (h ((mem_realPart T j).mp hj))

def splitRowEquiv (D : Finset R) :
    (↥((Finset.univ : Finset R) \ D) ⊕ ↥D) ≃ R :=
  Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) (by
    constructor
    · intro x y h
      cases x with
      | inl a =>
        cases y with
        | inl b => exact congrArg Sum.inl (Subtype.ext h)
        | inr b =>
          have h' : a.val = b.val := h
          exact False.elim ((Finset.mem_sdiff.mp a.property).2 (h'.symm ▸ b.property))
      | inr a =>
        cases y with
        | inl b =>
          have h' : a.val = b.val := h
          exact False.elim ((Finset.mem_sdiff.mp b.property).2 (h' ▸ a.property))
        | inr b => exact congrArg Sum.inr (Subtype.ext h)
    · intro i
      by_cases hi : i ∈ D
      · exact ⟨Sum.inr ⟨i,hi⟩,rfl⟩
      · exact ⟨Sum.inl ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩⟩,rfl⟩)

end
end MixedExchange

#print axioms MixedExchange.det_reindex_ne_zero
#print axioms MixedExchange.card_parts

