import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators Matrix

namespace MixedExchange

variable {K R J : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

def aggregate (A : Matrix R J K) (B : Matrix J R K)
    (S : Finset J) : Matrix R R K :=
  A.submatrix id (Subtype.val : ↥S → J) * B.submatrix (Subtype.val : ↥S → J) id

def Paired (A : Matrix R J K) (B : Matrix J R K) (S : Finset J) : Prop :=
  ∃ f : R ↪ J, Finset.univ.map f = S ∧
    (A.submatrix id f).det ≠ 0 ∧ (B.submatrix f id).det ≠ 0

theorem paired_card {A : Matrix R J K} {B : Matrix J R K} {S : Finset J}
    (h : Paired A B S) : S.card = Fintype.card R := by
  obtain ⟨f, hf, _, _⟩ := h
  rw [← hf, Finset.card_map, Finset.card_univ]

theorem paired_column {A : Matrix R J K} {B : Matrix J R K} {S : Finset J}
    (h : Paired A B S) {j : J} (hj : j ∈ S) : ∃ i, A i j ≠ 0 := by
  obtain ⟨f,hf,hA,_⟩ := h
  rw [← hf,Finset.mem_map] at hj
  obtain ⟨i,_,hi⟩ := hj
  subst j
  by_contra hn
  push_neg at hn
  apply hA
  apply Matrix.det_eq_zero_of_column_eq_zero i
  intro i'
  exact hn i'

theorem paired_row {A : Matrix R J K} {B : Matrix J R K} {S : Finset J}
    (h : Paired A B S) {j : J} (hj : j ∈ S) : ∃ i, B j i ≠ 0 := by
  obtain ⟨f,hf,_,hB⟩ := h
  rw [← hf,Finset.mem_map] at hj
  obtain ⟨i,_,hi⟩ := hj
  subst j
  by_contra hn
  push_neg at hn
  apply hB
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro i'
  exact hn i'

theorem aggregate_apply (A : Matrix R J K) (B : Matrix J R K)
    (S : Finset J) (i j : R) :
    aggregate A B S i j = ∑ x ∈ S, A i x * B x j := by
  rw [aggregate,Matrix.mul_apply]
  exact Finset.sum_attach S (fun x => A i x * B x j)

theorem aggregate_union {A : Matrix R J K} {B : Matrix J R K}
    {S T : Finset J} (h : Disjoint S T) :
    aggregate A B (S ∪ T) = aggregate A B S + aggregate A B T := by
  ext i j
  simp only [aggregate_apply,Matrix.add_apply]
  exact Finset.sum_union h

theorem aggregate_empty (A : Matrix R J K) (B : Matrix J R K) :
    aggregate A B ∅ = 0 := by
  ext i j
  simp [aggregate_apply]

theorem aggregate_subset_zero {A : Matrix R J K} {B : Matrix J R K}
    {S : Finset J}
    (h : ∀ j ∈ S, (∀ i,A i j=0) ∨ (∀ i,B j i=0)) :
    aggregate A B S = 0 := by
  ext i j
  rw [aggregate_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro x hx
  rcases h x hx with hA|hB
  · rw [hA,zero_mul]
  · rw [hB,mul_zero]

theorem aggregate_transport {R' : Type} [Fintype R'] [DecidableEq R']
    (A : Matrix R J K) (B : Matrix J R K)
    (L : Matrix R' R K) (M : Matrix R R' K) (S : Finset J) :
    aggregate (L * A) (B * M) S = L * aggregate A B S * M := by
  unfold aggregate
  rw [show (L * A).submatrix id (Subtype.val : ↥S → J) =
        L * A.submatrix id Subtype.val from
        Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
  rw [show (B * M).submatrix (Subtype.val : ↥S → J) id =
        B.submatrix Subtype.val id * M from
        Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
  simp only [Matrix.mul_assoc]

end MixedExchange

