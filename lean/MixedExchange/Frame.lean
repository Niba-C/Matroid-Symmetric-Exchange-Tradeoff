import MixedExchange.Core
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace MixedExchange
noncomputable section
open scoped Matrix BigOperators

variable {K R J : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

def realEmbedding : J ↪ J ⊕ R := ⟨Sum.inl, Sum.inl_injective⟩
def dummyEmbedding : R ↪ J ⊕ R := ⟨Sum.inr, Sum.inr_injective⟩
def realLabels (S : Finset J) : Finset (J ⊕ R) := S.map realEmbedding
def dummyLabels : Finset (J ⊕ R) := Finset.univ.map dummyEmbedding

@[simp] theorem mem_realLabels_inl (S : Finset J) (j : J) :
    Sum.inl j ∈ (realLabels S : Finset (J ⊕ R)) ↔ j ∈ S := by
  simp [realLabels, realEmbedding, Finset.mem_map]

@[simp] theorem not_mem_realLabels_inr (S : Finset J) (i : R) :
    Sum.inr i ∉ (realLabels S : Finset (J ⊕ R)) := by
  simp [realLabels, realEmbedding, Finset.mem_map]

@[simp] theorem mem_dummyLabels_inr (i : R) :
    Sum.inr i ∈ (dummyLabels : Finset (J ⊕ R)) := by
  simp [dummyLabels, dummyEmbedding, Finset.mem_map]

@[simp] theorem not_mem_dummyLabels_inl (j : J) :
    Sum.inl j ∉ (dummyLabels : Finset (J ⊕ R)) := by
  simp [dummyLabels, dummyEmbedding, Finset.mem_map]

@[simp] theorem card_realLabels (S : Finset J) :
    (realLabels S : Finset (J ⊕ R)).card = S.card := by simp [realLabels]

theorem realLabels_union (S T : Finset J) :
    (realLabels (S ∪ T) : Finset (J ⊕ R)) = realLabels S ∪ realLabels T := by
  ext x
  cases x <;> simp

theorem realLabels_inter (S T : Finset J) :
    (realLabels (S ∩ T) : Finset (J ⊕ R)) = realLabels S ∩ realLabels T := by
  ext x
  cases x <;> simp

theorem realLabels_sdiff (S T : Finset J) :
    (realLabels (S \ T) : Finset (J ⊕ R)) = realLabels S \ realLabels T := by
  ext x
  cases x <;> simp

theorem realLabels_subset {S T : Finset J} (h : S ⊆ T) :
    (realLabels S : Finset (J ⊕ R)) ⊆ realLabels T := by
  intro x hx
  cases x with
  | inl j => exact (mem_realLabels_inl T j).mpr (h ((mem_realLabels_inl S j).mp hx))
  | inr i => exact False.elim (not_mem_realLabels_inr S i hx)

theorem realLabels_disjoint {S T : Finset J} (h : Disjoint S T) :
    Disjoint (realLabels S : Finset (J ⊕ R)) (realLabels T) := by
  rw [Finset.disjoint_left] at h ⊢
  intro x hx hy
  cases x with
  | inl j => exact h ((mem_realLabels_inl S j).mp hx) ((mem_realLabels_inl T j).mp hy)
  | inr i => exact not_mem_realLabels_inr S i hx

theorem real_dummy_disjoint (S : Finset J) :
    Disjoint (realLabels S : Finset (J ⊕ R)) dummyLabels := by
  rw [Finset.disjoint_left]
  intro x hx hy
  cases x with
  | inl j => exact not_mem_dummyLabels_inl j hy
  | inr i => exact not_mem_realLabels_inr S i hx

def augmentedA (A : Matrix R J K) : Matrix R (J ⊕ R) K :=
  fun i d => match d with
  | Sum.inl j => A i j
  | Sum.inr k => (1 : Matrix R R K) i k

def augmentedB (B : Matrix J R K) : Matrix (J ⊕ R) R K :=
  fun d i => match d with
  | Sum.inl j => B j i
  | Sum.inr k => (1 : Matrix R R K) k i

@[simp] theorem augmentedA_real (A : Matrix R J K) (i : R) (j : J) :
    augmentedA A i (Sum.inl j) = A i j := rfl
@[simp] theorem augmentedA_dummy (A : Matrix R J K) (i k : R) :
    augmentedA A i (Sum.inr k) = (1 : Matrix R R K) i k := rfl
@[simp] theorem augmentedB_real (B : Matrix J R K) (i : R) (j : J) :
    augmentedB B (Sum.inl j) i = B j i := rfl
@[simp] theorem augmentedB_dummy (B : Matrix J R K) (i k : R) :
    augmentedB B (Sum.inr k) i = (1 : Matrix R R K) k i := rfl

theorem aggregate_realLabels (A : Matrix R J K) (B : Matrix J R K) (S : Finset J) :
    aggregate (augmentedA A) (augmentedB B) (realLabels S) = aggregate A B S := by
  ext i j
  simp [aggregate_apply, realLabels, Finset.sum_map, realEmbedding]

theorem aggregate_dummyLabels (A : Matrix R J K) (B : Matrix J R K) :
    aggregate (augmentedA A) (augmentedB B) dummyLabels = 1 := by
  ext i j
  rw [aggregate_apply]
  simp only [dummyLabels, Finset.sum_map]
  change (∑ k : R, (1 : Matrix R R K) i k * (1 : Matrix R R K) k j) = _
  rw [← Matrix.mul_apply, Matrix.one_mul]

/-- Sign changes on selected rows implement signed rank-one decompositions. -/
def flipRows (B : Matrix J R K) (S : Finset J) : Matrix J R K :=
  fun d i => if d ∈ S then -B d i else B d i

theorem aggregate_flip_disjoint (A : Matrix R J K) (B : Matrix J R K)
    (S T : Finset J) (h : Disjoint S T) :
    aggregate A (flipRows B S) T = aggregate A B T := by
  ext i j
  simp only [aggregate_apply, flipRows]
  apply Finset.sum_congr rfl
  intro d hd
  rw [if_neg (fun hs => Finset.disjoint_left.mp h hs hd)]

theorem aggregate_flip_subset (A : Matrix R J K) (B : Matrix J R K)
    (S T : Finset J) (h : T ⊆ S) :
    aggregate A (flipRows B S) T = - aggregate A B T := by
  ext i j
  simp only [aggregate_apply, flipRows, Matrix.neg_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  simp [h hd]

theorem flipRows_submatrix_det_iff (B : Matrix J R K) (S : Finset J)
    (f : R ↪ J) :
    ((flipRows B S).submatrix f id).det ≠ 0 ↔ (B.submatrix f id).det ≠ 0 := by
  classical
  let v : R → K := fun i => if f i ∈ S then -1 else 1
  have hm : (flipRows B S).submatrix f id = Matrix.diagonal v * B.submatrix f id := by
    ext i j
    rw [Matrix.diagonal_mul]
    by_cases hi : f i ∈ S <;> simp [flipRows, v, hi]
  have hv : (Matrix.diagonal v).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    by_cases hi : f i ∈ S <;> simp [v, hi]
  rw [hm, Matrix.det_mul, mul_ne_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨hv,h⟩⟩

theorem paired_flipRows_iff (A : Matrix R J K) (B : Matrix J R K)
    (S T : Finset J) : Paired A (flipRows B S) T ↔ Paired A B T := by
  constructor
  · rintro ⟨f, hf, hA, hB⟩
    exact ⟨f, hf, hA, (flipRows_submatrix_det_iff B S f).mp hB⟩
  · rintro ⟨f, hf, hA, hB⟩
    exact ⟨f, hf, hA, (flipRows_submatrix_det_iff B S f).mpr hB⟩

end
end MixedExchange

#print axioms MixedExchange.aggregate_dummyLabels
#print axioms MixedExchange.paired_flipRows_iff

