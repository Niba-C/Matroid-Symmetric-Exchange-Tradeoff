
import MixedExchange.Core
import ExactExchange.CommonMinor
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped BigOperators Matrix

namespace MixedExchange

noncomputable section
variable {K R J : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

def normA (A : Matrix R J K) (f : R ↪ J) : Matrix R J K :=
  (A.submatrix id f)⁻¹ * A

def normB (B : Matrix J R K) (f : R ↪ J) : Matrix J R K :=
  B * (B.submatrix f id)⁻¹

theorem normA_ref (A : Matrix R J K) (f : R ↪ J)
    (hA : (A.submatrix id f).det ≠ 0) :
    (normA A f).submatrix id f = 1 := by
  unfold normA
  rw [show ((A.submatrix id f)⁻¹ * A).submatrix id f =
      (A.submatrix id f)⁻¹ * A.submatrix id f from
    Matrix.submatrix_mul _ _ id id _ Function.bijective_id]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA)

theorem normB_ref (B : Matrix J R K) (f : R ↪ J)
    (hB : (B.submatrix f id).det ≠ 0) :
    (normB B f).submatrix f id = 1 := by
  unfold normB
  rw [show (B * (B.submatrix f id)⁻¹).submatrix f id =
      B.submatrix f id * (B.submatrix f id)⁻¹ from
    Matrix.submatrix_mul _ _ _ id id Function.bijective_id]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB)

theorem normA_block (A : Matrix R J K) (f g : R ↪ J) :
    (normA A f).submatrix id g =
      (A.submatrix id f)⁻¹ * A.submatrix id g := by
  unfold normA
  exact Matrix.submatrix_mul _ _ id id _ Function.bijective_id

theorem normB_block (B : Matrix J R K) (f g : R ↪ J) :
    (normB B f).submatrix g id =
      B.submatrix g id * (B.submatrix f id)⁻¹ := by
  unfold normB
  exact Matrix.submatrix_mul _ _ _ id id Function.bijective_id

theorem paired_norm_iff (A : Matrix R J K) (B : Matrix J R K) (f : R ↪ J)
    (hA : (A.submatrix id f).det ≠ 0) (hB : (B.submatrix f id).det ≠ 0)
    (S : Finset J) :
    Paired (normA A f) (normB B f) S ↔ Paired A B S := by
  have ha : ((A.submatrix id f)⁻¹).det ≠ 0 :=
    isUnit_iff_ne_zero.mp (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hA))
  have hb : ((B.submatrix f id)⁻¹).det ≠ 0 :=
    isUnit_iff_ne_zero.mp (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hB))
  constructor
  · rintro ⟨g,hg,hx,hy⟩
    rw [normA_block,Matrix.det_mul] at hx
    rw [normB_block,Matrix.det_mul] at hy
    exact ⟨g,hg,(mul_ne_zero_iff.mp hx).2,(mul_ne_zero_iff.mp hy).1⟩
  · rintro ⟨g,hg,hx,hy⟩
    refine ⟨g,hg,?_,?_⟩
    · rw [normA_block,Matrix.det_mul]
      exact mul_ne_zero ha hx
    · rw [normB_block,Matrix.det_mul]
      exact mul_ne_zero hy hb

theorem aggregate_norm (A : Matrix R J K) (B : Matrix J R K) (f : R ↪ J)
    (S : Finset J) :
    aggregate (normA A f) (normB B f) S =
      (A.submatrix id f)⁻¹ * aggregate A B S * (B.submatrix f id)⁻¹ := by
  unfold normA normB
  exact aggregate_transport A B _ _ S

theorem aggregate_norm_det_ne (A : Matrix R J K) (B : Matrix J R K)
    (f : R ↪ J) (hA : (A.submatrix id f).det ≠ 0) (hB : (B.submatrix f id).det ≠ 0)
    (S : Finset J) (hS : (aggregate A B S).det ≠ 0) :
    (aggregate (normA A f) (normB B f) S).det ≠ 0 := by
  rw [aggregate_norm,Matrix.det_mul,Matrix.det_mul]
  exact mul_ne_zero (mul_ne_zero
    (isUnit_iff_ne_zero.mp (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hA))) hS)
    (isUnit_iff_ne_zero.mp (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hB)))

/-- A nonsingular aggregate supplies an actual common paired basis of its labels. -/
theorem paired_of_aggregate_det_ne (A : Matrix R J K) (B : Matrix J R K)
    (S : Finset J) (h : (aggregate A B S).det ≠ 0) :
    ∃ T ⊆ S, Paired A B T := by
  classical
  let A₀ := A.submatrix id (Subtype.val : ↥S → J)
  let B₀ := B.submatrix (Subtype.val : ↥S → J) id
  obtain ⟨f,hA,hB⟩ := MatroidGap.common_minor_of_det_mul_ne_zero A₀ B₀ h
  let g : R ↪ J := ⟨fun i => (f i).val,Subtype.val_injective.comp f.injective⟩
  refine ⟨Finset.univ.map g,?_,g,rfl,?_ ,?_⟩
  · intro j hj
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hj
    rw [←hi]
    exact (f i).property
  · exact hA
  · exact hB

#print axioms normA_ref
#print axioms normB_ref
#print axioms paired_norm_iff
#print axioms aggregate_norm
#print axioms aggregate_norm_det_ne
#print axioms paired_of_aggregate_det_ne
end
end MixedExchange

