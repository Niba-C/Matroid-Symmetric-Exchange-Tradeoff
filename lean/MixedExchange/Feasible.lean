import MixedExchange.Core
import MixedExchange.Normalize

open scoped BigOperators Matrix

namespace MixedExchange
variable {K R J : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

theorem paired_transport_iff (A : Matrix R J K) (B : Matrix J R K)
    (L M : Matrix R R K) (hL : L.det≠0) (hM : M.det≠0)
    (S : Finset J) :
    Paired (L*A) (B*M) S ↔ Paired A B S := by
  constructor
  · rintro ⟨f,hf,ha,hb⟩
    have hAA : (L*A).submatrix id f=L * A.submatrix id f :=
      Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id
    have hBB : (B*M).submatrix f id=B.submatrix f id * M :=
      Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id
    rw [hAA,Matrix.det_mul] at ha
    rw [hBB,Matrix.det_mul] at hb
    exact ⟨f,hf,(mul_ne_zero_iff.mp ha).2,(mul_ne_zero_iff.mp hb).1⟩
  · rintro ⟨f,hf,ha,hb⟩
    refine ⟨f,hf,?_,?_⟩
    · rw [show (L*A).submatrix id f=L * A.submatrix id f from
        Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,Matrix.det_mul]
      exact mul_ne_zero hL ha
    · rw [show (B*M).submatrix f id=B.submatrix f id * M from
        Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,Matrix.det_mul]
      exact mul_ne_zero hb hM

/-- A subset of the external class that can be extended using D alone. -/
def Feasible (A : Matrix R J K) (B : Matrix J R K)
    (D S : Finset J) : Prop :=
  ∃ T ⊆ D∪S, Paired A B T ∧ S⊆T

theorem feasible_transport_iff (A : Matrix R J K) (B : Matrix J R K)
    (L M : Matrix R R K) (hL : L.det≠0) (hM : M.det≠0)
    (D S : Finset J) :
    Feasible (L*A) (B*M) D S ↔ Feasible A B D S := by
  unfold Feasible
  simp only [paired_transport_iff A B L M hL hM]

theorem feasible_col_ne_zero {A : Matrix R J K} {B : Matrix J R K}
    {D S : Finset J} (h : Feasible A B D S) {j:J} (hj:j∈S) :
    (fun i=>A i j) ≠ 0 := by
  obtain ⟨T,_,hT,hST⟩ := h
  obtain ⟨i,hi⟩ := paired_column hT (hST hj)
  intro he
  exact hi (congrFun he i)

theorem feasible_count {A : Matrix R J K} {B : Matrix J R K}
    {D E S : Finset J} (hDE : Disjoint D E) (hSE : S⊆E)
    (h : Feasible A B D S) :
    ∃ T ⊆ D∪E, Paired A B T ∧ (T∩E).card=S.card := by
  obtain ⟨T,hT,hP,hST⟩ := h
  refine ⟨T,?_,hP,?_⟩
  · intro j hj
    rcases Finset.mem_union.mp (hT hj) with hD|hS
    · exact Finset.mem_union.mpr (Or.inl hD)
    · exact Finset.mem_union.mpr (Or.inr (hSE hS))
  · have he : T∩E=S := by
      ext j
      constructor
      · intro hj
        have hh := Finset.mem_inter.mp hj
        rcases Finset.mem_union.mp (hT hh.1) with hd|hs
        · exact False.elim (Finset.disjoint_left.mp hDE hd hh.2)
        · exact hs
      · intro hj
        exact Finset.mem_inter.mpr ⟨hST hj,hSE hj⟩
    rw [he]

end MixedExchange

