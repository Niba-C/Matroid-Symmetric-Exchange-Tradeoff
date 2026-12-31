import MixedExchange.TradeoffSylvester
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace MixedExchange
noncomputable section
open scoped Matrix BigOperators

variable {F J : Type*} [CommRing F] [Fintype J] [DecidableEq J]

/-- Homogeneous principal-minor expansion. Both scalar parameters are
arbitrary elements of the coefficient ring. -/
theorem det_homogeneous_principal (M : Matrix J J F) (u v : F) :
    (u • (1 : Matrix J J F) + v • M).det =
    ∑ S : Finset J, u ^ (Fintype.card J - S.card) * v ^ S.card *
      (M.submatrix (Subtype.val : ↥S → J) Subtype.val).det := by
  classical
  have hsum : (u • (1 : Matrix J J F) + v • M).det =
      ∑ S : Finset J, (Matrix.of (S.piecewise (v • M).row
        (u • (1 : Matrix J J F)).row)).det := by
    rw [add_comm]
    change Matrix.detRowAlternating ((v • M).row +
      (u • (1 : Matrix J J F)).row) = _
    exact Matrix.detRowAlternating.map_add_univ (v • M).row
      (u • (1 : Matrix J J F)).row
  rw [hsum]
  apply Finset.sum_congr rfl
  intro S _
  let d : J → F := fun i => if i ∈ S then v else u
  have hmat : Matrix.of (S.piecewise (v • M).row
      (u • (1 : Matrix J J F)).row) =
      Matrix.diagonal d * Matrix.of (S.piecewise M.row (1 : Matrix J J F).row) := by
    ext i j
    rw [Matrix.diagonal_mul]
    by_cases hi : i ∈ S <;> simp [Finset.piecewise, hi, d]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_piecewise_one_eq_submatrix_det]
  have hf : (Finset.univ.filter (fun i : J => i ∈ S)) = S := by
    ext i
    simp
  have hg : (Finset.univ.filter (fun i : J => i ∉ S)) =
      Finset.univ \ S := by
    ext i
    simp
  have hp : (∏ i : J, d i) = v ^ S.card * u ^ (Fintype.card J - S.card) := by
    unfold d
    rw [Finset.prod_ite, hf, hg, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  rw [hp]
  ac_rfl

/-- Vanishing of the principal minors above cardinality m forces a
specific homogeneous factor of the determinant. -/
theorem det_homogeneous_factor (M : Matrix J J F) (u v : F)
    (m : ℕ) (hm : m ≤ Fintype.card J)
    (h : ∀ S : Finset J, m < S.card →
      (M.submatrix (Subtype.val : ↥S → J) Subtype.val).det = 0) :
    u ^ (Fintype.card J - m) ∣ (u • (1 : Matrix J J F) + v • M).det := by
  classical
  rw [det_homogeneous_principal]
  apply Finset.dvd_sum
  intro S _
  by_cases hs : S.card ≤ m
  · have he : Fintype.card J - S.card =
        (Fintype.card J - m) + (m - S.card) := by omega
    rw [he, pow_add]
    refine ⟨u ^ (m - S.card) * v ^ S.card *
      (M.submatrix (Subtype.val : ↥S → J) Subtype.val).det, ?_⟩
    simp only [mul_assoc]
  · rw [h S (by omega), mul_zero]
    exact dvd_zero _

end
end MixedExchange

#print axioms MixedExchange.det_homogeneous_principal
#print axioms MixedExchange.det_homogeneous_factor

