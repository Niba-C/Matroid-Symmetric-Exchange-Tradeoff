import MixedExchange.TradeoffPrincipal
import Mathlib.Algebra.Polynomial.Degree.Operations

namespace MixedExchange
noncomputable section
open scoped Matrix BigOperators
open Polynomial

variable {K R J : Type*} [Field K]
  [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]

def polyMatrix {R J : Type*} (A : Matrix R J K) :
    Matrix R J (Polynomial K) := A.map (Polynomial.C : K →+* Polynomial K)

theorem polyMatrix_mul (A : Matrix R J K) (B : Matrix J R K) :
    polyMatrix (A * B) = polyMatrix A * polyMatrix B := by
  ext i j
  simp [polyMatrix, Matrix.mul_apply, map_sum]

theorem polyMatrix_one_sub (M : Matrix R R K) :
    polyMatrix (1 - M) = 1 - polyMatrix M := by
  ext i j
  by_cases hij : i = j <;> simp [polyMatrix, Matrix.one_apply, hij]

def detPencil (M : Matrix R R K) : Polynomial K :=
    ((1 : Matrix R R (Polynomial K)) + (Polynomial.X : Polynomial K) • polyMatrix M).det

theorem detPencil_coeff (M : Matrix R R K) (k : ℕ) :
    (detPencil M).coeff k =
      ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset R),
        (M.submatrix (Subtype.val : ↥S → R) Subtype.val).det :=
by
  simpa only [detPencil, polyMatrix] using
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors M k

theorem detPencil_nonzero (M : Matrix R R K) : detPencil M ≠ 0 := by
  classical
  have hempty : (M.submatrix (Subtype.val : ↥(∅ : Finset R) → R)
      (Subtype.val : ↥(∅ : Finset R) → R)).det = 1 := by
    letI : IsEmpty (↥(∅ : Finset R)) := ⟨fun i => Finset.notMem_empty i.val i.property⟩
    exact Matrix.det_isEmpty
  have hc : (detPencil M).coeff 0 = 1 := by
    rw [detPencil_coeff]
    simp [hempty]
  intro hz
  rw [hz, Polynomial.coeff_zero] at hc
  exact zero_ne_one hc

/-- Degree cannot exceed the largest size of a nonsingular principal minor.
The coefficient formula is valid even when terms cancel. -/
theorem detPencil_degree_le (M : Matrix R R K) (m : ℕ)
    (h : ∀ S : Finset R, m < S.card →
      (M.submatrix (Subtype.val : ↥S → R) Subtype.val).det = 0) :
    (detPencil M).natDegree ≤ m := by
  by_contra hn
  have hc : (detPencil M).coeff (detPencil M).natDegree ≠ 0 := by
    exact Polynomial.leadingCoeff_ne_zero.mpr (detPencil_nonzero M)
  rw [detPencil_coeff] at hc
  apply hc
  apply Finset.sum_eq_zero
  intro S hS
  have hs := (Finset.mem_powersetCard.mp hS).2
  exact h S (by omega)

theorem detPencil_mul_comm (A : Matrix R J K) (B : Matrix J R K) :
    detPencil (A * B) = detPencil (B * A) := by
  unfold detPencil
  rw [polyMatrix_mul, polyMatrix_mul]
  simpa only [Matrix.smul_mul, Matrix.mul_smul] using
    Matrix.det_one_add_mul_comm ((Polynomial.X : Polynomial K) • polyMatrix A)
      (polyMatrix B)

/-- A principal Gram bound transfers to its image under the constant
polynomial embedding. -/
theorem poly_principal_zero (M : Matrix R R K) (m : ℕ)
    (h : ∀ S : Finset R, m < S.card →
      (M.submatrix (Subtype.val : ↥S → R) Subtype.val).det = 0)
    (S : Finset R) (hs : m < S.card) :
    ((polyMatrix M).submatrix (Subtype.val : ↥S → R) Subtype.val).det = 0 := by
  change ((M.map (Polynomial.C : K →+* Polynomial K)).submatrix
    (Subtype.val : ↥S → R) Subtype.val).det = 0
  rw [← RingHom.map_det_submatrix, h S hs, map_zero]

end
end MixedExchange

#print axioms MixedExchange.detPencil_degree_le
#print axioms MixedExchange.detPencil_mul_comm

