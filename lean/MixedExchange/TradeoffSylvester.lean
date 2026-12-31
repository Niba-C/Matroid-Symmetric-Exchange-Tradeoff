import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Fintype.BigOperators

namespace MixedExchange
noncomputable section
open scoped Matrix BigOperators

variable {F R J : Type*} [CommRing F] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

/-- Homogeneous Weinstein--Aronszajn identity, without inverting the
scalar u. Scaling the last block of columns of the first Schur matrix and
the first block of rows of the second gives the same block matrix. -/
theorem det_homogeneous_sylvester (A : Matrix R J F) (B : Matrix J R F)
    (u v : F) :
    u ^ Fintype.card J * (u • (1 : Matrix R R F) + v • (A * B)).det =
    u ^ Fintype.card R * (u • (1 : Matrix J J F) + v • (B * A)).det := by
  classical
  let M : Matrix (R ⊕ J) (R ⊕ J) F :=
    Matrix.fromBlocks (u • (1 : Matrix R R F)) ((-v) • A) B (1 : Matrix J J F)
  let N : Matrix (R ⊕ J) (R ⊕ J) F :=
    Matrix.fromBlocks (1 : Matrix R R F) ((-v) • A) B (u • (1 : Matrix J J F))
  let c : R ⊕ J → F := Sum.elim (fun _ => 1) (fun _ => u)
  let d : R ⊕ J → F := Sum.elim (fun _ => u) (fun _ => 1)
  have hm : M.det = (u • (1 : Matrix R R F) + v • (A * B)).det := by
    dsimp only [M]
    rw [Matrix.det_fromBlocks_one₂₂]
    simp [Matrix.smul_mul, neg_smul]
  have hn : N.det = (u • (1 : Matrix J J F) + v • (B * A)).det := by
    dsimp only [N]
    rw [Matrix.det_fromBlocks_one₁₁]
    simp [Matrix.mul_smul, neg_smul]
  have hc : (Matrix.diagonal c).det = u ^ Fintype.card J := by
    rw [Matrix.det_diagonal, Fintype.prod_sum_type]
    simp [c]
  have hd : (Matrix.diagonal d).det = u ^ Fintype.card R := by
    rw [Matrix.det_diagonal, Fintype.prod_sum_type]
    simp [d]
  have he : M * Matrix.diagonal c = Matrix.diagonal d * N := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    cases i <;> cases j <;> simp [M,N,c,d,mul_comm]
  have hdet := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_mul, hm, hn, hc, hd, mul_comm
    (u • (1 : Matrix R R F) + v • (A * B)).det] at hdet
  exact hdet

end
end MixedExchange

#print axioms MixedExchange.det_homogeneous_sylvester

