import MixedExchange.TradeoffPoly

namespace MixedExchange
noncomputable section
open scoped Matrix
open Polynomial

variable {K R J : Type*} [Field K]
  [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]

/-- Degree lower bound for the complementary determinant pencil, from
the principal Gram cardinality bound. No characteristic, roots, or
spectral extension assumptions enter. -/
theorem detPencil_complement_lower (A : Matrix R J K) (B : Matrix J R K)
    (m : ℕ) (hm : m ≤ Fintype.card J)
    (h : ∀ S : Finset J, m < S.card →
      ((B * A).submatrix (Subtype.val : ↥S → J) Subtype.val).det = 0) :
    Fintype.card R ≤ m + (detPencil (1 - A * B)).natDegree := by
  let u : Polynomial K := 1 + Polynomial.X
  let v : Polynomial K := -Polynomial.X
  have hu : u ≠ 0 := by
    intro hz
    have hc := congrArg (Polynomial.eval (0 : K)) hz
    simp [u] at hc
  have huDeg : u.natDegree = 1 := by
    simpa [u, add_comm] using (Polynomial.natDegree_X_add_C (1 : K))
  have hPow (n : ℕ) : (u ^ n).natDegree = n := by
    rw [Polynomial.natDegree_pow' (pow_ne_zero n (Polynomial.leadingCoeff_ne_zero.mpr hu)),
      huDeg, mul_one]
  have hMul (p q : Polynomial K) (hp : p ≠ 0) (hq : q ≠ 0) :
      (p * q).natDegree = p.natDegree + q.natDegree :=
    Polynomial.natDegree_mul' (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)
      (Polynomial.leadingCoeff_ne_zero.mpr hq))
  have hmat : u • (1 : Matrix R R (Polynomial K)) +
      v • (polyMatrix A * polyMatrix B) =
      (1 : Matrix R R (Polynomial K)) + (Polynomial.X : Polynomial K) • polyMatrix (1 - A * B) := by
    rw [← polyMatrix_mul, polyMatrix_one_sub]
    ext i j
    simp only [u,v,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
    ring
  have hSyl := det_homogeneous_sylvester (polyMatrix A) (polyMatrix B) u v
  rw [hmat, ← polyMatrix_mul] at hSyl
  change u ^ Fintype.card J * detPencil (1 - A * B) =
    u ^ Fintype.card R * (u • (1 : Matrix J J (Polynomial K)) +
      v • polyMatrix (B * A)).det at hSyl
  have hdiv := det_homogeneous_factor (polyMatrix (B * A)) u v m hm
    (poly_principal_zero (B * A) m h)
  obtain ⟨w,hw⟩ := hdiv
  rw [hw] at hSyl
  have he : u ^ Fintype.card J * detPencil (1 - A * B) =
      u ^ (Fintype.card R + (Fintype.card J - m)) * w := by
    rw [hSyl, pow_add, mul_assoc]
  have hp := detPencil_nonzero (1 - A * B)
  have hwne : w ≠ 0 := by
    intro hz
    apply mul_ne_zero (pow_ne_zero _ hu) hp
    rw [he,hz,mul_zero]
  have hdeg := congrArg Polynomial.natDegree he
  rw [hMul _ _ (pow_ne_zero _ hu) hp,
    hMul _ _ (pow_ne_zero _ hu) hwne, hPow, hPow] at hdeg
  omega

end
end MixedExchange

#print axioms MixedExchange.detPencil_complement_lower

