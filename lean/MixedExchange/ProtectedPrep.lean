import MixedExchange.ResidualMax
import MixedExchange.Frame

namespace MixedExchange
noncomputable section
open scoped Matrix

variable {K R J R' : Type} [Field K]
  [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
  [Fintype R'] [DecidableEq R']

theorem normalized_residual_aggregates
    (A : Matrix R J K) (B : Matrix J R K)
    (X Z D S : Finset J) (C : Contraction A B S R')
    (hSZ : S ⊆ Z) (hXZ : Disjoint X Z)
    (hAll : aggregate A B (X ∪ Z) = 1) (hD : aggregate A B D = 1)
    (hC : (C.L * C.Rm).det ≠ 0) :
    let L := (C.L * C.Rm)⁻¹ * C.L
    let A' := L * A
    let B' := B * C.Rm
    aggregate A' B' X + aggregate A' B' (Z \ S) = 1 ∧
    aggregate A' B' D = 1 := by
  let L := (C.L * C.Rm)⁻¹ * C.L
  let A' := L * A
  let B' := B * C.Rm
  change aggregate A' B' X + aggregate A' B' (Z \ S) = 1 ∧ aggregate A' B' D = 1
  have hLR : L * C.Rm = 1 := by
    change (C.L * C.Rm)⁻¹ * C.L * C.Rm = 1
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hC)]
  have hS0 : aggregate A' B' S = 0 := by
    apply aggregate_subset_zero
    intro j hj
    left
    intro i
    change (((C.L * C.Rm)⁻¹ * C.L) * A) i j = 0
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [C.col_zero j hj, mul_zero, Finset.sum_const_zero]
  have hZsplit : S ∪ (Z \ S) = Z := by
    ext j
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hs | hz)
      exact hSZ hs
      exact hz.1
    · intro hz
      by_cases hs : j ∈ S
      · exact Or.inl hs
      · exact Or.inr ⟨hz, hs⟩
  have hSD : Disjoint S (Z \ S) := by
    rw [Finset.disjoint_left]
    intro j hs hj
    exact (Finset.mem_sdiff.mp hj).2 hs
  have haggZ : aggregate A' B' Z = aggregate A' B' (Z \ S) := by
    calc
      aggregate A' B' Z = aggregate A' B' (S ∪ (Z \ S)) :=
        congrArg (aggregate A' B') hZsplit.symm
      _ = _ := by rw [aggregate_union hSD, hS0, zero_add]
  have hsum : aggregate A' B' (X ∪ Z) = 1 := by
    change aggregate (L * A) (B * C.Rm) (X ∪ Z) = 1
    rw [aggregate_transport, hAll, Matrix.mul_one, hLR]
  rw [aggregate_union hXZ, haggZ] at hsum
  refine ⟨hsum, ?_⟩
  change aggregate (L * A) (B * C.Rm) D = 1
  rw [aggregate_transport, hD, Matrix.mul_one, hLR]

/-- The normalized residual dimension cannot exceed the rank of the
pre-contraction X-column matrix if its aggregate is nonsingular. -/
theorem rank_bound_of_residual (A : Matrix R J K) (B : Matrix J R K)
    (L : Matrix R' R K) (M : Matrix R R' K) (X : Finset J)
    (h : (aggregate (L * A) (B * M) X).det ≠ 0) :
    Fintype.card R' ≤ (A.submatrix id (Subtype.val : ↥X → J)).rank := by
  let AX : Matrix R ↥X K := A.submatrix id Subtype.val
  let Ap : Matrix R' ↥X K := (L * A).submatrix id Subtype.val
  let Bp : Matrix ↥X R' K := (B * M).submatrix Subtype.val id
  have hp : (Ap * Bp).det ≠ 0 := h
  have hA : Ap = L * AX := by
    ext i j
    simp [Ap, AX, Matrix.mul_apply]
  calc
    Fintype.card R' = (Ap * Bp).rank := (Matrix.rank_of_det_ne_zero hp).symm
    _ ≤ Ap.rank := Matrix.rank_mul_le_left Ap Bp
    _ ≤ AX.rank := by rw [hA]; exact Matrix.rank_mul_le_right L AX

end
end MixedExchange

#print axioms MixedExchange.normalized_residual_aggregates
#print axioms MixedExchange.rank_bound_of_residual

