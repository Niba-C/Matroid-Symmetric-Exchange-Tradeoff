import MixedExchange.Core
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Quotient.Basic
noncomputable section
namespace MixedExchange
open Matrix
variable {K R J R' : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J] [Fintype R'] [DecidableEq R']

structure Contraction (A : Matrix R J K) (B : Matrix J R K) (S : Finset J) (R' : Type)
    [Fintype R'] [DecidableEq R'] where
  L : Matrix R' R K
  Rm : Matrix R R' K
  card_eq : Fintype.card R' = Fintype.card R - S.card
  kerL : ∀ v, L.mulVec v = 0 ↔ ∃ c : ↥S → K,
    (A.submatrix id Subtype.val).mulVec c = v
  imR : ∀ v, (B.submatrix Subtype.val id : Matrix ↥S R K).mulVec v = 0 ↔
    ∃ w : R' → K, Rm.mulVec w = v
  injR : Function.Injective Rm.mulVec
  surjL : Function.Surjective L.mulVec
  injA : Function.Injective (A.submatrix id Subtype.val : Matrix R ↥S K).mulVec
  surjB : Function.Surjective (B.submatrix Subtype.val id : Matrix ↥S R K).mulVec

theorem exists_contraction_of_linear (A : Matrix R J K) (B : Matrix J R K) (S : Finset J)
    (hA : Function.Injective (A.submatrix id Subtype.val : Matrix R ↥S K).mulVec)
    (hB : Function.Surjective (B.submatrix Subtype.val id : Matrix ↥S R K).mulVec) :
    Nonempty (Contraction A B S (Fin (Fintype.card R - S.card))) := by
  classical
  let aa : (↥S → K) →ₗ[K] (R → K) := (A.submatrix id Subtype.val).toLin'
  let bb : (R → K) →ₗ[K] (↥S → K) := (B.submatrix Subtype.val id).toLin'
  have haa : Function.Injective aa := by
    change Function.Injective (A.submatrix id Subtype.val : Matrix R ↥S K).mulVec
    exact hA
  have hbb : Function.Surjective bb := by
    change Function.Surjective (B.submatrix Subtype.val id : Matrix ↥S R K).mulVec
    exact hB
  let P := LinearMap.range aa
  let Q := LinearMap.ker bb
  have hP : Module.finrank K P = S.card := by
    simpa [P, Module.finrank_pi] using LinearMap.finrank_range_of_inj haa
  have hQ : Module.finrank K Q = Fintype.card R - S.card := by
    have hh := bb.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hbb, finrank_top, Module.finrank_pi,
      Module.finrank_pi, Fintype.card_coe] at hh
    change S.card + Module.finrank K Q = Fintype.card R at hh
    omega
  have hPQ : Module.finrank K ((R → K) ⧸ P) = Fintype.card R - S.card := by
    have h := P.finrank_quotient_add_finrank
    rw [hP, Module.finrank_pi] at h
    omega
  let eL : ((R → K) ⧸ P) ≃ₗ[K] (Fin (Fintype.card R - S.card) → K) :=
    LinearEquiv.ofFinrankEq _ _ (by simpa [Module.finrank_pi] using hPQ)
  let eR : (Fin (Fintype.card R - S.card) → K) ≃ₗ[K] Q :=
    LinearEquiv.ofFinrankEq _ _ (by simpa [Module.finrank_pi] using hQ.symm)
  let lmap := eL.toLinearMap.comp P.mkQ
  let rmap := Q.subtype.comp eR.toLinearMap
  refine ⟨⟨LinearMap.toMatrix' lmap, LinearMap.toMatrix' rmap, Fintype.card_fin _, ?_, ?_, ?_, ?_, hA, hB⟩⟩
  · intro v
    rw [LinearMap.toMatrix'_mulVec]
    change eL (P.mkQ v) = 0 ↔ ∃ c : ↥S → K, aa c = v
    constructor
    · intro h
      have hq : P.mkQ v = 0 := eL.injective (by simpa using h)
      have hv : v ∈ P := by
        rw [← Submodule.ker_mkQ P]
        exact hq
      exact hv
    · intro h
      have hv : v ∈ P := h
      have hq : P.mkQ v = 0 := by
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact hv
      simp [hq]
  · intro v
    change bb v = 0 ↔ ∃ w, (LinearMap.toMatrix' rmap).mulVec w = v
    simp only [LinearMap.toMatrix'_mulVec]
    change bb v = 0 ↔ ∃ w, ((eR w : Q) : R → K) = v
    constructor
    · intro hv
      let q : Q := ⟨v,hv⟩
      exact ⟨eR.symm q, by simp [q]⟩
    · rintro ⟨w, hw⟩
      rw [← hw]
      exact (eR w).property
  · intro u v h
    simp only [LinearMap.toMatrix'_mulVec] at h
    exact eR.injective (Subtype.ext h)
  · intro v
    obtain ⟨u, hu⟩ := P.mkQ_surjective (eL.symm v)
    exact ⟨u, by simp [LinearMap.toMatrix'_mulVec, lmap, hu]⟩

namespace Contraction
variable {A : Matrix R J K} {B : Matrix J R K} {S : Finset J}
variable (C : Contraction A B S R')

theorem left_annihilates : C.L * (A.submatrix id Subtype.val : Matrix R ↥S K) = 0 := by
  ext i j
  have h := (C.kerL ((A.submatrix id Subtype.val : Matrix R ↥S K).mulVec (Pi.single j 1))).2
    ⟨Pi.single j 1,rfl⟩
  rw [Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec_single_one] using congrFun h i

theorem right_annihilates : (B.submatrix Subtype.val id : Matrix ↥S R K) * C.Rm = 0 := by
  ext i j
  have h := (C.imR (C.Rm.mulVec (Pi.single j 1))).2 ⟨Pi.single j 1,rfl⟩
  rw [Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec_single_one] using congrFun h i

theorem col_zero (j : J) (hj : j ∈ S) : ∀ i, (C.L * A) i j = 0 := by
  intro i
  have h := congrArg (fun M : Matrix R' ↥S K => M i ⟨j,hj⟩) C.left_annihilates
  simpa [Matrix.mul_apply, Matrix.submatrix_apply] using h

theorem row_zero (j : J) (hj : j ∈ S) : ∀ i, (B * C.Rm) j i = 0 := by
  intro i
  have h := congrArg (fun M : Matrix ↥S R' K => M ⟨j,hj⟩ i) C.right_annihilates
  simpa [Matrix.mul_apply, Matrix.submatrix_apply] using h

theorem aggregate_residual (T : Finset J) :
    aggregate (C.L * A) (B * C.Rm) T = C.L * aggregate A B T * C.Rm := by
  unfold aggregate
  have hleft : (C.L * A).submatrix id (Subtype.val : ↥T → J) =
      C.L * (A.submatrix id (Subtype.val : ↥T → J)) := by
    ext i j; simp [Matrix.mul_apply]
  have hright : (B * C.Rm).submatrix (Subtype.val : ↥T → J) id =
      (B.submatrix (Subtype.val : ↥T → J) id) * C.Rm := by
    ext i j; simp [Matrix.mul_apply]
  rw [hleft,hright]
  simp [Matrix.mul_assoc]

end Contraction
end MixedExchange

