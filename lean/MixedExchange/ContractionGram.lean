import MixedExchange.ContractionLift

noncomputable section
namespace MixedExchange
open Matrix
variable {K R J R' : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J] [Fintype R'] [DecidableEq R']
variable {A : Matrix R J K} {B : Matrix J R K} {S : Finset J}

theorem gram_linear
    (hG : (((B.submatrix Subtype.val id) * (A.submatrix id Subtype.val)) :
      Matrix ↥S ↥S K).det ≠ 0) :
    Function.Injective (A.submatrix id Subtype.val : Matrix R ↥S K).mulVec ∧
    Function.Surjective (B.submatrix Subtype.val id : Matrix ↥S R K).mulVec := by
  let As : Matrix R ↥S K := A.submatrix id Subtype.val
  let Bs : Matrix ↥S R K := B.submatrix Subtype.val id
  have hG' : (Bs * As).det ≠ 0 := hG
  have hI := Matrix.mulVec_injective_of_det_ne_zero hG'
  have hSur : Function.Surjective (Bs * As).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hG'))
  constructor
  · intro x y h
    apply hI
    simpa only [← Matrix.mulVec_mulVec] using congrArg Bs.mulVec h
  · intro v
    obtain ⟨u,hu⟩ := hSur v
    exact ⟨As.mulVec u,by simpa only [Matrix.mulVec_mulVec] using hu⟩

namespace Contraction
variable (C : Contraction A B S R')

theorem gram_nonsingular
    (hG : (((B.submatrix Subtype.val id) * (A.submatrix id Subtype.val)) :
      Matrix ↥S ↥S K).det ≠ 0) : (C.L * C.Rm).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
  intro w hw
  rw [← Matrix.mulVec_mulVec] at hw
  obtain ⟨c,hc⟩ := (C.kerL (C.Rm.mulVec w)).1 hw
  have hker := (C.imR (C.Rm.mulVec w)).2 ⟨w,rfl⟩
  rw [← hc, Matrix.mulVec_mulVec] at hker
  have hzero : c=0 :=
    Matrix.mulVec_injective_of_det_ne_zero hG (hker.trans (Matrix.mulVec_zero _).symm)
  rw [hzero,Matrix.mulVec_zero] at hc
  exact C.injR (hc.symm.trans (Matrix.mulVec_zero _).symm)

theorem projection_formula
    (hG : (((B.submatrix Subtype.val id) * (A.submatrix id Subtype.val)) :
      Matrix ↥S ↥S K).det ≠ 0)
    (hC : (C.L * C.Rm).det ≠ 0) :
    C.Rm * (C.L * C.Rm)⁻¹ * C.L =
      1 - (A.submatrix id Subtype.val : Matrix R ↥S K) *
        ((B.submatrix Subtype.val id) * (A.submatrix id Subtype.val))⁻¹ *
        (B.submatrix Subtype.val id : Matrix ↥S R K) := by
  let As : Matrix R ↥S K := A.submatrix id Subtype.val
  let Bs : Matrix ↥S R K := B.submatrix Subtype.val id
  let P : Matrix R R K := C.Rm * (C.L * C.Rm)⁻¹ * C.L
  let Q : Matrix R R K := 1 - As * (Bs * As)⁻¹ * Bs
  have hGu : IsUnit (Bs * As).det := isUnit_iff_ne_zero.mpr hG
  have hCu : IsUnit (C.L * C.Rm).det := isUnit_iff_ne_zero.mpr hC
  have hAs : C.L * As = 0 := C.left_annihilates
  have hBs : Bs * C.Rm = 0 := C.right_annihilates
  have hLP : C.L * P = C.L := by
    dsimp [P]
    calc
      C.L * (C.Rm * (C.L * C.Rm)⁻¹ * C.L) = (C.L * C.Rm) * ((C.L * C.Rm)⁻¹ * C.L) := by simp [Matrix.mul_assoc]
      _ = C.L := Matrix.mul_nonsing_inv_cancel_left (C.L * C.Rm) C.L hCu
  have hLQ : C.L * Q = C.L := by
    dsimp [Q]
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc, ← Matrix.mul_assoc,hAs]
    simp
  have hBP : Bs * P = 0 := by
    dsimp [P]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,hBs]
    simp
  have hBQ : Bs * Q = 0 := by
    dsimp [Q]
    rw [Matrix.mul_sub,Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hGu,Matrix.one_mul,sub_self]
  change P = Q
  apply Matrix.mulVec_injective
  funext v
  have hp : Bs.mulVec (P.mulVec v) = 0 := by rw [Matrix.mulVec_mulVec,hBP,Matrix.zero_mulVec]
  have hq : Bs.mulVec (Q.mulVec v) = 0 := by rw [Matrix.mulVec_mulVec,hBQ,Matrix.zero_mulVec]
  obtain ⟨p,hp'⟩ := (C.imR _).1 hp
  obtain ⟨q,hq'⟩ := (C.imR _).1 hq
  have hpL : (C.L * C.Rm).mulVec p = C.L.mulVec v := calc
    (C.L * C.Rm).mulVec p = C.L.mulVec (P.mulVec v) := by
      rw [← Matrix.mulVec_mulVec,hp']
    _ = C.L.mulVec v := by rw [Matrix.mulVec_mulVec,hLP]
  have hqL : (C.L * C.Rm).mulVec q = C.L.mulVec v := calc
    (C.L * C.Rm).mulVec q = C.L.mulVec (Q.mulVec v) := by
      rw [← Matrix.mulVec_mulVec,hq']
    _ = C.L.mulVec v := by rw [Matrix.mulVec_mulVec,hLQ]
  have hpq : (C.L * C.Rm).mulVec p = (C.L * C.Rm).mulVec q := hpL.trans hqL.symm
  rw [← hp', ← hq', Matrix.mulVec_injective_of_det_ne_zero hC hpq]

/-- A one-dimensional intersection of the contracted column span and row
kernel gives an exact kernel line in residual coordinates. -/
theorem kernel_line_of_intersection (a : R → K) (ha : a ≠ 0)
    (haL : ∃ c : ↥S → K, (A.submatrix id Subtype.val : Matrix R ↥S K).mulVec c = a)
    (haB : (B.submatrix Subtype.val id : Matrix ↥S R K).mulVec a = 0)
    (hinter : ∀ v, (∃ c : ↥S → K, (A.submatrix id Subtype.val : Matrix R ↥S K).mulVec c = v) →
      (B.submatrix Subtype.val id : Matrix ↥S R K).mulVec v = 0 →
      ∃ t : K, v = t • a) :
    ∃ vstar : R' → K, C.Rm.mulVec vstar = a ∧ vstar ≠ 0 ∧
      ∀ w : R' → K, (C.L * C.Rm).mulVec w = 0 ↔ ∃ t : K, w = t • vstar := by
  obtain ⟨vstar,hv⟩ := (C.imR a).1 haB
  refine ⟨vstar,hv,?_,?_⟩
  · intro h
    exact ha (by simpa [h, Matrix.mulVec_zero] using hv.symm)
  · intro w
    constructor
    · intro hw
      rw [← Matrix.mulVec_mulVec] at hw
      obtain ⟨t,ht⟩ := hinter _ ((C.kerL _).1 hw) ((C.imR _).2 ⟨w,rfl⟩)
      refine ⟨t,C.injR ?_⟩
      rw [Matrix.mulVec_smul,hv]
      exact ht
    · rintro ⟨t,rfl⟩
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_smul, hv, Matrix.mulVec_smul,
        (C.kerL a).2 haL,smul_zero]

end Contraction

theorem exists_contraction_of_gram_det (A : Matrix R J K) (B : Matrix J R K) (S : Finset J)
    (hG : (((B.submatrix Subtype.val id) * (A.submatrix id Subtype.val)) :
      Matrix ↥S ↥S K).det ≠ 0) :
    ∃ C : Contraction A B S (Fin (Fintype.card R-S.card)), (C.L * C.Rm).det ≠ 0 := by
  obtain ⟨hA,hB⟩ := gram_linear hG
  obtain ⟨C⟩ := exists_contraction_of_linear A B S hA hB
  exact ⟨C,C.gram_nonsingular hG⟩

theorem exists_contraction_of_principal_det (A : Matrix R J K) (B : Matrix J R K)
    (S : Finset J)
    (h : ((B*A).submatrix (Subtype.val : ↥S → J) Subtype.val).det ≠ 0) :
    ∃ C : Contraction A B S (Fin (Fintype.card R-S.card)), (C.L * C.Rm).det ≠ 0 := by
  apply exists_contraction_of_gram_det
  rw [← Matrix.submatrix_mul B A (Subtype.val : ↥S→J) id Subtype.val Function.bijective_id]
  exact h

end MixedExchange

