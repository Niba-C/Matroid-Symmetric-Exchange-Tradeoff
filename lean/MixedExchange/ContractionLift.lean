import MixedExchange.ContractionBase

noncomputable section
namespace MixedExchange
open Matrix
variable {K R J Q : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J] [Fintype Q] [DecidableEq Q]
variable {A : Matrix R J K} {B : Matrix J R K} {T : Finset J}

theorem paired_col_injective_of_range (hP : Paired A B T) (g : Q ↪ J)
    (hg : ∀ q, g q ∈ T) :
    Function.Injective (A.submatrix id g).mulVec := by
  obtain ⟨f,hf,hAf,hBf⟩ := hP
  have hp : ∀ q, ∃ i : R, f i = g q := by
    intro q
    have h := hg q
    rw [← hf, Finset.mem_map] at h
    exact ⟨h.choose,h.choose_spec.2⟩
  choose p hp using hp
  have hpinj : Function.Injective p := fun x y h =>
    g.injective ((hp x).symm.trans ((congrArg f h).trans (hp y)))
  apply Matrix.mulVec_injective_iff.mpr
  have h := (Matrix.linearIndependent_cols_of_det_ne_zero hAf).comp p hpinj
  convert h using 1
  ext q i
  change A i (g q) = A i (f (p q))
  rw [hp]

theorem paired_row_surjective_of_range (hP : Paired A B T) (g : Q ↪ J)
    (hg : ∀ q, g q ∈ T) :
    Function.Surjective (B.submatrix g id).mulVec := by
  obtain ⟨f,hf,hAf,hBf⟩ := hP
  have hp : ∀ q, ∃ i : R, f i = g q := by
    intro q
    have h := hg q
    rw [← hf, Finset.mem_map] at h
    exact ⟨h.choose,h.choose_spec.2⟩
  choose p hp using hp
  have hpinj : Function.Injective p := fun x y h =>
    g.injective ((hp x).symm.trans ((congrArg f h).trans (hp y)))
  apply LinearIndependent.mulVec_surjective
  have h := (Matrix.linearIndependent_rows_of_det_ne_zero hBf).comp p hpinj
  convert h using 1
  ext q i
  change B (g q) i = B (f (p q)) i
  rw [hp]

theorem paired_row_injective_of_cover (hP : Paired A B T) (g : Q → J)
    (hg : ∀ j∈T, ∃ q : Q, g q = j) :
    Function.Injective (B.submatrix g id).mulVec := by
  obtain ⟨f,hf,hAf,hBf⟩ := hP
  intro x y h
  apply Matrix.mulVec_injective_of_det_ne_zero hBf
  ext i
  have hi : f i ∈ T := by
    rw [← hf,Finset.mem_map]
    exact ⟨i,Finset.mem_univ i,rfl⟩
  obtain ⟨q,hq⟩ := hg (f i) hi
  simpa [Matrix.mulVec,dotProduct,Matrix.submatrix_apply,hq] using congrFun h q

theorem exists_contraction_of_paired_subset (A : Matrix R J K) (B : Matrix J R K)
    (S T : Finset J) (hP : Paired A B T) (hST : S ⊆ T) :
    Nonempty (Contraction A B S (Fin (Fintype.card R-S.card))) := by
  apply exists_contraction_of_linear
  · exact paired_col_injective_of_range hP (Function.Embedding.subtype _) (fun s => hST s.property)
  · exact paired_row_surjective_of_range hP (Function.Embedding.subtype _) (fun s => hST s.property)

namespace Contraction
variable {R' : Type} [Fintype R'] [DecidableEq R']
variable {S : Finset J} (C : Contraction A B S R')

def combine (f : R' ↪ J) (hf : ∀ i, f i ∉ S) : Sum ↥S R' ↪ J where
  toFun := Sum.elim Subtype.val f
  inj' := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext h)
      | inr y =>
        change x.val = f y at h
        exact False.elim (hf y (h ▸ x.property))
    | inr x =>
      cases y with
      | inl y =>
        change f x = y.val at h
        exact False.elim (hf x (h.symm ▸ y.property))
      | inr y => exact congrArg Sum.inr (f.injective h)

theorem combine_apply_left (f : R' ↪ J) (hf : ∀ i, f i ∉ S) (s : ↥S) :
    combine f hf (Sum.inl s) = s.val := rfl
theorem combine_apply_right (f : R' ↪ J) (hf : ∀ i, f i ∉ S) (i : R') :
    combine f hf (Sum.inr i) = f i := rfl

theorem combine_cover (f : R' ↪ J) (hf : ∀ i, f i ∉ S) (hT : Finset.univ.map f = T) :
    ∀ j, (∃ q : Sum ↥S R', combine f hf q = j) ↔ j∈S ∪ T := by
  intro j
  constructor
  · rintro ⟨q,hq⟩
    cases q with
    | inl s => exact Finset.mem_union.mpr (Or.inl (hq ▸ s.property))
    | inr i =>
      apply Finset.mem_union.mpr
      right
      rw [← hT,Finset.mem_map]
      exact ⟨i,Finset.mem_univ i,hq⟩
  · intro hj
    rcases Finset.mem_union.mp hj with hs | ht
    · exact ⟨Sum.inl ⟨j,hs⟩,rfl⟩
    · rw [← hT,Finset.mem_map] at ht
      exact ⟨Sum.inr ht.choose,ht.choose_spec.2⟩

include C in
theorem card_le : S.card ≤ Fintype.card R := by
  have h : Module.finrank K (↥S → K) ≤ Module.finrank K (R → K) :=
    LinearMap.finrank_le_finrank_of_injective (f := (A.submatrix id Subtype.val).mulVecLin) C.injA
  simpa [Module.finrank_pi] using h

include C in
theorem left_split (f : R' ↪ J) (hf : ∀ i, f i∉S) (v : Sum ↥S R' → K) :
    (A.submatrix id (combine f hf)).mulVec v =
    (A.submatrix id Subtype.val : Matrix R ↥S K).mulVec (v ∘ Sum.inl) +
      (A.submatrix id f).mulVec (v ∘ Sum.inr) := by
  ext i
  simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,combine_apply_left,combine_apply_right,Function.comp_def]

theorem left_residual_submatrix (f : R' ↪ J) :
    C.L * (A.submatrix id f) = (C.L * A).submatrix id f := by
  ext i j; simp [Matrix.mul_apply]

theorem right_residual_submatrix (f : R' ↪ J) :
    (B.submatrix f id) * C.Rm = (B * C.Rm).submatrix f id := by
  ext i j; simp [Matrix.mul_apply]

theorem lift (T : Finset J) (ht : Paired (C.L * A) (B * C.Rm) T) :
    Disjoint S T ∧ Paired A B (S ∪ T) := by
  obtain ⟨f,hT,hAf,hBf⟩ := ht
  have hf : ∀ i, f i ∉ S := by
    intro i hi
    have hiT : f i ∈ T := by
      rw [← hT,Finset.mem_map]
      exact ⟨i,Finset.mem_univ i,rfl⟩
    obtain ⟨j,hj⟩ := paired_column (A := C.L*A) (B := B*C.Rm) (S := T)
      ⟨f,hT,hAf,hBf⟩ hiT
    exact hj (C.col_zero (f i) hi j)
  have hdis : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro j hs ht'
    rw [← hT,Finset.mem_map] at ht'
    obtain ⟨i,_,rfl⟩ := ht'
    exact hf i hs
  let g := combine f hf
  have hAinj : Function.Injective (A.submatrix id g).mulVec := by
    rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
    intro v hv
    have hs := C.left_split f hf v
    change (A.submatrix id g).mulVec v = _ at hs
    rw [hv] at hs
    have hL := congrArg C.L.mulVec hs
    rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_mulVec, C.left_annihilates,
      Matrix.zero_mulVec, zero_add, Matrix.mulVec_mulVec, C.left_residual_submatrix] at hL
    have hr : v ∘ Sum.inr = 0 :=
      Matrix.mulVec_injective_of_det_ne_zero hAf (hL.symm.trans (Matrix.mulVec_zero _).symm)
    rw [hr,Matrix.mulVec_zero,add_zero] at hs
    have hl : v ∘ Sum.inl = 0 :=
      C.injA (hs.symm.trans (Matrix.mulVec_zero _).symm)
    funext q
    cases q with
    | inl i => exact congrFun hl i
    | inr i => exact congrFun hr i
  have hBinj : Function.Injective (B.submatrix g id).mulVec := by
    rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
    intro v hv
    have hs : (B.submatrix Subtype.val id : Matrix ↥S R K).mulVec v = 0 := by
      ext i
      exact congrFun hv (Sum.inl i)
    have ht' : (B.submatrix f id).mulVec v = 0 := by
      ext i
      exact congrFun hv (Sum.inr i)
    obtain ⟨w,hw⟩ := (C.imR v).1 hs
    rw [← hw,Matrix.mulVec_mulVec,C.right_residual_submatrix] at ht'
    have hzero : w = 0 :=
      Matrix.mulVec_injective_of_det_ne_zero hBf (ht'.trans (Matrix.mulVec_zero _).symm)
    rw [← hw,hzero, Matrix.mulVec_zero]
  let e : R ≃ Sum ↥S R' := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_coe,C.card_eq]
    have := C.card_le
    omega)
  let f' : R ↪ J := e.toEmbedding.trans g
  have hmap : Finset.univ.map f' = S ∪ T := by
    ext j
    simp only [Finset.mem_map,Finset.mem_univ,true_and]
    rw [← combine_cover f hf hT]
    constructor
    · rintro ⟨i,hi⟩; exact ⟨e i,hi⟩
    · rintro ⟨q,hq⟩; exact ⟨e.symm q,by simpa [f',e.toEmbedding_apply,Function.Embedding.trans_apply,g] using hq⟩
  have hA' : Function.Injective (A.submatrix id f').mulVec := by
    intro x y h
    change ((A.submatrix id g).submatrix id e).mulVec x =
      ((A.submatrix id g).submatrix id e).mulVec y at h
    simp only [Matrix.submatrix_mulVec_equiv, Function.comp_id] at h
    have he := hAinj h
    funext i
    simpa [Function.comp_def] using congrFun he (e i)
  have hB' : Function.Injective (B.submatrix f' id).mulVec := by
    intro x y h
    apply hBinj
    funext q
    simpa [Matrix.mulVec,dotProduct,Matrix.submatrix_apply,f',
      Function.Embedding.trans_apply] using congrFun h (e.symm q)
  exact ⟨hdis, ⟨f',hmap,
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hA')),
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hB'))⟩⟩

theorem project (T : Finset J) (hP : Paired A B T) (hST : S ⊆ T) :
    Paired (C.L * A) (B * C.Rm) (T \ S) := by
  have hR' : Fintype.card R' = Fintype.card ↥(T \ S) := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset hST, paired_card hP, C.card_eq]
  let e : R' ≃ ↥(T \ S) := Fintype.equivOfCardEq hR'
  let f : R' ↪ J := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hf : ∀ i, f i∉S := fun i => (Finset.mem_sdiff.mp (e i).property).2
  have hT : Finset.univ.map f = T \ S := by
    ext j
    simp only [Finset.mem_map,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩; exact (e i).property
    · intro hj; exact ⟨e.symm ⟨j,hj⟩,by simp [f,Function.Embedding.trans_apply]⟩
  let g := combine f hf
  have hc : S ∪ (T \ S) = T := by
    ext j; simp only [Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (h|h); exact hST h; exact h.1
    · intro h; by_cases hs : j ∈ S; exact Or.inl hs; exact Or.inr ⟨h,hs⟩
  have hA0 : Function.Injective (A.submatrix id g).mulVec :=
    paired_col_injective_of_range hP g (fun q => hc ▸ (combine_cover f hf hT (g q)).mp ⟨q,rfl⟩)
  have hB0 : Function.Injective (B.submatrix g id).mulVec :=
    paired_row_injective_of_cover hP g (fun j hj => (combine_cover f hf hT j).mpr (hc.symm ▸ hj))
  have hAf : Function.Injective ((C.L * A).submatrix id f).mulVec := by
    rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
    intro v hv
    rw [← C.left_residual_submatrix, ← Matrix.mulVec_mulVec] at hv
    obtain ⟨c,hc'⟩ := (C.kerL _).1 hv
    let w : Sum ↥S R' → K := Sum.elim (-c) v
    have hh := C.left_split f hf w
    change (A.submatrix id g).mulVec w = (A.submatrix id Subtype.val).mulVec (-c) + (A.submatrix id f).mulVec v at hh
    rw [Matrix.mulVec_neg,hc',neg_add_cancel] at hh
    have hw : w = 0 := hA0 (hh.trans (Matrix.mulVec_zero _).symm)
    exact funext fun i => congrFun hw (Sum.inr i)
  have hBf : Function.Injective ((B * C.Rm).submatrix f id).mulVec := by
    rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
    intro w hw
    rw [← C.right_residual_submatrix, ← Matrix.mulVec_mulVec] at hw
    have hs := (C.imR (C.Rm.mulVec w)).2 ⟨w,rfl⟩
    have hv : (B.submatrix g id).mulVec (C.Rm.mulVec w) = 0 := by
      ext q
      cases q with
      | inl i => exact congrFun hs i
      | inr i => exact congrFun hw i
    exact C.injR ((hB0 (hv.trans (Matrix.mulVec_zero _).symm)).trans (Matrix.mulVec_zero _).symm)
  exact ⟨f,hT,
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hAf)),
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hBf))⟩

end Contraction
end MixedExchange

