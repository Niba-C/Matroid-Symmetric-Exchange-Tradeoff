import MixedExchange.Feasible
import MixedExchange.IncomingCut
import MixedExchange.TightCut

open scoped BigOperators Matrix

namespace MixedExchange
variable {K R J R' : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J] [Fintype R'] [DecidableEq R']

/-- Grow a feasible Gram path using its one-dimensional radical line.
The concrete contraction maps and kernel/image conditions are supplied
by the path Gram and paired-basis contraction lemmas. -/
theorem feasible_extend_line
    (A : Matrix R J K) (B : Matrix J R K) (D E S : Finset J)
    (a : R→K) (L : Matrix R' R K) (Rm : Matrix R R' K)
    (hDE : Disjoint D E)
    (hAggD : aggregate A B D=1) (hAggE : aggregate A B E=1)
    (hD0 : ∃ T⊆D,Paired (L*A) (B*Rm) T)
    (hLift : ∀ T,Paired (L*A) (B*Rm) T → Paired A B (S∪T))
    (ha : a≠0) (haL : L.mulVec a=0)
    (hRmInj : Function.Injective Rm.mulVec)
    (hIm : ∀ v, (B.submatrix (Subtype.val : ↥S→J) id).mulVec v=0 ↔
      ∃ w:R'→K,Rm.mulVec w=v)
    (hLine : ∀ v:R→K,L.mulVec v=0 →
      (B.submatrix (Subtype.val : ↥S→J) id).mulVec v=0 → ∃ c:K,v=c • a)
    (hTrace : ∀ f∈E,B f ⬝ᵥ (fun i=>A i f)=0)
    (hIncoming : ∀ f∈E,B f ⬝ᵥ a≠0 →
      f∉S ∧ (B.submatrix (Subtype.val : ↥S→J) id).mulVec (fun i=>A i f)=0) :
    ∃ f∈E, B f ⬝ᵥ a≠0 ∧ f∉S ∧ Feasible A B D (insert f S) := by
  classical
  by_contra hNo
  obtain ⟨T0,hTD,hPaired⟩ := hD0
  obtain ⟨g,hg,hAg,hBg⟩ := hPaired
  let U := ((L*A).submatrix id g)⁻¹
  let V := ((B*Rm).submatrix g id)⁻¹
  let P := U*L
  let N := Rm*V
  have hU : U.det≠0 :=
    isUnit_iff_ne_zero.mp (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hAg))
  have hV : V.det≠0 :=
    isUnit_iff_ne_zero.mp (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hBg))
  have hUi : Function.Injective U.mulVec := Matrix.mulVec_injective_of_det_ne_zero hU
  have hVi : Function.Injective V.mulVec := Matrix.mulVec_injective_of_det_ne_zero hV
  have hN : Function.Injective N.mulVec := by
    intro v w h
    apply hVi
    apply hRmInj
    simpa only [N,Matrix.mulVec_mulVec] using h
  have hPzero (v : R→K) (hv : P.mulVec v=0) : L.mulVec v=0 := by
    apply hUi
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_zero]
    exact hv
  have hBker (w : R'→K) :
      (B.submatrix (Subtype.val : ↥S→J) id).mulVec (N.mulVec w)=0 := by
    apply (hIm _).mpr
    exact ⟨V.mulVec w,by rw [Matrix.mulVec_mulVec]⟩
  have hpa0 : P.mulVec a=0 := by
    change (U*L).mulVec a=0
    rw [← Matrix.mulVec_mulVec,haL,Matrix.mulVec_zero]
  have hKer : ∀ v:R'→K,(P*N).mulVec v=0 → ∃ c:K,N.mulVec v=c • a := by
    intro v hv
    apply hLine
    · apply hPzero
      rwa [Matrix.mulVec_mulVec]
    · exact hBker v
  have hDiff : ∀ f∈E,(fun i=>A i f)≠0→B f ⬝ᵥ a≠0 →
      ∀ w:R'→K,P.mulVec (N.mulVec w)=P.mulVec (fun i=>A i f) →
        ∃ c:K,(fun i=>A i f)=N.mulVec w+c • a := by
    intro f hf hn hb w hw
    have hLzero : L.mulVec ((fun i=>A i f)-N.mulVec w)=0 := by
      apply hPzero
      rw [Matrix.mulVec_sub,← hw,sub_self]
    have hBzero : (B.submatrix (Subtype.val : ↥S→J) id).mulVec
        ((fun i=>A i f)-N.mulVec w)=0 := by
      rw [Matrix.mulVec_sub,(hIncoming f hf hb).2,hBker w,sub_self]
    obtain ⟨c,hc⟩ := hLine _ hLzero hBzero
    exact ⟨c,(sub_eq_iff_eq_add.mp hc).trans (add_comm _ _)⟩
  have hPnorm : P*A=normA (L*A) g := by
    unfold P U normA
    rw [Matrix.mul_assoc]
  have hNnorm : B*N=normB (B*Rm) g := by
    unfold N V normB
    rw [Matrix.mul_assoc]
  have hgD : ∀i,g i∈D := by
    intro i
    apply hTD
    rw [← hg,Finset.mem_map]
    exact ⟨i,Finset.mem_univ _,rfl⟩
  have hAref : (P*A).submatrix id g=1 := by
    rw [hPnorm]
    exact normA_ref _ g hAg
  have hBref : (B*N).submatrix g id=1 := by
    rw [hNnorm]
    exact normB_ref _ g hBg
  have hCagg : aggregate (P*A) (B*N) D=P*N := by
    rw [aggregate_transport,hAggD,Matrix.mul_one]
  have hCut : ∀ f∈E,(fun i=>A i f)≠0→B f ⬝ᵥ a≠0 →
      ∃ I:Finset R',(∀ i∉I,∀ j∈I,(P*N) i j=0) ∧
        (∀ i∉I,(P*A) i f=0) ∧ (∀ i∈I,(B*N) f i=0) := by
    intro f hf hn hb
    have hNopair : ∀ T⊆insert f D,f∈T→¬Paired (P*A) (B*N) T := by
      intro T hT hfT hp
      rw [hPnorm,hNnorm] at hp
      have hp' := (paired_norm_iff (L*A) (B*Rm) g hAg hBg T).mp hp
      apply hNo
      refine ⟨f,hf,hb,(hIncoming f hf hb).1,S∪T,?_,hLift T hp',?_⟩
      · intro j hj
        rcases Finset.mem_union.mp hj with hjS|hjT
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_of_mem hjS))
        · rcases Finset.mem_insert.mp (hT hjT) with he|hd
          · exact Finset.mem_union.mpr (Or.inr (he.symm ▸ Finset.mem_insert_self _ _))
          · exact Finset.mem_union.mpr (Or.inl hd)
      · intro j hj
        rcases Finset.mem_insert.mp hj with he|hs
        · exact Finset.mem_union.mpr (Or.inr (he.symm ▸ hfT))
        · exact Finset.mem_union.mpr (Or.inl hs)
    obtain ⟨W⟩ := normalized_tight_cut (P*A) (B*N) D f g hgD hAref hBref
      (Finset.disjoint_left.mp hDE.symm hf) hNopair
    refine ⟨W.I,?_,W.externalCol,W.externalRow⟩
    intro i hi j hj
    rw [← hCagg]
    exact cut_aggregate_zero W D (by intro x hx; exact hx) hi hj
  exact incoming_cut_contradiction A B E a P N ha hAggE hN hpa0 hKer hTrace hDiff hCut

end MixedExchange
#print axioms MixedExchange.feasible_extend_line

