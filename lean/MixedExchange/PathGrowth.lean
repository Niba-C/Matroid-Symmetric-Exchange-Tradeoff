import MixedExchange.LineExtend
import MixedExchange.CountOne
import MixedExchange.PathHelpers
import MixedExchange.ContractionLift

open scoped BigOperators Matrix

namespace MixedExchange
variable {K R J : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

theorem feasible_path_extend
    (A : Matrix R J K) (B : Matrix J R K) (D E : Finset J)
    (hDE : Disjoint D E) (hD : aggregate A B D=1) (hE : aggregate A B E=1)
    (k : ℕ) (hSmall : NoSmallPrincipal (B*A) E k)
    {s : ℕ} (hs : 0<s) (hsk : s<k) {f : Fin s ↪ J}
    (P : DirectedPath (B*A) E f)
    (hFeas : Feasible A B D (Finset.univ.map f)) :
    ∃ g : Fin (s+1) ↪ J, DirectedPath (B*A) E g ∧
      Feasible A B D (Finset.univ.map g) := by
  classical
  let S := Finset.univ.map f
  let a : R→K := fun i=>A i (f ⟨0,hs⟩)
  have he1 : f ⟨0,hs⟩∈S := by
    exact Finset.mem_map.mpr ⟨⟨0,hs⟩,Finset.mem_univ _,rfl⟩
  have ha : a≠0 := feasible_col_ne_zero hFeas he1
  obtain ⟨T,hTD,hPaired,hST⟩ := hFeas
  obtain ⟨C⟩ := exists_contraction_of_paired_subset A B S T hPaired hST
  have hD0 : ∃ T0⊆D,Paired (C.L*A) (B*C.Rm) T0 := by
    refine ⟨T\S,?_,C.project T hPaired hST⟩
    intro x hx
    have h := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp (hTD h.1) with hd|hs'
    · exact hd
    · exact False.elim (h.2 hs')
  have haL : C.L.mulVec a=0 := by
    apply (C.kerL _).mpr
    refine ⟨Pi.single ⟨f ⟨0,hs⟩,he1⟩ 1,?_⟩
    rw [Matrix.mulVec_single_one]
    rfl
  have hLine : ∀ v:R→K,C.L.mulVec v=0 →
      (B.submatrix (Subtype.val : ↥S→J) id).mulVec v=0 → ∃ c:K,v=c • a := by
    intro v hv hb
    obtain ⟨x,hx⟩ := (C.kerL v).mp hv
    obtain ⟨t,ht⟩ := path_range_image_line A B E k hSmall hs hsk.le P x (by rwa [hx])
    refine ⟨t,?_⟩
    rw [← hx]
    funext i
    exact ht i
  have hTrace : ∀ x∈E,B x ⬝ᵥ (fun i=>A i x)=0 := by
    intro x hx
    have hdiag := noSmallPrincipal_diag_zero (B*A) E k hSmall (by omega : 1≤k) x hx
    exact hdiag
  have hIncoming : ∀ x∈E,B x ⬝ᵥ a≠0 →
      x∉S ∧ (B.submatrix (Subtype.val : ↥S→J) id).mulVec (fun i=>A i x)=0 := by
    intro x hx hxa
    have hh : (B*A) x (f ⟨0,hs⟩)≠0 := hxa
    obtain ⟨hNot,hKill⟩ := incoming_annihilates (B*A) E k hSmall hs hsk P x hx hh
    refine ⟨?_,?_⟩
    · intro hxS
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hxS
      exact hNot i hi.symm
    · ext j
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp j.property
      change (B*A) j.val x=0
      rw [← hi]
      exact hKill i
  obtain ⟨x,hx,hxa,hnot,hFx⟩ :=
    feasible_extend_line A B D E S a C.L C.Rm hDE hD hE hD0
      (fun W hW=>(C.lift W hW).2) ha haL C.injR C.imR hLine hTrace hIncoming
  have hh : (B*A) x (f ⟨0,hs⟩)≠0 := hxa
  let hn : ∀i,x≠f i := fun i hi => hnot (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi.symm⟩)
  refine ⟨prependEmbedding f x hn,prepend_incoming (B*A) E hs P x hx hn hh,?_⟩
  rw [prependEmbedding_range]
  exact hFx

theorem feasible_singleton_of_count_one
    (A : Matrix R J K) (B : Matrix J R K) (D E : Finset J)
    (hR : 1≤Fintype.card R)
    (hDE : Disjoint D E) (hEq : aggregate A B D=aggregate A B E)
    (hInv : (aggregate A B D).det≠0) :
    ∃ f : Fin 1 ↪ J, DirectedPath (B*A) E f ∧
      Feasible A B D (Finset.univ.map f) := by
  classical
  obtain ⟨T,hT,hP,hCount⟩ := mixed_count_one A B D E hDE hEq hInv hR
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hCount
  have hxE : x∈E := (Finset.mem_inter.mp (by rw [hx]; simp)).2
  have hxT : x∈T := (Finset.mem_inter.mp (by rw [hx]; simp)).1
  let f : Fin 1 ↪ J := ⟨fun _=>x,fun _ _ _=>Subsingleton.elim _ _⟩
  have hmap : Finset.univ.map f={x} := by
    ext j
    simp only [Finset.mem_map,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · rintro ⟨i,hi⟩
      exact hi.symm
    · intro hj
      exact ⟨0,hj.symm⟩
  refine ⟨f,⟨fun _=>hxE,?_⟩,?_⟩
  · intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    omega
  · rw [hmap]
    refine ⟨T,?_,hP,?_⟩
    · intro j hj
      rcases Finset.mem_union.mp (hT hj) with hd|he
      · exact Finset.mem_union.mpr (Or.inl hd)
      · have h : j∈T∩E := Finset.mem_inter.mpr ⟨hj,he⟩
        rw [hx] at h
        exact Finset.mem_union.mpr (Or.inr h)
    · intro j hj
      have h := Finset.mem_singleton.mp hj
      simpa [h] using hxT

theorem feasible_path_of_no_small
    (A : Matrix R J K) (B : Matrix J R K) (D E : Finset J)
    (hDE : Disjoint D E) (hD : aggregate A B D=1) (hE : aggregate A B E=1)
    (k : ℕ) (hk : k≤Fintype.card R) (hSmall : NoSmallPrincipal (B*A) E k) :
    ∀ s:ℕ, 0<s → s≤k → ∃ f:Fin s ↪ J, DirectedPath (B*A) E f ∧
      Feasible A B D (Finset.univ.map f) := by
  intro s
  induction s with
  | zero => intro hs; omega
  | succ s ih =>
    intro hs hsk
    by_cases hz : s=0
    · subst s
      exact feasible_singleton_of_count_one A B D E (by omega) hDE
        (hD.trans hE.symm) (by rw [hD,Matrix.det_one]; exact one_ne_zero)
    · obtain ⟨f,P,hF⟩ := ih (Nat.pos_of_ne_zero hz) (by omega)
      exact feasible_path_extend A B D E hDE hD hE k hSmall
        (Nat.pos_of_ne_zero hz) (by omega) P hF

end MixedExchange
#print axioms MixedExchange.feasible_path_of_no_small

