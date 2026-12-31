import MixedExchange.PathGrowth
import MixedExchange.ContractionGram

open scoped BigOperators Matrix

namespace MixedExchange

/-- Exact mixed count between two paired rank-one decompositions of the
same nonsingular matrix. Strong induction on the count, with all finite
dimensions available in every induction hypothesis. -/
theorem mixed_exchange_aux (K : Type) [Field K] (k : ℕ) :
    ∀ (R J : Type) [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J],
      ∀ (A : Matrix R J K) (B : Matrix J R K) (D E : Finset J),
      Disjoint D E → aggregate A B D=aggregate A B E →
      (aggregate A B D).det≠0 → k≤Fintype.card R →
      ∃ T⊆D∪E, Paired A B T ∧ (T∩E).card=k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro R J instR instDR instJ instDJ A B D E hDE hEq hInv hk
    classical
    let M := aggregate A B D
    let U := M⁻¹
    let A0 := U*A
    have hU : U.det≠0 :=
      isUnit_iff_ne_zero.mp (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hInv))
    have hD0 : aggregate A0 B D=1 := by
      calc
        _ = U * aggregate A B D := by
          simpa [A0] using aggregate_transport A B U (1:Matrix R R K) D
        _ = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hInv)
    have hE0 : aggregate A0 B E=1 := by
      calc
        _ = U * aggregate A B E := by
          simpa [A0] using aggregate_transport A B U (1:Matrix R R K) E
        _ = 1 := by rw [← hEq]; exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hInv)
    suffices h : ∃T⊆D∪E,Paired A0 B T∧(T∩E).card=k by
      obtain ⟨T,hT,hP,hCount⟩ := h
      refine ⟨T,hT,?_,hCount⟩
      apply (paired_transport_iff A B U (1:Matrix R R K) hU (by rw [Matrix.det_one];exact one_ne_zero) T).mp
      simpa [A0] using hP
    have hInv0 : (aggregate A0 B D).det≠0 := by
      rw [hD0,Matrix.det_one]
      exact one_ne_zero
    by_cases hz : k=0
    · obtain ⟨T,hTD,hP⟩ := paired_of_aggregate_det_ne A0 B D hInv0
      refine ⟨T,hTD.trans Finset.subset_union_left,hP,?_⟩
      have hEempty : T∩E=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hh := Finset.mem_inter.mp hx
        exact Finset.disjoint_left.mp hDE (hTD hh.1) hh.2
      rw [hEempty,Finset.card_empty,hz]
    by_contra hNo
    have hSmall : NoSmallPrincipal (B*A0) E k := by
      intro S hSE hs hsle
      by_contra hdet
      obtain ⟨C,hLR⟩ := exists_contraction_of_principal_det A0 B S hdet
      let Ar := C.L*A0
      let Br := B*C.Rm
      have hDr : aggregate Ar Br D=C.L*C.Rm := by
        rw [show aggregate Ar Br D=aggregate (C.L*A0) (B*C.Rm) D from rfl,
          C.aggregate_residual,hD0,Matrix.mul_one]
      have hEr : aggregate Ar Br E=C.L*C.Rm := by
        rw [show aggregate Ar Br E=aggregate (C.L*A0) (B*C.Rm) E from rfl,
          C.aggregate_residual,hE0,Matrix.mul_one]
      have hkr : k-S.card ≤ Fintype.card (Fin (Fintype.card R-S.card)) := by
        rw [Fintype.card_fin]
        omega
      obtain ⟨T,hT,hP,hCount⟩ := ih (k-S.card) (by omega)
        (Fin (Fintype.card R-S.card)) J Ar Br D E hDE
        (hDr.trans hEr.symm) (by rwa [hDr]) hkr
      obtain ⟨hDis,hP0⟩ := C.lift T hP
      apply hNo
      refine ⟨S∪T,?_,hP0,?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with hs'|ht
        · exact Finset.mem_union.mpr (Or.inr (hSE hs'))
        · exact hT ht
      · have he : (S∪T)∩E=S∪(T∩E) := by
          ext x
          simp only [Finset.mem_union,Finset.mem_inter]
          constructor
          · rintro ⟨hs'|ht,he⟩
            · exact Or.inl hs'
            · exact Or.inr ⟨ht,he⟩
          · rintro (hs'|⟨ht,he⟩)
            · exact ⟨Or.inl hs',hSE hs'⟩
            · exact ⟨Or.inr ht,he⟩
        have hd : Disjoint S (T∩E) := Disjoint.mono_right Finset.inter_subset_left hDis
        rw [he,Finset.card_union_of_disjoint hd,hCount]
        omega
    obtain ⟨f,P,hFeas⟩ := feasible_path_of_no_small A0 B D E hDE hD0 hE0
      k hk hSmall k (Nat.pos_of_ne_zero hz) le_rfl
    obtain ⟨T,hT,hP,hCount⟩ := feasible_count hDE (path_range_subset P) hFeas
    have he : (Finset.univ.map f).card=k := by simp
    exact hNo ⟨T,hT,hP,hCount.trans he⟩

variable {K R J : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

theorem mixed_exchange (A : Matrix R J K) (B : Matrix J R K) (D E : Finset J)
    (hDE : Disjoint D E) (hEq : aggregate A B D=aggregate A B E)
    (hInv : (aggregate A B D).det≠0) (k : ℕ) (hk : k≤Fintype.card R) :
    ∃ T⊆D∪E,Paired A B T∧(T∩E).card=k :=
  mixed_exchange_aux K k R J A B D E hDE hEq hInv hk

end MixedExchange
#print axioms MixedExchange.mixed_exchange

