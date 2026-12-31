
import MixedExchange.Normalize
import MixedExchange.TightCut

open scoped BigOperators Matrix

namespace MixedExchange
noncomputable section
variable {K R J : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

/-- Count one for arbitrary equal invertible rank-one decompositions.
Weights are already incorporated into the paired factors. -/
theorem mixed_count_one (A : Matrix R J K) (B : Matrix J R K)
    (D E : Finset J) (hDE : Disjoint D E)
    (hEq : aggregate A B D = aggregate A B E)
    (hInv : (aggregate A B D).det ≠ 0) (hR : 1 ≤ Fintype.card R) :
    ∃ T ⊆ D ∪ E, Paired A B T ∧ (T ∩ E).card = 1 := by
  classical
  by_contra hn
  obtain ⟨D₀,hD₀,f,hf,hA,hB⟩ := paired_of_aggregate_det_ne A B D hInv
  have hfD (i : R) : f i ∈ D := by
    apply hD₀
    rw [←hf]
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let A₀ := normA A f
  let B₀ := normB B f
  have hA₀ : A₀.submatrix id f = 1 := normA_ref A f hA
  have hB₀ : B₀.submatrix f id = 1 := normB_ref B f hB
  have hEq₀ : aggregate A₀ B₀ D = aggregate A₀ B₀ E := by
    dsimp [A₀,B₀]
    simp only [aggregate_norm,hEq]
  have hInv₀ : (aggregate A₀ B₀ D).det ≠ 0 :=
    aggregate_norm_det_ne A B f hA hB D hInv
  have hForbidden (e : ↥E) :
      ∀ T ⊆ insert e.val D, e.val ∈ T → ¬ Paired A₀ B₀ T := by
    intro T hT he hPaired
    apply hn
    have hsub : T ⊆ D ∪ E := by
      intro j hj
      rcases Finset.mem_insert.mp (hT hj) with h | hd
      · exact Finset.mem_union.mpr (Or.inr (h.symm ▸ e.property))
      · exact Finset.mem_union.mpr (Or.inl hd)
    have heq : T ∩ E = {e.val} := by
      ext j
      simp only [Finset.mem_inter,Finset.mem_singleton]
      constructor
      · rintro ⟨hj,hje⟩
        rcases Finset.mem_insert.mp (hT hj) with h | hd
        · exact h
        · exact False.elim (Finset.disjoint_left.mp hDE hd hje)
      · intro h
        subst j
        exact ⟨he,e.property⟩
    refine ⟨T,hsub,(paired_norm_iff A B f hA hB T).mp hPaired,?_⟩
    rw [heq,Finset.card_singleton]
  let W : (e : ↥E) → CutWitness A₀ B₀ D e.val := fun e =>
    Classical.choice (normalized_tight_cut A₀ B₀ D e.val f hfD hA₀ hB₀
      (fun hd => Finset.disjoint_left.mp hDE hd e.property) (hForbidden e))
  let memberships (i : R) : Finset ↥E := Finset.univ.filter (fun e => i ∈ (W e).I)
  have hmem (i : R) (e : ↥E) : e ∈ memberships i ↔ i ∈ (W e).I := by
    simp [memberships]
  have hNon : (Finset.univ : Finset R).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_univ]
    omega
  obtain ⟨j,_,hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset R) (fun i => (memberships i).card) hNon
  have hz (i : R) : aggregate A₀ B₀ D i j = 0 := by
    by_contra hne
    have hsub : memberships j ⊆ memberships i := by
      intro e he
      by_contra hni
      have hj : j ∈ (W e).I := (hmem j e).mp he
      have hi : i ∉ (W e).I := fun hh => hni ((hmem i e).mpr hh)
      exact hne (cut_aggregate_zero (W e) D (by intro d hd; exact hd) hi hj)
    have hsame : memberships j = memberships i :=
      Finset.eq_of_subset_of_card_le hsub (hmax i (Finset.mem_univ i))
    apply hne
    rw [hEq₀,aggregate_apply]
    apply Finset.sum_eq_zero
    intro e he
    let ee : ↥E := ⟨e,he⟩
    by_cases hi : i ∈ (W ee).I
    · have hm : ee ∈ memberships j := by
        rw [hsame]
        exact (hmem i ee).mpr hi
      have hj : j ∈ (W ee).I := (hmem j ee).mp hm
      have hh : B₀ e j = 0 := (W ee).externalRow j hj
      rw [hh,mul_zero]
    · have hh : A₀ i e = 0 := (W ee).externalCol i hi
      rw [hh,zero_mul]
  exact hInv₀ (Matrix.det_eq_zero_of_column_eq_zero j hz)

#print axioms mixed_count_one

end
end MixedExchange

