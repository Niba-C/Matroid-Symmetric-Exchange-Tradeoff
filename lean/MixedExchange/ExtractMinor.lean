import MixedExchange.ExtractBase

namespace MixedExchange
noncomputable section
open scoped Matrix

variable {K R J : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

/-- Eliminate dummy axes from an augmented common basis, retaining the
actual, identically indexed rectangular donor minors. -/
theorem augmented_paired_minor (A : Matrix R J K) (B : Matrix J R K)
    (T : Finset (J ⊕ R)) (hT : Paired (augmentedA A) (augmentedB B) T) :
    ∃ I : Finset R, ∃ f : ↥I ↪ J,
      Finset.univ.map f = realPart T ∧
      (A.submatrix Subtype.val f).det ≠ 0 ∧
      (B.submatrix f Subtype.val).det ≠ 0 := by
  classical
  let D := dummyPart T
  let F := realPart T
  let I := (Finset.univ : Finset R) \ D
  have hc := paired_card hT
  have hp := card_parts T
  have hi : I.card = F.card := by
    have hz : I.card = Fintype.card R - D.card := by
      dsimp only [I]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ]
    change T.card = F.card + D.card at hp
    omega
  let e : ↥I ≃ ↥F := Fintype.equivOfCardEq (by simpa using hi)
  let f : ↥I ↪ J := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hf : Finset.univ.map f = F := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
      exact (e i).property
    · intro hj
      refine Finset.mem_map.mpr ⟨e.symm ⟨j,hj⟩, Finset.mem_univ _, ?_⟩
      change (e (e.symm ⟨j,hj⟩)).val = j
      simp
  let g : (↥I ⊕ ↥D) ↪ (J ⊕ R) :=
    ⟨Sum.map f Subtype.val, by
      intro x y he
      cases x with
      | inl a =>
        cases y with
        | inl b => exact congrArg Sum.inl (f.injective (Sum.inl.inj he))
        | inr b => simp at he
      | inr a =>
        cases y with
        | inl b => simp at he
        | inr b => exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj he))⟩
  have hg : Finset.univ.map g = T := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
      cases y with
      | inl i =>
        change Sum.inl (f i) ∈ T
        exact (mem_realPart T _).mp (e i).property
      | inr i =>
        change Sum.inr i.val ∈ T
        exact (mem_dummyPart T _).mp i.property
    · intro hx
      cases x with
      | inl j =>
        have hj : j ∈ F := (mem_realPart T j).mpr hx
        rw [← hf] at hj
        obtain ⟨i,_,he⟩ := Finset.mem_map.mp hj
        exact Finset.mem_map.mpr ⟨Sum.inl i, Finset.mem_univ _, congrArg Sum.inl he⟩
      | inr i =>
        exact Finset.mem_map.mpr ⟨Sum.inr ⟨i,(mem_dummyPart T i).mpr hx⟩,
          Finset.mem_univ _, rfl⟩
  obtain ⟨g0,hg0,hA,hB⟩ := hT
  obtain ⟨σ,hσ⟩ := embedding_equiv_of_map_eq g g0 (hg.trans hg0.symm)
  let ρ : (↥I ⊕ ↥D) ≃ R := splitRowEquiv D
  have hAfull : ((augmentedA A).submatrix ρ g).det ≠ 0 := by
    have ha := det_reindex_ne_zero ((augmentedA A).submatrix id g0) ρ σ hA
    have he : ((augmentedA A).submatrix id g0).submatrix ρ σ =
        (augmentedA A).submatrix ρ g := by
      ext i j
      change augmentedA A (ρ i) (g0 (σ j)) = augmentedA A (ρ i) (g j)
      rw [hσ]
    rwa [he] at ha
  have hBfull : ((augmentedB B).submatrix g ρ).det ≠ 0 := by
    have hb := det_reindex_ne_zero ((augmentedB B).submatrix g0 id) σ ρ hB
    have he : ((augmentedB B).submatrix g0 id).submatrix σ ρ =
        (augmentedB B).submatrix g ρ := by
      ext i j
      change augmentedB B (g0 (σ i)) (ρ j) = augmentedB B (g i) (ρ j)
      rw [hσ]
    rwa [he] at hb
  let CA : Matrix ↥D ↥I K := A.submatrix Subtype.val f
  let CB : Matrix ↥I ↥D K := B.submatrix f Subtype.val
  have haeq : (augmentedA A).submatrix ρ g =
      Matrix.fromBlocks (A.submatrix Subtype.val f) (0 : Matrix ↥I ↥D K)
        CA (1 : Matrix ↥D ↥D K) := by
    ext x y
    cases x <;> cases y
    · rfl
    · rename_i i d
      change (1 : Matrix R R K) i.val d.val = 0
      have hn : i.val ≠ d.val := fun h => (Finset.mem_sdiff.mp i.property).2 (h.symm ▸ d.property)
      simp [Matrix.one_apply, hn]
    · rfl
    · rename_i i j
      change (1 : Matrix R R K) i.val j.val = (1 : Matrix ↥D ↥D K) i j
      simp only [Matrix.one_apply, Subtype.ext_iff]
  have hbeq : (augmentedB B).submatrix g ρ =
      Matrix.fromBlocks (B.submatrix f Subtype.val) CB (0 : Matrix ↥D ↥I K)
        (1 : Matrix ↥D ↥D K) := by
    ext x y
    cases x <;> cases y
    · rfl
    · rfl
    · rename_i d i
      change (1 : Matrix R R K) d.val i.val = 0
      have hn : d.val ≠ i.val := fun h => (Finset.mem_sdiff.mp i.property).2 (h ▸ d.property)
      simp [Matrix.one_apply, hn]
    · rename_i i j
      change (1 : Matrix R R K) i.val j.val = (1 : Matrix ↥D ↥D K) i j
      simp only [Matrix.one_apply, Subtype.ext_iff]
  rw [haeq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one] at hAfull
  rw [hbeq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at hBfull
  exact ⟨I,f,hf,hAfull,hBfull⟩

end
end MixedExchange

#print axioms MixedExchange.augmented_paired_minor

