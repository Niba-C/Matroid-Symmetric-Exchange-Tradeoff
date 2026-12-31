import MixedExchange.ProtectedPrep
import MixedExchange.Main

namespace MixedExchange
noncomputable section
open scoped Matrix

variable {K R J : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

/-- A protected-label version of mixed exchange. The fixed Z-Gram subset
guarantees the rank floor, while the residual signed decomposition allows
any admissible exact number of X-labels. -/
theorem protected_exchange (A : Matrix R J K) (B : Matrix J R K)
    (X Z D : Finset J)
    (hXZ : Disjoint X Z) (hXD : Disjoint X D) (hZD : Disjoint Z D)
    (hAll : aggregate A B (X ∪ Z) = 1) (hD : aggregate A B D = 1)
    (k : ℕ) (hk : k + Z.card ≤ Fintype.card R) :
    ∃ U : Finset J, Paired A B U ∧ U ⊆ X ∪ Z ∪ D ∧
      (U ∩ X).card = k ∧
      Fintype.card R ≤ (A.submatrix id (Subtype.val : ↥X → J)).rank + (U ∩ Z).card := by
  classical
  obtain ⟨S,hSZ,hS,hMax⟩ := exists_max_principalGram A B Z
  obtain ⟨C,hC⟩ := exists_contraction_of_gram_det A B S hS
  let R' := Fin (Fintype.card R - S.card)
  let L : Matrix R' R K := (C.L * C.Rm)⁻¹ * C.L
  let A' : Matrix R' J K := L * A
  let B' : Matrix J R' K := B * C.Rm
  let Z1 := Z \ S
  have hSums : aggregate A' B' X + aggregate A' B' Z1 = 1 ∧
      aggregate A' B' D = 1 :=
    normalized_residual_aggregates A B X Z D S C hSZ hXZ hAll hD hC
  have hNo : NoSmallPrincipal (B' * A') Z1 Z1.card :=
    residual_no_principal A B Z S C hSZ hS hC hMax
  have hEqX : aggregate A' B' X = 1 - aggregate A' B' Z1 := by
    calc
      aggregate A' B' X = (aggregate A' B' X + aggregate A' B' Z1) -
          aggregate A' B' Z1 := (add_sub_cancel_right _ _).symm
      _ = _ := by rw [hSums.1]
  have hInvX : (aggregate A' B' X).det ≠ 0 := by
    rw [hEqX]
    exact one_sub_aggregate_det_ne_zero A' B' Z1 hNo
  have hZ1Z : Z1 ⊆ Z := fun j hj => (Finset.mem_sdiff.mp hj).1
  have hZ1D : Disjoint Z1 D := hZD.mono_left hZ1Z
  have hZ1X : Disjoint Z1 X := hXZ.symm.mono_left hZ1Z
  have hPoolX : Disjoint (D ∪ Z1) X := by
    rw [Finset.disjoint_left]
    intro j hj hx
    rcases Finset.mem_union.mp hj with hd | hz
    · exact Finset.disjoint_left.mp hXD hx hd
    · exact Finset.disjoint_left.mp hZ1X hz hx
  let B'' := flipRows B' Z1
  have hPoolEq : aggregate A' B'' (D ∪ Z1) = aggregate A' B'' X := by
    change aggregate A' (flipRows B' Z1) (D ∪ Z1) =
      aggregate A' (flipRows B' Z1) X
    rw [aggregate_union hZ1D.symm,
      aggregate_flip_disjoint A' B' Z1 D hZ1D,
      aggregate_flip_subset A' B' Z1 Z1 (Finset.Subset.refl _),
      aggregate_flip_disjoint A' B' Z1 X hZ1X, hSums.2, ← sub_eq_add_neg, ← hEqX]
  have hPoolInv : (aggregate A' B'' (D ∪ Z1)).det ≠ 0 := by
    rw [hPoolEq]
    change (aggregate A' (flipRows B' Z1) X).det ≠ 0
    rw [aggregate_flip_disjoint A' B' Z1 X hZ1X]
    exact hInvX
  have hScard : S.card ≤ Z.card := Finset.card_le_card hSZ
  have hk' : k ≤ Fintype.card R' := by
    simp [R']
    omega
  obtain ⟨T,hT,hPair,hCount⟩ :=
    mixed_exchange A' B'' (D ∪ Z1) X hPoolX hPoolEq hPoolInv k hk'
  have hPairN : Paired A' B' T := (paired_flipRows_iff A' B' Z1 T).mp hPair
  have hPairN' : Paired ((C.L * C.Rm)⁻¹ * (C.L * A)) B' T := by
    simpa only [A', L, Matrix.mul_assoc] using hPairN
  have hRaw : Paired (C.L * A) (B * C.Rm) T :=
    paired_remove_left (C.L * A) (B * C.Rm) (C.L * C.Rm)⁻¹ T hPairN'
  obtain ⟨_,hLift⟩ := C.lift T hRaw
  have hSX : Disjoint S X := hXZ.symm.mono_left hSZ
  have hInterX : (S ∪ T) ∩ X = T ∩ X := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hs | ht,hx⟩
      · exact False.elim (Finset.disjoint_left.mp hSX hs hx)
      · exact ⟨ht,hx⟩
    · rintro ⟨ht,hx⟩
      exact ⟨Or.inr ht,hx⟩
  have hRank := rank_bound_of_residual A B L C.Rm X hInvX
  have hSbound : S.card ≤ Fintype.card R := by omega
  change Fintype.card R' ≤ _ at hRank
  rw [show Fintype.card R' = Fintype.card R - S.card by simp [R']] at hRank
  have hZcount : S.card ≤ ((S ∪ T) ∩ Z).card := by
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hj), hSZ hj⟩
  refine ⟨S ∪ T,hLift,?_,?_,?_⟩
  · intro j hj
    rcases Finset.mem_union.mp hj with hs | ht
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (hSZ hs))))
    · rcases Finset.mem_union.mp (hT ht) with hp | hx
      · rcases Finset.mem_union.mp hp with hd | hz
        · exact Finset.mem_union.mpr (Or.inr hd)
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (hZ1Z hz))))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hx)))
  · rw [hInterX]
    exact hCount
  · omega

end
end MixedExchange

#print axioms MixedExchange.protected_exchange

