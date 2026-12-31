import MixedExchange.Nilpotent
import MixedExchange.MaxGram
import MixedExchange.Core

namespace MixedExchange
noncomputable section
open scoped Matrix

variable {K J R : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Acyclicity inside a fixed label set implies nilpotency of its principal
matrix. Working with ambient walks avoids dependent reindexing of every
smaller principal minor. -/
theorem nilpotent_submatrix_of_no_principal (M : Matrix J J K) (Z : Finset J)
    (h : NoSmallPrincipal M Z Z.card) :
    IsNilpotent (M.submatrix (Subtype.val : ↥Z → J) (Subtype.val : ↥Z → J)) := by
  classical
  let N := M.submatrix (Subtype.val : ↥Z → J) (Subtype.val : ↥Z → J)
  refine ⟨Z.card, ?_⟩
  ext i j
  change (N ^ Z.card) i j = 0
  by_contra hn
  obtain ⟨f, _, _, hf⟩ := nonzero_power_walk N Z.card i j hn
  have hni : ¬ Function.Injective f := by
    intro hi
    have hc := Fintype.card_le_of_injective f hi
    simp at hc
  obtain ⟨a, b, hab, hne⟩ : ∃ a b : Fin (Z.card + 1),
      f a = f b ∧ a ≠ b := by
    by_contra hn
    apply hni
    intro a b hab
    by_contra hne
    exact hn ⟨a,b,hab,hne⟩
  have hne' : a.val ≠ b.val := fun he => hne (Fin.ext he)
  have hstop (a b : Fin (Z.card + 1)) (hlt : a.val < b.val)
      (he : f a = f b) : False := by
    apply no_short_closed_walk M Z Z.card h
      (n := b.val - a.val) (by omega) (by have hb := b.isLt; omega)
    exact closed_gram_walk_of_repeat M Z (fun i => (f i).val)
      (fun i => (f i).property) hf a b hlt (congrArg Subtype.val he)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact hstop a b hlt hab
  · exact hstop b a hgt hab.symm

variable [Fintype R] [DecidableEq R]

theorem one_sub_aggregate_det_ne_zero (A : Matrix R J K) (B : Matrix J R K)
    (Z : Finset J) (h : NoSmallPrincipal (B * A) Z Z.card) :
    (1 - aggregate A B Z).det ≠ 0 := by
  let AZ : Matrix R ↥Z K := A.submatrix id Subtype.val
  let BZ : Matrix ↥Z R K := B.submatrix Subtype.val id
  have hn := nilpotent_submatrix_of_no_principal (B * A) Z h
  rw [← principalGram_eq A B Z] at hn
  have hn' : IsNilpotent (BZ * AZ) := hn
  have hn'' := nilpotent_rect_of_gram AZ BZ hn'
  have hu : IsUnit (1 - aggregate A B Z) := hn''.isUnit_one_sub
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)

end
end MixedExchange

#print axioms MixedExchange.nilpotent_submatrix_of_no_principal
#print axioms MixedExchange.one_sub_aggregate_det_ne_zero

