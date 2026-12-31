import MixedExchange.NoShortCycle
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Data.Fintype.Card

namespace MixedExchange
noncomputable section
open scoped Matrix

variable {K J R : Type*} [Field K] [Fintype J] [DecidableEq J]

/-- A nonzero entry of a matrix power certifies an actual directed walk.
No cancellation can invalidate this implication. -/
theorem nonzero_power_walk (M : Matrix J J K) (n : ℕ)
    (i j : J) (h : (M ^ n) i j ≠ 0) :
    ∃ f : Fin (n + 1) → J, f 0 = i ∧ f (Fin.last n) = j ∧
      ∀ a b : Fin (n + 1), b.val = a.val + 1 → M (f a) (f b) ≠ 0 := by
  classical
  induction n generalizing i j with
  | zero =>
    have hij : i = j := by
      by_contra hne
      apply h
      simp [Matrix.one_apply, hne]
    subst j
    refine ⟨fun _ => i, rfl, rfl, ?_⟩
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    omega
  | succ n ih =>
    have hsum : (∑ k : J, (M ^ n) i k * M k j) ≠ 0 := by
      simpa only [pow_succ, Matrix.mul_apply] using h
    obtain ⟨k, hk⟩ : ∃ k : J, (M ^ n) i k * M k j ≠ 0 := by
      by_contra hn
      apply hsum
      apply Finset.sum_eq_zero
      intro k _
      by_contra hk
      exact hn ⟨k, hk⟩
    have hk' := mul_ne_zero_iff.mp hk
    obtain ⟨f, hf0, hfl, hwalk⟩ := ih i k hk'.1
    let g : Fin (n + 1 + 1) → J := fun a =>
      if ha : a.val < n + 1 then f ⟨a.val, ha⟩ else j
    refine ⟨g, ?_, ?_, ?_⟩
    · have h0 : (0 : Fin (n+1)).val = 0 := rfl
      simpa [g, h0] using hf0
    · simp [g]
    · intro a b hab
      have ha : a.val < n + 1 := by have hb := b.isLt; omega
      by_cases hb : b.val < n + 1
      · simp only [g, dif_pos ha, dif_pos hb]
        exact hwalk ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab
      · have ha' : (⟨a.val, ha⟩ : Fin (n+1)) = Fin.last n := by
          apply Fin.ext
          change a.val = n
          have hbl := b.isLt
          omega
        simp only [g, dif_pos ha, dif_neg hb, ha', hfl]
        exact hk'.2

/-- A matrix with no nonsingular nonempty principal submatrix is nilpotent:
any nonzero entry of its |J|-th power would give a repeated-vertex walk,
hence a forbidden short directed closed walk. -/
theorem nilpotent_of_no_principal (M : Matrix J J K)
    (h : NoSmallPrincipal M (Finset.univ : Finset J) (Fintype.card J)) :
    IsNilpotent M := by
  classical
  refine ⟨Fintype.card J, ?_⟩
  ext i j
  change (M ^ Fintype.card J) i j = 0
  by_contra hn
  obtain ⟨f, _, _, hf⟩ := nonzero_power_walk M (Fintype.card J) i j hn
  have hni : ¬ Function.Injective f := by
    intro hi
    have hc := Fintype.card_le_of_injective f hi
    simp at hc
  obtain ⟨a, b, hab, hne⟩ : ∃ a b : Fin (Fintype.card J + 1),
      f a = f b ∧ a ≠ b := by
    by_contra hn
    apply hni
    intro a b hab
    by_contra hne
    exact hn ⟨a, b, hab, hne⟩
  have hne' : a.val ≠ b.val := fun he => hne (Fin.ext he)
  have hstop (a b : Fin (Fintype.card J + 1)) (hlt : a.val < b.val)
      (he : f a = f b) : False := by
    apply no_short_closed_walk M Finset.univ (Fintype.card J) h
      (n := b.val - a.val) (by omega) (by have hb := b.isLt; omega)
    exact closed_gram_walk_of_repeat M Finset.univ f
      (fun _ => Finset.mem_univ _) hf a b hlt he
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact hstop a b hlt hab
  · exact hstop b a hgt hab.symm

variable [Fintype R] [DecidableEq R]

theorem rect_pow_succ (A : Matrix R J K) (B : Matrix J R K) (n : ℕ) :
    (A * B) ^ (n + 1) = A * (B * A) ^ n * B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (A * B) (n+1), ih, pow_succ (B * A) n]
    simp only [Matrix.mul_assoc]

theorem nilpotent_rect_of_gram (A : Matrix R J K) (B : Matrix J R K)
    (h : IsNilpotent (B * A)) : IsNilpotent (A * B) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n + 1, ?_⟩
  rw [rect_pow_succ, hn]
  simp

theorem one_sub_rect_det_ne_zero (A : Matrix R J K) (B : Matrix J R K)
    (h : NoSmallPrincipal (B * A) (Finset.univ : Finset J) (Fintype.card J)) :
    (1 - A * B).det ≠ 0 := by
  have hn := nilpotent_rect_of_gram A B (nilpotent_of_no_principal (B * A) h)
  have hu : IsUnit (1 - A * B) := hn.isUnit_one_sub
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)

end
end MixedExchange

#print axioms MixedExchange.nilpotent_of_no_principal
#print axioms MixedExchange.one_sub_rect_det_ne_zero

