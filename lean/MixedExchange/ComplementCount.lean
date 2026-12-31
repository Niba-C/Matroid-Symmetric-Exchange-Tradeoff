
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace MixedExchange
variable {J : Type} [Fintype J] [DecidableEq J]

/-- Complementing an exact omitted count and an outside lower floor gives
the precise historical intersection count and stronger uniform size cap. -/
theorem complement_count_bound (X S : Finset J) (p d : ℕ)
    (hp : p ≤ X.card)
    (hx : (S ∩ X).card = X.card - p)
    (hz : (Finset.univ \ X).card - d ≤ (S ∩ (Finset.univ \ X)).card) :
    ((Finset.univ \ S) ∩ X).card = p ∧
      ((Finset.univ : Finset J) \ S).card ≤ p + d := by
  classical
  let U : Finset J := Finset.univ \ S
  let Z : Finset J := Finset.univ \ X
  have hUX : U ∩ X = X \ (S ∩ X) := by
    ext j
    simp [U]
    tauto
  have hUZ : U ∩ Z = Z \ (S ∩ Z) := by
    ext j
    simp [U,Z]
    tauto
  have hsx : S ∩ X ⊆ X := Finset.inter_subset_right
  have hsz : S ∩ Z ⊆ Z := Finset.inter_subset_right
  have hcx : (U ∩ X).card = p := by
    rw [hUX,Finset.card_sdiff_of_subset hsx,hx]
    omega
  have hcz : (U ∩ Z).card ≤ d := by
    rw [hUZ,Finset.card_sdiff_of_subset hsz]
    change Z.card - d ≤ (S ∩ Z).card at hz
    omega
  have hsplit : U ∩ X ∪ U ∩ Z = U := by
    ext j
    simp [Z]
    tauto
  have hdis : Disjoint (U ∩ X) (U ∩ Z) := by
    rw [Finset.disjoint_left]
    intro j hj hq
    have h1 := (Finset.mem_inter.mp hj).2
    have h2 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hq).2).2
    exact h2 h1
  have hc := Finset.card_union_of_disjoint hdis
  rw [hsplit,hcx] at hc
  refine ⟨hcx,?_⟩
  change U.card ≤ p + d
  omega

#print axioms complement_count_bound
end MixedExchange

