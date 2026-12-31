import MixedExchange.TradeoffAlternative
import MixedExchange.TradeoffOverlap

namespace MixedExchange
noncomputable section
open scoped Matrix

variable {K R : Type} [Field K] [Fintype R] [DecidableEq R]

/-- The arbitrary quota alternative, retaining shared labels in the
original normalized square chart. -/
theorem literal_overlap_protected_or_quota
    (K₀ : Matrix R R K) (hK₀ : K₀.det ≠ 0)
    (C X Y₁ Y₂ : Finset R)
    (hC : ∀ i c, c ∈ C → K₀ i c = (1 : Matrix R R K) i c)
    (hXC : Disjoint X C) (hDis : Disjoint Y₁ Y₂)
    (hAll : Y₁ ∪ Y₂ = Finset.univ \ C) (p : ℕ) :
    ∃ E : TradeoffExchange K₀ X, E.V ⊆ Finset.univ \ C ∧
      ((E.V ⊆ Y₁ ∧ X.card + 1 ≤ E.V.card + p) ∨ (E.V ∩ Y₂).card = p) := by
  classical
  let H : Finset R := Finset.univ \ C
  let a := finsetInclusion H
  let M : Matrix ↥H ↥H K := K₀.submatrix Subtype.val Subtype.val
  let X' : Finset ↥H := Finset.univ.filter (fun x => x.val ∈ X)
  let Y₁' : Finset ↥H := Finset.univ.filter (fun y => y.val ∈ Y₁)
  let Y₂' : Finset ↥H := Finset.univ.filter (fun y => y.val ∈ Y₂)
  have hM : M.det ≠ 0 := by
    change (K₀.submatrix (Subtype.val : ↥(Finset.univ \ C) → R) Subtype.val).det ≠ 0
    rwa [shared_restriction_det K₀ C hC]
  have hXH : X ⊆ H := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hc => Finset.disjoint_left.mp hXC hx hc⟩
  have hY₁H : Y₁ ⊆ H := by change Y₁ ⊆ Finset.univ \ C; rw [←hAll]; exact Finset.subset_union_left
  have hY₂H : Y₂ ⊆ H := by change Y₂ ⊆ Finset.univ \ C; rw [←hAll]; exact Finset.subset_union_right
  have hmapX : X'.map a = X := map_restriction_filter H X hXH
  have hmapY₁ : Y₁'.map a = Y₁ := map_restriction_filter H Y₁ hY₁H
  have hmapY₂ : Y₂'.map a = Y₂ := map_restriction_filter H Y₂ hY₂H
  have hxc : X'.card = X.card := by rw [←hmapX,Finset.card_map]
  have hDis' : Disjoint Y₁' Y₂' := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    exact Finset.disjoint_left.mp hDis (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hAll' : Y₁' ∪ Y₂' = Finset.univ := by
    ext y
    simp only [Y₁',Y₂',Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    have hp : y.val ∈ Y₁ ∪ Y₂ := hAll.symm ▸ y.property
    simpa only [Finset.mem_union] using hp
  obtain ⟨E',hAlt⟩ := literal_protected_or_quota M hM X' Y₁' Y₂' hDis' hAll' p
  obtain ⟨E,hV⟩ := tradeoff_exchange_lift_shared K₀ hK₀ C X hC X' E'
    (fun i hi => (Finset.mem_filter.mp hi).2)
  refine ⟨E,?_⟩
  constructor
  · rw [hV]
    exact map_inclusion_subset H E'.V
  · rcases hAlt with h|h
    · left
      constructor
      · rw [hV,←hmapY₁]
        exact Finset.map_subset_map.mpr h.1
      · rw [hV,Finset.card_map,←hxc]
        exact h.2
    · right
      rw [hV,←hmapY₂,←Finset.map_inter,Finset.card_map]
      exact h

end
end MixedExchange

#print axioms MixedExchange.literal_overlap_protected_or_quota

