import MixedExchange.TradeoffLiteral
import MixedExchange.OverlapHelpers

namespace MixedExchange
noncomputable section
open scoped Matrix

variable {F R : Type} [Field F] [Fintype R] [DecidableEq R]

theorem map_inclusion_subset (H : Finset R) (S : Finset ↥H) :
    S.map (finsetInclusion H) ⊆ H := by
  intro j hj
  obtain ⟨i,_,he⟩ := Finset.mem_map.mp hj
  change i.val = j at he
  exact he ▸ i.property

theorem map_restriction_filter (H S : Finset R) (hS : S ⊆ H) :
    (Finset.univ.filter (fun i : ↥H => i.val ∈ S)).map (finsetInclusion H) = S := by
  ext j
  constructor
  · intro hj
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hj
    change i.val = j at he
    exact he ▸ (Finset.mem_filter.mp hi).2
  · intro hj
    exact Finset.mem_map.mpr ⟨⟨j,hS hj⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩

/-- Lift a literal exchange off shared identity columns to the original
matrix, using the exact inverse restriction and the same two minor images. -/
theorem tradeoff_exchange_lift_shared
    (K : Matrix R R F) (hK : K.det ≠ 0) (C X : Finset R)
    (hC : ∀ i c, c ∈ C → K i c = (1 : Matrix R R F) i c)
    (X₀ : Finset ↥(Finset.univ \ C))
    (E₀ : TradeoffExchange
      (K.submatrix (Subtype.val : ↥(Finset.univ \ C) → R) Subtype.val) X₀)
    (hX : ∀ i ∈ X₀, i.val ∈ X) :
    ∃ E : TradeoffExchange K X,
      E.V = E₀.V.map (finsetInclusion (Finset.univ \ C)) := by
  classical
  let H : Finset R := Finset.univ \ C
  let a := finsetInclusion H
  let K₀ : Matrix ↥H ↥H F := K.submatrix Subtype.val Subtype.val
  let t := (finsetInclusion E₀.U).trans a
  let g := E₀.donor.trans a
  have hA := E₀.detB
  rw [MatroidGap.replaceColumns_det] at hA
  have hA' : (K.submatrix g t).det ≠ 0 := hA
  have hB := E₀.detA
  rw [Matrix.det_mul,MatroidGap.replaceColumns_det] at hB
  have hB' : (K⁻¹.submatrix t g).det ≠ 0 := by
    have he : K⁻¹.submatrix t g =
        (K⁻¹.submatrix (Subtype.val : ↥H → R) Subtype.val).submatrix
          (finsetInclusion E₀.U) E₀.donor := rfl
    rw [he,shared_restriction_inv K hK C hC]
    exact (mul_ne_zero_iff.mp hB).2
  obtain ⟨E,_,hV⟩ := tradeoff_exchange_of_minors K hK X t g
    (fun i => hX i.val (E₀.subset i.property)) hA' hB'
  refine ⟨E,?_⟩
  rw [hV]
  change Finset.univ.map (E₀.donor.trans a) = (Finset.univ.map E₀.donor).map a
  rw [Finset.map_map]

/-- All-field exact-count tradeoff with shared labels retained. C consists
of the shared identity columns; the opposite-side partition covers exactly
the nonshared labels. Both resulting base pairs are literal in the original
ambient coordinates. -/
theorem literal_overlap_count_tradeoff
    (K : Matrix R R F) (hK : K.det ≠ 0)
    (C X Y₁ Y₂ : Finset R)
    (hC : ∀ i c, c ∈ C → K i c = (1 : Matrix R R F) i c)
    (hXC : Disjoint X C) (hDis : Disjoint Y₁ Y₂)
    (hAll : Y₁ ∪ Y₂ = Finset.univ \ C)
    (p₁ p₂ : ℕ) (hp₁ : p₁ ≤ X.card - Y₁.card) (hp₂ : p₂ ≤ X.card - Y₂.card) :
    ∃ E₁ E₂ : TradeoffExchange K X,
      E₁.V ⊆ Finset.univ \ C ∧ E₂.V ⊆ Finset.univ \ C ∧
      (E₁.V ∩ Y₂).card = p₁ ∧ (E₂.V ∩ Y₁).card = p₂ ∧
      X.card ≤ (E₁.V ∩ Y₁).card + (E₂.V ∩ Y₂).card := by
  classical
  let H : Finset R := Finset.univ \ C
  let a := finsetInclusion H
  let K₀ : Matrix ↥H ↥H F := K.submatrix Subtype.val Subtype.val
  let X₀ : Finset ↥H := Finset.univ.filter (fun x => x.val ∈ X)
  let Y₁₀ : Finset ↥H := Finset.univ.filter (fun y => y.val ∈ Y₁)
  let Y₂₀ : Finset ↥H := Finset.univ.filter (fun y => y.val ∈ Y₂)
  have hK₀ : K₀.det ≠ 0 := by
    change (K.submatrix (Subtype.val : ↥(Finset.univ \ C) → R) Subtype.val).det ≠ 0
    rwa [shared_restriction_det K C hC]
  have hXH : X ⊆ H := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hc => Finset.disjoint_left.mp hXC hx hc⟩
  have hY₁H : Y₁ ⊆ H := by change Y₁ ⊆ Finset.univ \ C; rw [←hAll]; exact Finset.subset_union_left
  have hY₂H : Y₂ ⊆ H := by change Y₂ ⊆ Finset.univ \ C; rw [←hAll]; exact Finset.subset_union_right
  have hmapX : X₀.map a = X := map_restriction_filter H X hXH
  have hmapY₁ : Y₁₀.map a = Y₁ := map_restriction_filter H Y₁ hY₁H
  have hmapY₂ : Y₂₀.map a = Y₂ := map_restriction_filter H Y₂ hY₂H
  have hxc : X₀.card = X.card := by rw [←hmapX,Finset.card_map]
  have hy₁c : Y₁₀.card = Y₁.card := by rw [←hmapY₁,Finset.card_map]
  have hy₂c : Y₂₀.card = Y₂.card := by rw [←hmapY₂,Finset.card_map]
  have hDis₀ : Disjoint Y₁₀ Y₂₀ := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    exact Finset.disjoint_left.mp hDis (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hAll₀ : Y₁₀ ∪ Y₂₀ = Finset.univ := by
    ext y
    change y ∈ Y₁₀ ∪ Y₂₀ ↔ y ∈ Finset.univ
    simp only [Y₁₀,Y₂₀,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    have hp : y.val ∈ Y₁ ∪ Y₂ := hAll.symm ▸ y.property
    simpa only [Finset.mem_union] using hp
  obtain ⟨E₁₀,E₂₀,hq₁,hq₂,hfloor⟩ :=
    literal_count_tradeoff K₀ hK₀ X₀ Y₁₀ Y₂₀ hDis₀ hAll₀ p₁ p₂
      (by rwa [hxc,hy₁c]) (by rwa [hxc,hy₂c])
  obtain ⟨E₁,hV₁⟩ := tradeoff_exchange_lift_shared K hK C X hC X₀ E₁₀
    (fun i hi => (Finset.mem_filter.mp hi).2)
  obtain ⟨E₂,hV₂⟩ := tradeoff_exchange_lift_shared K hK C X hC X₀ E₂₀
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have hCount₁ : (E₁.V ∩ Y₂).card = p₁ := by
    rw [hV₁,←hmapY₂,←Finset.map_inter,Finset.card_map]
    exact hq₁
  have hCount₂ : (E₂.V ∩ Y₁).card = p₂ := by
    rw [hV₂,←hmapY₁,←Finset.map_inter,Finset.card_map]
    exact hq₂
  have hf₁ : (E₁.V ∩ Y₁).card = (E₁₀.V ∩ Y₁₀).card := by
    rw [hV₁,←hmapY₁,←Finset.map_inter,Finset.card_map]
  have hf₂ : (E₂.V ∩ Y₂).card = (E₂₀.V ∩ Y₂₀).card := by
    rw [hV₂,←hmapY₂,←Finset.map_inter,Finset.card_map]
  refine ⟨E₁,E₂,?_,?_,hCount₁,hCount₂,?_⟩
  · rw [hV₁]
    exact map_inclusion_subset H E₁₀.V
  · rw [hV₂]
    exact map_inclusion_subset H E₂₀.V
  · rw [hf₁,hf₂,←hxc]
    exact hfloor

end
end MixedExchange

#print axioms MixedExchange.literal_overlap_count_tradeoff

