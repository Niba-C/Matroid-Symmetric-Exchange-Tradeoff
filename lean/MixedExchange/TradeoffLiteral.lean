import MixedExchange.TradeoffMain
import MixedExchange.HistoricalLiteral

namespace MixedExchange
noncomputable section
open scoped Matrix

variable {F R W : Type} [Field F] [Fintype R] [DecidableEq R]

/-- Literal simultaneous base exchange in the normalized square chart.
The K-columns are the first base, identity columns the second. -/
structure TradeoffExchange (K : Matrix R R F) (X : Finset R) where
  U : Finset R
  donor : ↥U ↪ R
  subset : U ⊆ X
  detB : (MatroidGap.replaceColumns K donor (finsetInclusion U)).det ≠ 0
  detA : (K * MatroidGap.replaceColumns K⁻¹ (finsetInclusion U) donor).det ≠ 0

def TradeoffExchange.V {K : Matrix R R F} {X : Finset R}
    (E : TradeoffExchange K X) : Finset R := Finset.univ.map E.donor

theorem TradeoffExchange.card_eq {K : Matrix R R F} {X : Finset R}
    (E : TradeoffExchange K X) : E.V.card = E.U.card := by
  simp [TradeoffExchange.V]

/-- Reindex two actual square minors into one literal exchange. -/
theorem tradeoff_exchange_of_minors [Fintype W] [DecidableEq W]
    (K : Matrix R R F) (hK : K.det ≠ 0) (X : Finset R)
    (t g : W ↪ R) (ht : ∀ i, t i ∈ X)
    (hA : (K.submatrix g t).det ≠ 0) (hB : (K⁻¹.submatrix t g).det ≠ 0) :
    ∃ E : TradeoffExchange K X,
      E.U = Finset.univ.map t ∧ E.V = Finset.univ.map g := by
  classical
  let U : Finset R := Finset.univ.map t
  let u : W → ↥U := fun i => ⟨t i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hu : Function.Bijective u := by
    constructor
    · intro i j he
      exact t.injective (congrArg Subtype.val he)
    · intro i
      obtain ⟨j,_,he⟩ := Finset.mem_map.mp i.property
      exact ⟨j,Subtype.ext he⟩
  let e := Equiv.ofBijective u hu
  let f : ↥U ↪ R := e.symm.toEmbedding.trans g
  have he (i : ↥U) : t (e.symm i) = i.val :=
    congrArg Subtype.val (e.apply_symm_apply i)
  have hU : U ⊆ X := by
    intro j hj
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hj
    exact hi ▸ ht i
  have hf : Finset.univ.map f = Finset.univ.map g := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hj
      exact Finset.mem_map.mpr ⟨e.symm i,Finset.mem_univ _,hi⟩
    · intro hj
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hj
      refine Finset.mem_map.mpr ⟨e i,Finset.mem_univ _,?_⟩
      change g (e.symm (e i)) = j
      rwa [e.symm_apply_apply]
  have ha : K.submatrix f (finsetInclusion U) =
      (K.submatrix g t).submatrix e.symm e.symm := by
    ext i j
    change K (g (e.symm i)) j.val = K (g (e.symm i)) (t (e.symm j))
    rw [he]
  have hb : K⁻¹.submatrix (finsetInclusion U) f =
      (K⁻¹.submatrix t g).submatrix e.symm e.symm := by
    ext i j
    change K⁻¹ i.val (g (e.symm j)) = K⁻¹ (t (e.symm i)) (g (e.symm j))
    rw [he]
  have hDA : (MatroidGap.replaceColumns K f (finsetInclusion U)).det ≠ 0 := by
    rw [MatroidGap.replaceColumns_det,ha,Matrix.det_submatrix_equiv_self]
    exact hA
  have hDB : (K * MatroidGap.replaceColumns K⁻¹ (finsetInclusion U) f).det ≠ 0 := by
    rw [Matrix.det_mul,MatroidGap.replaceColumns_det,hb,Matrix.det_submatrix_equiv_self]
    exact mul_ne_zero hK hB
  let E : TradeoffExchange K X := ⟨U,f,hU,hDA,hDB⟩
  exact ⟨E,rfl,hf⟩

/-- The two protected-side counts have sum at least |X|, with specified
opposite-side counts, in the literal normalized square basis transition. -/
theorem literal_count_tradeoff
    (K : Matrix R R F) (hK : K.det ≠ 0)
    (X Y₁ Y₂ : Finset R) (hDis : Disjoint Y₁ Y₂) (hAll : Y₁ ∪ Y₂ = Finset.univ)
    (p₁ p₂ : ℕ) (hp₁ : p₁ ≤ X.card - Y₁.card) (hp₂ : p₂ ≤ X.card - Y₂.card) :
    ∃ E₁ E₂ : TradeoffExchange K X,
      (E₁.V ∩ Y₂).card = p₁ ∧ (E₂.V ∩ Y₁).card = p₂ ∧
      X.card ≤ (E₁.V ∩ Y₁).card + (E₂.V ∩ Y₂).card := by
  classical
  let A : Matrix ↥X R F := K⁻¹.submatrix Subtype.val id
  let B : Matrix R ↥X F := K.submatrix id Subtype.val
  have hAB : A * B = 1 := by
    have he := Matrix.nonsing_inv_mul K (isUnit_iff_ne_zero.mpr hK)
    ext i j
    have hh := congrArg (fun M : Matrix R R F => M i.val j.val) he
    simpa [A,B,Matrix.mul_apply,Matrix.one_apply] using hh
  obtain ⟨I₁,f₁,I₂,f₂,hA₁,hB₁,hA₂,hB₂,hCount₁,hCount₂,hFloor⟩ :=
    rectangular_count_tradeoff A B hAB Y₁ Y₂ hDis hAll p₁ p₂
      (by simpa using hp₁) (by simpa using hp₂)
  let t₁ : ↥I₁ ↪ R := (finsetInclusion I₁).trans (finsetInclusion X)
  let t₂ : ↥I₂ ↪ R := (finsetInclusion I₂).trans (finsetInclusion X)
  obtain ⟨E₁,_,hV₁⟩ := tradeoff_exchange_of_minors K hK X t₁ f₁
    (fun i => i.val.property) hB₁ hA₁
  obtain ⟨E₂,_,hV₂⟩ := tradeoff_exchange_of_minors K hK X t₂ f₂
    (fun i => i.val.property) hB₂ hA₂
  refine ⟨E₁,E₂,?_,?_,?_⟩
  · rw [hV₁]
    exact hCount₁
  · rw [hV₂]
    exact hCount₂
  · rw [hV₁,hV₂]
    simpa using hFloor

end
end MixedExchange

#print axioms MixedExchange.tradeoff_exchange_of_minors
#print axioms MixedExchange.literal_count_tradeoff

