
import MixedExchange.RectangularRank
import MixedExchange.JointRank
import MixedExchange.RankDrop
import MixedExchange.ComplementCount
import ExactExchange.BasisTransition

open scoped BigOperators Matrix
namespace MixedExchange
noncomputable section

variable {F R : Type} [Field F] [Fintype R] [DecidableEq R]

def finsetInclusion (S : Finset R) : ↥S ↪ R :=
  ⟨Subtype.val,Subtype.val_injective⟩

/-- Literal historical rank-bound exchange in an arbitrary invertible basis
transition K. A-elements are columns of K; B-elements are distinct standard
columns indexed by the same coordinate type. The returned replacement matrices
list exactly the complementary resulting bases:
first keeps standard columns V and the K-columns outside U, second keeps
K-columns U and standard columns outside V. -/
theorem historical_rank_exchange (K : Matrix R R F) (hK : K.det ≠ 0)
    (X Y : Finset R) (p : ℕ) (hy : Y.card ≤ p) (hp : p ≤ X.card) :
    ∃ (U V : Finset R) (f : ↥(Finset.univ \ V) ↪ R),
      Finset.univ.map f = Finset.univ \ U ∧
      (U ∩ X).card = p ∧ Y ⊆ V ∧ U.card = V.card ∧
      U.card + X.card ≤ p + (jointMatrix K X Y).rank ∧
      U.card ≤ (jointMatrix K (U ∩ X) Y).rank ∧
      (MatroidGap.replaceColumns K (finsetInclusion (Finset.univ \ V)) f).det ≠ 0 ∧
      (K * MatroidGap.replaceColumns K⁻¹ f (finsetInclusion (Finset.univ \ V))).det ≠ 0 := by
  classical
  let H : Finset R := Finset.univ \ Y
  let Z : Finset R := Finset.univ \ X
  let L : Matrix ↥H R F := K.submatrix Subtype.val id
  let Q : Matrix R ↥H F := K⁻¹.submatrix id Subtype.val
  have hLQ : L * Q = 1 := by
    have he := Matrix.mul_nonsing_inv K (isUnit_iff_ne_zero.mpr hK)
    ext i j
    have hh := congrArg (fun M : Matrix R R F => M i.val j.val) he
    simpa [L,Q,Matrix.mul_apply,Matrix.one_apply] using hh
  have hXZ : Disjoint X Z := by
    rw [Finset.disjoint_left]
    intro j hj hz
    exact (Finset.mem_sdiff.mp hz).2 hj
  have hXZall : X ∪ Z = Finset.univ := by
    ext j
    simp [Z]
  have hH : H.card + Y.card = Fintype.card R := by
    dsimp [H]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Y),Finset.card_univ]
    exact Nat.sub_add_cancel (Finset.card_le_univ Y)
  have hZ : Z.card + X.card = Fintype.card R := by
    dsimp [Z]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X),Finset.card_univ]
    exact Nat.sub_add_cancel (Finset.card_le_univ X)
  have hk : (X.card - p) + Z.card ≤ Fintype.card ↥H := by
    rw [Fintype.card_coe]
    omega
  obtain ⟨I,g,hLa,hQb,hx,hfloor⟩ :=
    rectangular_rank_exchange L Q hLQ X Z hXZ hXZall (X.card - p) hk
  let S : Finset R := Finset.univ.map g
  let t : ↥I ↪ R := ⟨fun i => i.val.val,fun a b he => Subtype.ext (Subtype.ext he)⟩
  let I₀ : Finset R := Finset.univ.map t
  let U : Finset R := Finset.univ \ S
  let V : Finset R := Finset.univ \ I₀
  have hSc : S.card = I.card := by simp [S]
  have hIc : I₀.card = I.card := by simp [I₀]
  have hUc : U.card = Fintype.card R - I.card := by
    dsimp [U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,hSc]
  have hVc : V.card = Fintype.card R - I.card := by
    dsimp [V]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I₀),Finset.card_univ,hIc]
  have hYV : Y ⊆ V := by
    intro y hyY
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hh
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hh
    have hiH : t i ∈ H := i.val.property
    exact (Finset.mem_sdiff.mp hiH).2 (hi.symm ▸ hyY)
  have hUX : (U ∩ X).card = p := by
    have hh := complement_count_bound X S p (Finset.univ \ X).card hp hx (by simp)
    exact hh.1
  have hSXsplit : S ∩ X ∪ S ∩ Z = S := by
    ext j
    simp [Z]
    tauto
  have hSXdis : Disjoint (S ∩ X) (S ∩ Z) := by
    rw [Finset.disjoint_left]
    intro j hj hz
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).2).2 (Finset.mem_inter.mp hj).2
  have hSsum := Finset.card_union_of_disjoint hSXdis
  rw [hSXsplit] at hSsum
  change (S ∩ X).card = X.card - p at hx
  have hRankX := jointMatrix_rank K X Y
  change (jointMatrix K X Y).rank = Y.card +
    (L.submatrix id (Subtype.val : ↥X → R)).rank at hRankX
  rw [Fintype.card_coe] at hfloor
  change H.card ≤ (L.submatrix id (Subtype.val : ↥X → R)).rank +
    (S ∩ Z).card at hfloor
  have hUniform : U.card + X.card ≤ p + (jointMatrix K X Y).rank := by
    have hle := Finset.card_le_univ I₀
    omega
  have hRD := restrict_columns_rank_drop L X (U ∩ X) Finset.inter_subset_right
  rw [hUX] at hRD
  have hRankU := jointMatrix_rank K (U ∩ X) Y
  change (jointMatrix K (U ∩ X) Y).rank = Y.card +
    (L.submatrix id (Subtype.val : ↥(U ∩ X) → R)).rank at hRankU
  have hLocal : U.card ≤ (jointMatrix K (U ∩ X) Y).rank := by omega
  have hCompV : Finset.univ \ V = I₀ := by
    ext j
    simp [V]
  have hCompU : Finset.univ \ U = S := by
    ext j
    simp [U]
  let u : ↥I → ↥(Finset.univ \ V) := fun i =>
    ⟨t i, hCompV.symm ▸ Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hu : Function.Bijective u := by
    constructor
    · intro i j he
      exact t.injective (congrArg (fun x : ↥(Finset.univ \ V) => (x : R)) he)
    · intro j
      have hj : j.val ∈ I₀ := hCompV ▸ j.property
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hj
      exact ⟨i,Subtype.ext hi⟩
  let e := Equiv.ofBijective u hu
  let f : ↥(Finset.univ \ V) ↪ R := e.symm.toEmbedding.trans g
  have he (i : ↥(Finset.univ \ V)) : t (e.symm i) = i.val :=
    congrArg Subtype.val (e.apply_symm_apply i)
  have hf : Finset.univ.map f = S := by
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
  have hMinorA : K.submatrix (finsetInclusion (Finset.univ \ V)) f =
      (L.submatrix Subtype.val g).submatrix e.symm e.symm := by
    ext i j
    change K i.val (g (e.symm j)) = K (t (e.symm i)) (g (e.symm j))
    rw [he]
  have hMinorB : K⁻¹.submatrix f (finsetInclusion (Finset.univ \ V)) =
      (Q.submatrix g Subtype.val).submatrix e.symm e.symm := by
    ext i j
    change K⁻¹ (g (e.symm i)) j.val = K⁻¹ (g (e.symm i)) (t (e.symm j))
    rw [he]
  refine ⟨U,V,f,hf.trans hCompU.symm,hUX,hYV,hUc.trans hVc.symm,hUniform,hLocal,?_,?_⟩
  · rw [MatroidGap.replaceColumns_det,hMinorA,Matrix.det_submatrix_equiv_self]
    exact hLa
  · rw [Matrix.det_mul,MatroidGap.replaceColumns_det,hMinorB,Matrix.det_submatrix_equiv_self]
    exact mul_ne_zero hK hQb

#print axioms historical_rank_exchange

end
end MixedExchange

