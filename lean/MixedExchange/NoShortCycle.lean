import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.Embedding

open Matrix
namespace MixedExchange
noncomputable section

variable {K J : Type*} [Field K] [Fintype J] [DecidableEq J]

/-- All nonempty principal submatrices on E of size at most k are singular. -/
def NoSmallPrincipal (G : Matrix J J K) (E : Finset J) (k : ℕ) : Prop :=
  ∀ S : Finset J, S ⊆ E → 0 < S.card → S.card ≤ k →
    (G.submatrix (Subtype.val : ↥S → J) Subtype.val).det = 0

def cycNext {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨if i.val + 1 < n then i.val + 1 else 0, by split <;> omega⟩

def cycPrev {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by split <;> omega⟩

def cyclePerm {n : ℕ} (hn : 0 < n) : Equiv.Perm (Fin n) where
  toFun := cycNext hn
  invFun := cycPrev hn
  left_inv i := by
    have hi := i.isLt
    apply Fin.ext
    change (if (if i.val+1<n then i.val+1 else 0)=0 then n-1 else
      (if i.val+1<n then i.val+1 else 0)-1)=i.val
    by_cases hlt : i.val+1<n
    · simp [hlt]
    · simp [hlt]
      omega
  right_inv i := by
    apply Fin.ext
    simp only [cycPrev, cycNext]
    split_ifs <;> omega

def rotateIndex {n : ℕ} (j t : Fin n) : Fin n :=
  ⟨if j.val + t.val < n then j.val + t.val else j.val + t.val - n,
    by split <;> omega⟩

theorem rotate_next {n : ℕ} (hn : 0 < n) (j t : Fin n) :
    rotateIndex j (cycNext hn t) = cycNext hn (rotateIndex j t) := by
  apply Fin.ext
  simp only [rotateIndex, cycNext]
  split_ifs <;> omega

def ClosedGramWalk (G : Matrix J J K) (E : Finset J) (m : ℕ) : Prop :=
  ∃ (hm : 0 < m) (f : Fin m → J),
    (∀ i, f i ∈ E) ∧ (∀ i, G (f i) (f (cycNext hm i)) ≠ 0)

/-- A repeated vertex in any linearly indexed directed walk closes a shorter
    nonempty walk. The endpoints themselves need not be distinct labels. -/
theorem closed_gram_walk_of_repeat (G : Matrix J J K) (E : Finset J)
    {n : ℕ} (f : Fin n → J) (he : ∀ i, f i ∈ E)
    (hp : ∀ i j : Fin n, j.val = i.val + 1 → G (f i) (f j) ≠ 0)
    (a b : Fin n) (hab : a.val < b.val) (hre : f a = f b) :
    ClosedGramWalk G E (b.val - a.val) := by
  let m := b.val - a.val
  have hm : 0 < m := by dsimp [m]; omega
  let emb : Fin m → Fin n := fun i => ⟨a.val + i.val, by
    have := i.isLt
    dsimp [m] at this
    omega⟩
  refine ⟨hm, f ∘ emb, fun i => he _, ?_⟩
  intro i
  by_cases hi : i.val + 1 < m
  · apply hp
    change a.val + (if i.val + 1 < m then i.val + 1 else 0) = a.val + i.val + 1
    rw [if_pos hi]
    omega
  · have ha : emb (cycNext hm i) = a := by
      apply Fin.ext
      simp [emb,cycNext,hi]
    change G (f (emb i)) (f (emb (cycNext hm i))) ≠ 0
    rw [ha, hre]
    apply hp
    dsimp [emb,m] at *
    omega

/-- A non-successor arc in a closed walk supplies a strictly shorter closed walk. -/
theorem closed_gram_walk_of_chord (G : Matrix J J K) (E : Finset J)
    {n : ℕ} (hn : 0 < n) (f : Fin n → J)
    (he : ∀ t, f t ∈ E)
    (hc : ∀ t, G (f t) (f (cycNext hn t)) ≠ 0)
    (i j : Fin n) (hij : j ≠ cycNext hn i) (arc : G (f i) (f j) ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ClosedGramWalk G E m := by
  let m := if j.val ≤ i.val then i.val - j.val + 1 else n - j.val + i.val + 1
  have hneq : j.val ≠ (cycNext hn i).val := fun h => hij (Fin.ext h)
  have hm : 0 < m := by dsimp [m]; split <;> omega
  have hmn : m < n := by
    dsimp [m]
    simp only [cycNext] at hneq
    split_ifs at * <;> omega
  let emb : Fin m → Fin n := fun t => rotateIndex j (Fin.castLE hmn.le t)
  have first (t : Fin m) (ht : t.val = 0) : emb t = j := by
    apply Fin.ext
    simp [emb, rotateIndex, ht, j.isLt]
  have last (t : Fin m) (ht : t.val + 1 = m) : emb t = i := by
    apply Fin.ext
    simp only [emb, rotateIndex, Fin.val_castLE]
    dsimp [m] at ht
    split_ifs at * <;> omega
  refine ⟨m, hm, hmn, hm, f ∘ emb, fun t => he _, ?_⟩
  intro t
  by_cases ht : t.val + 1 < m
  · have eq : Fin.castLE hmn.le (cycNext hm t) =
        cycNext hn (Fin.castLE hmn.le t) := by
      apply Fin.ext
      have hn' : t.val + 1 < n := by omega
      simp [cycNext, ht, hn']
    change G (f (emb t)) (f (emb (cycNext hm t))) ≠ 0
    have hEq : emb (cycNext hm t) = cycNext hn (emb t) := by
      unfold emb
      rw [eq, rotate_next]
    rw [hEq]
    exact hc _
  · have hlast : t.val + 1 = m := by omega
    have hzero : (cycNext hm t).val = 0 := by simp [cycNext,ht]
    change G (f (emb t)) (f (emb (cycNext hm t))) ≠ 0
    rw [last t hlast, first _ hzero]
    exact arc

/-- No closed directed walk of positive length <= k survives the principal-minor
    condition. Minimal closed walk, not an assumed cycle-determinant sign lemma. -/
theorem no_short_closed_walk (G : Matrix J J K) (E : Finset J) (k : ℕ)
    (h : NoSmallPrincipal G E k) {n : ℕ} (hn : 0 < n) (hnk : n ≤ k) :
    ¬ ClosedGramWalk G E n := by
  classical
  intro hw
  have ex : ∃ m : ℕ, 0 < m ∧ m ≤ k ∧ ClosedGramWalk G E m := ⟨n, hn, hnk, hw⟩
  let m := Nat.find ex
  have spec := Nat.find_spec ex
  change 0 < m ∧ m ≤ k ∧ ClosedGramWalk G E m at spec
  obtain ⟨hm, hmk, hpos, f, he, hc⟩ := spec
  have minimal : ∀ l : ℕ, 0 < l → l < m → ¬ ClosedGramWalk G E l := by
    intro l hl hlm hcl
    have hh := Nat.find_min' ex (show 0 < l ∧ l ≤ k ∧ ClosedGramWalk G E l
      from ⟨hl, le_trans hlm.le hmk, hcl⟩)
    dsimp [m] at hlm
    omega
  have hp : ∀ a b : Fin m, b.val = a.val + 1 → G (f a) (f b) ≠ 0 := by
    intro a b hab
    have eq : cycNext hpos a = b := by
      apply Fin.ext
      have hh : a.val + 1 < m := by omega
      simp [cycNext, hh, hab]
    rw [← eq]
    exact hc a
  have inj : Function.Injective f := by
    intro a b eq
    by_contra ne
    have nv : a.val ≠ b.val := fun h => ne (Fin.ext h)
    rcases lt_or_gt_of_ne nv with ab|ba
    · exact minimal (b.val-a.val) (by omega) (by omega)
        (closed_gram_walk_of_repeat G E f he hp a b ab eq)
    · exact minimal (a.val-b.val) (by omega) (by omega)
        (closed_gram_walk_of_repeat G E f he hp b a ba eq.symm)
  have zeros : ∀ i j : Fin m, j ≠ cycNext hpos i → G (f i) (f j) = 0 := by
    intro i j hj
    by_contra hnz
    obtain ⟨l,hl,hlm,hw⟩ := closed_gram_walk_of_chord G E hpos f he hc i j hj hnz
    exact minimal l hl hlm hw
  let S : Finset J := Finset.univ.map ⟨f,inj⟩
  have hS : S.card = m := by simp [S]
  have hsub : S ⊆ E := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact he i
  let e : Fin m ≃ ↥S := Equiv.ofBijective
    (fun i => ⟨f i, Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩) (by
      constructor
      · intro i j hij
        apply inj
        exact congrArg Subtype.val hij
      · intro x
        obtain ⟨i,_,hi⟩ := Finset.mem_map.mp x.property
        exact ⟨i, Subtype.ext hi⟩)
  let H : Matrix (Fin m) (Fin m) K := G.submatrix f f
  have hdet : H.det = 0 := by
    have hd := h S hsub (by rw [hS]; exact hm) (by rw [hS]; exact hmk)
    have re := Matrix.det_submatrix_equiv_self e
      (G.submatrix (Subtype.val : ↥S → J) Subtype.val)
    change H.det = (G.submatrix (Subtype.val : ↥S → J) Subtype.val).det at re
    exact re.trans hd
  let p := cyclePerm hpos
  have diag : H.submatrix id p = Matrix.diagonal (fun i => G (f i) (f (p i))) := by
    ext i j
    by_cases eq : i = j
    · subst j
      simp [H]
    · have neq : p j ≠ cycNext hpos i := by
        intro h'
        apply eq
        apply p.injective
        exact h'.symm
      simp [H, Matrix.diagonal_apply_ne _ eq, zeros i (p j) neq]
  have hnz : (H.submatrix id p).det ≠ 0 := by
    rw [diag, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hc i)
  rw [Matrix.det_permute' p H, hdet, mul_zero] at hnz
  exact hnz rfl

end
end MixedExchange
#print axioms MixedExchange.no_short_closed_walk

