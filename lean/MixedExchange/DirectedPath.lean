import MixedExchange.NoShortCycle

open Matrix
namespace MixedExchange
noncomputable section

variable {K J : Type*} [Field K] [Fintype J] [DecidableEq J]

structure DirectedPath (G : Matrix J J K) (E : Finset J) {s : ℕ}
    (f : Fin s ↪ J) : Prop where
  mem : ∀ i, f i ∈ E
  edge : ∀ i j : Fin s, j.val = i.val + 1 → G (f i) (f j) ≠ 0

/-- A backward arc in a directed path closes the segment. -/
theorem directed_path_backward_closed (G : Matrix J J K) (E : Finset J)
    {s : ℕ} {f : Fin s ↪ J} (P : DirectedPath G E f)
    (i j : Fin s) (hji : j.val ≤ i.val) (ha : G (f i) (f j) ≠ 0) :
    ClosedGramWalk G E (i.val-j.val+1) := by
  let m := i.val-j.val+1
  have hm : 0 < m := by dsimp [m]; omega
  let emb : Fin m → Fin s := fun t => ⟨j.val + t.val, by
    have hh := t.isLt
    have ii := i.isLt
    dsimp [m] at hh
    omega⟩
  refine ⟨hm, (f : Fin s → J) ∘ emb, fun t => P.mem _, ?_⟩
  intro t
  by_cases ht : t.val+1 < m
  · apply P.edge
    change j.val+(if t.val+1 < m then t.val+1 else 0) = j.val+t.val+1
    rw [if_pos ht]
    omega
  · have hi : emb t = i := by
      apply Fin.ext
      have hh := t.isLt
      change j.val + t.val = i.val
      dsimp [m] at *
      omega
    have hj : emb (cycNext hm t) = j := by
      apply Fin.ext
      change j.val+(if t.val+1 < m then t.val+1 else 0) = j.val
      rw [if_neg ht, add_zero]
    change G (f (emb t)) (f (emb (cycNext hm t))) ≠ 0
    rw [hi,hj]
    exact ha

theorem path_no_backward (G : Matrix J J K) (E : Finset J) (k : ℕ)
    (h : NoSmallPrincipal G E k) {s : ℕ} (hs : s ≤ k)
    {f : Fin s ↪ J} (P : DirectedPath G E f) (i j : Fin s)
    (hji : j.val ≤ i.val) : G (f i) (f j) = 0 := by
  by_contra hn
  exact no_short_closed_walk G E k h (n := i.val-j.val+1)
    (by omega) (by have := i.isLt; omega)
    (directed_path_backward_closed G E P i j hji hn)

/-- New first vertex, with the old order unchanged. -/
def prependEmbedding {s : ℕ} (f : Fin s ↪ J) (x : J)
    (hx : ∀ i, x ≠ f i) : Fin (s+1) ↪ J where
  toFun := Fin.cases x f
  inj' := by
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro _; rfl
      · intro h
        exact False.elim (hx b (by simpa using h))
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro h
        exact False.elim (hx a (by simpa using h.symm))
      · intro h
        have eq : f a=f b := by simpa using h
        rw [f.injective eq]

@[simp] theorem prependEmbedding_zero {s : ℕ} (f : Fin s ↪ J) (x : J)
    (hx : ∀ i, x ≠ f i) : prependEmbedding f x hx 0 = x := rfl

@[simp] theorem prependEmbedding_succ {s : ℕ} (f : Fin s ↪ J) (x : J)
    (hx : ∀ i, x ≠ f i) (i : Fin s) :
    prependEmbedding f x hx i.succ = f i := rfl

theorem prependEmbedding_range {s : ℕ} (f : Fin s ↪ J) (x : J)
    (hx : ∀ i, x ≠ f i) :
    Finset.univ.map (prependEmbedding f x hx) = insert x (Finset.univ.map f) := by
  ext y
  constructor
  · intro hy
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hy
    revert hi
    refine Fin.cases ?_ (fun j => ?_) i
    · intro hi
      exact Finset.mem_insert.mpr (Or.inl (by simpa using hi.symm))
    · intro hi
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, by simpa using hi⟩))
  · intro hy
    rcases Finset.mem_insert.mp hy with he|he
    · exact Finset.mem_map.mpr ⟨0,Finset.mem_univ _, by simpa using he.symm⟩
    · obtain ⟨i,_,hi⟩ := Finset.mem_map.mp he
      exact Finset.mem_map.mpr ⟨i.succ,Finset.mem_univ _,by simpa using hi⟩

theorem prepend_incoming (G : Matrix J J K) (E : Finset J)
    {s : ℕ} (hs : 0 < s) {f : Fin s ↪ J} (P : DirectedPath G E f)
    (x : J) (hx : x ∈ E) (hn : ∀ i, x ≠ f i)
    (hi : G x (f ⟨0,hs⟩) ≠ 0) :
    DirectedPath G E (prependEmbedding f x hn) := by
  constructor
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hx
    · simpa using P.mem j
  · intro i j h
    revert h
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro h
        have : (0:ℕ)=1 := by simpa using h
        omega
      · intro h
        have hb : b.val=0 := by
          change b.val+1=1 at h
          omega
        have eq : b = ⟨0,hs⟩ := Fin.ext hb
        change G (prependEmbedding f x hn 0) (prependEmbedding f x hn b.succ) ≠ 0
        rw [prependEmbedding_zero, prependEmbedding_succ, eq]
        exact hi
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro h
        simp at h
      · intro h
        have hb : b.val=a.val+1 := by
          change b.val+1=a.val+1+1 at h
          omega
        simpa using P.edge a b hb

theorem incoming_not_on_path (G : Matrix J J K) (E : Finset J) (k : ℕ)
    (h : NoSmallPrincipal G E k) {s : ℕ} (hs : 0 < s) (hsk : s ≤ k)
    {f : Fin s ↪ J} (P : DirectedPath G E f) (x : J)
    (ha : G x (f ⟨0,hs⟩) ≠ 0) : ∀ i, x ≠ f i := by
  intro i eq
  apply ha
  rw [eq]
  exact path_no_backward G E k h hsk P i ⟨0,hs⟩ (by simp)

theorem incoming_annihilates (G : Matrix J J K) (E : Finset J) (k : ℕ)
    (h : NoSmallPrincipal G E k) {s : ℕ} (hs : 0 < s) (hsk : s < k)
    {f : Fin s ↪ J} (P : DirectedPath G E f) (x : J) (hx : x ∈ E)
    (ha : G x (f ⟨0,hs⟩) ≠ 0) :
    (∀ i, x ≠ f i) ∧ (∀ i, G (f i) x = 0) := by
  let hn := incoming_not_on_path G E k h hs hsk.le P x ha
  let Q := prepend_incoming G E hs P x hx hn ha
  refine ⟨hn, fun i => ?_⟩
  have hz := path_no_backward G E k h (by omega : s+1 ≤ k) Q
      i.succ 0 (by simp)
  simpa using hz

end
end MixedExchange
#print axioms MixedExchange.incoming_annihilates

