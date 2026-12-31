import MixedExchange.DirectedPath

open Matrix
namespace MixedExchange
noncomputable section

variable {K J : Type*} [Field K] [Fintype J] [DecidableEq J]

/-- A feasible Gram path has strictly upper triangular Gram matrix with
    nonzero consecutive superdiagonal. Its kernel coefficients vanish
    at every coordinate other than the first. -/
theorem path_gram_kernel (G : Matrix J J K) (E : Finset J) (k : ℕ)
    (h : NoSmallPrincipal G E k) {s : ℕ} (hsk : s ≤ k)
    {f : Fin s ↪ J} (P : DirectedPath G E f) (c : Fin s → K) :
    (G.submatrix f f).mulVec c = 0 ↔ ∀ j : Fin s, 0 < j.val → c j = 0 := by
  classical
  constructor
  · intro hz
    have all : ∀ n : ℕ, ∀ j : Fin s, s-j.val=n → 0<j.val → c j=0 := by
      intro n
      refine Nat.strong_induction_on n ?_
      intro n ih j hjn hj
      let i : Fin s := ⟨j.val-1,by have := j.isLt; omega⟩
      have adj : j.val=i.val+1 := by dsimp [i]; omega
      have row : (∑ t : Fin s, G (f i) (f t)*c t)=0 := by
        have rr := congrFun hz i
        exact rr
      have eq : (∑ t : Fin s, G (f i) (f t)*c t)=G (f i) (f j)*c j := by
        apply Finset.sum_eq_single j
        · intro t _ ht
          by_cases hti : t.val ≤ i.val
          · rw [path_no_backward G E k h hsk P i t hti,zero_mul]
          · have ne : t.val ≠ j.val := fun e => ht (Fin.ext e)
            have big : j.val<t.val := by omega
            have short : s-t.val<n := by have := t.isLt; have := j.isLt; omega
            rw [ih (s-t.val) short t rfl (by omega),mul_zero]
        · intro hn
          exact False.elim (hn (Finset.mem_univ _))
      rw [eq] at row
      exact (mul_eq_zero.mp row).resolve_left (P.edge i j adj)
    intro j hj
    exact all (s-j.val) j rfl hj
  · intro hc
    ext i
    change (∑ j : Fin s, G (f i) (f j)*c j)=0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : 0 < j.val
    · rw [hc j hj,mul_zero]
    · rw [path_no_backward G E k h hsk P i j (by omega),zero_mul]

/-- Convenient indexing equivalence for the path's actual label finset. -/
def pathRangeEquiv {s : ℕ} (f : Fin s ↪ J) : Fin s ≃ ↥(Finset.univ.map f) :=
  Equiv.ofBijective
    (fun i => ⟨f i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
    (by
      constructor
      · intro i j eq
        apply f.injective
        exact congrArg Subtype.val eq
      · intro x
        obtain ⟨i,_,hi⟩ := Finset.mem_map.mp x.property
        exact ⟨i,Subtype.ext hi⟩)

@[simp] theorem pathRangeEquiv_val {s : ℕ} (f : Fin s ↪ J) (i : Fin s) :
    ((pathRangeEquiv f i : ↥(Finset.univ.map f)) : J)=f i := rfl

variable {R : Type*} [Fintype R] [DecidableEq R]

theorem path_gram_first_annihilated (A : Matrix R J K) (B : Matrix J R K)
    (E : Finset J) (k : ℕ) (h : NoSmallPrincipal (B*A) E k)
    {s : ℕ} (hs : 0<s) (hsk : s≤k) {f : Fin s ↪ J}
    (P : DirectedPath (B*A) E f) :
    ∀ i : Fin s, ((B*A) (f i) (f ⟨0,hs⟩))=0 :=
  fun i => path_no_backward (B*A) E k h hsk P i ⟨0,hs⟩ (by simp)

/-- The actual column-span/row-kernel intersection is the first-column line.
    This form uses the Fin-indexed path and explicit coefficient vector. -/
theorem path_gram_image_line (A : Matrix R J K) (B : Matrix J R K)
    (E : Finset J) (k : ℕ) (h : NoSmallPrincipal (B*A) E k)
    {s : ℕ} (hs : 0<s) (hsk : s≤k) {f : Fin s ↪ J}
    (P : DirectedPath (B*A) E f) (c : Fin s → K)
    (hz : (B.submatrix f id).mulVec ((A.submatrix id f).mulVec c)=0) :
    ∀ r : R, ((A.submatrix id f).mulVec c) r = c ⟨0,hs⟩ * A r (f ⟨0,hs⟩) := by
  rw [Matrix.mulVec_mulVec] at hz
  change ((B*A).submatrix f f).mulVec c=0 at hz
  have hc := (path_gram_kernel (B*A) E k h hsk P c).mp hz
  intro r
  change (∑ i : Fin s, A r (f i)*c i) = c ⟨0,hs⟩ * A r (f ⟨0,hs⟩)
  rw [mul_comm (c ⟨0,hs⟩)]
  apply Finset.sum_eq_single (⟨0,hs⟩ : Fin s)
  · intro j _ hj
    have pos : 0<j.val := by
      by_contra hn
      apply hj
      apply Fin.ext
      change j.val = 0
      omega
    rw [hc j pos,mul_zero]
  · intro hn
    exact False.elim (hn (Finset.mem_univ _))

/-- The same line assertion on the actual finset of E labels, with arbitrary
    coefficient vector indexed by that subtype. -/
theorem path_range_image_line (A : Matrix R J K) (B : Matrix J R K)
    (E : Finset J) (k : ℕ) (h : NoSmallPrincipal (B*A) E k)
    {s : ℕ} (hs : 0<s) (hsk : s≤k) {f : Fin s ↪ J}
    (P : DirectedPath (B*A) E f)
    (c : ↥(Finset.univ.map f) → K)
    (hz : (B.submatrix (Subtype.val : ↥(Finset.univ.map f) → J) id).mulVec
      ((A.submatrix id (Subtype.val : ↥(Finset.univ.map f) → J)).mulVec c)=0) :
    ∃ t : K, ∀ r : R,
      ((A.submatrix id (Subtype.val : ↥(Finset.univ.map f) → J)).mulVec c) r =
        t * A r (f ⟨0,hs⟩) := by
  let e := pathRangeEquiv f
  let w : Fin s → K := c ∘ e
  have eq : (A.submatrix id f).mulVec w =
      (A.submatrix id (Subtype.val : ↥(Finset.univ.map f) → J)).mulVec c := by
    ext r
    change (∑ i : Fin s,A r (f i)*w i)=∑ j : ↥(Finset.univ.map f),A r j.val*c j
    apply Fintype.sum_equiv e
    intro i
    rfl
  have hz' : (B.submatrix f id).mulVec ((A.submatrix id f).mulVec w)=0 := by
    rw [eq]
    ext i
    exact congrFun hz (e i)
  refine ⟨w ⟨0,hs⟩, fun r => ?_⟩
  rw [← eq]
  exact path_gram_image_line A B E k h hs hsk P w hz' r

/-- The first column of the path lies in the kernel of restricted B. -/
theorem path_range_first_kernel (A : Matrix R J K) (B : Matrix J R K)
    (E : Finset J) (k : ℕ) (h : NoSmallPrincipal (B*A) E k)
    {s : ℕ} (hs : 0<s) (hsk : s≤k) {f : Fin s ↪ J}
    (P : DirectedPath (B*A) E f) :
    (B.submatrix (Subtype.val : ↥(Finset.univ.map f) → J) id).mulVec
      (fun r => A r (f ⟨0,hs⟩))=0 := by
  ext i
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp i.property
  change (B*A) i.val (f ⟨0,hs⟩)=0
  rw [← hj]
  exact path_gram_first_annihilated A B E k h hs hsk P j

end
end MixedExchange
#print axioms MixedExchange.path_range_image_line
#print axioms MixedExchange.path_range_first_kernel

