import MixedExchange.PathGram

open Matrix
namespace MixedExchange
noncomputable section

variable {K J : Type*} [Field K] [Fintype J] [DecidableEq J]

theorem NoSmallPrincipal.diag_zero {G : Matrix J J K} {E : Finset J} {k : ℕ}
    (h : NoSmallPrincipal G E k) (hk : 1 ≤ k) {e : J} (he : e ∈ E) :
    G e e = 0 := by
  by_contra hn
  apply no_short_closed_walk G E k h (n := 1) (by decide) hk
  exact ⟨by decide,fun _ => e,fun _ => he,fun _ => hn⟩

theorem noSmallPrincipal_diag_zero (G : Matrix J J K) (E : Finset J) (k : ℕ)
    (h : NoSmallPrincipal G E k) (hk : 1≤k) (x : J) (hx : x∈E) : G x x=0 :=
  h.diag_zero hk hx

def singletonPath (e : J) : Fin 1 ↪ J where
  toFun := fun _ => e
  inj' := fun _ _ _ => Subsingleton.elim _ _

@[simp] theorem singletonPath_apply (e : J) (i : Fin 1) :
    singletonPath e i=e := rfl

theorem singletonPath_directed (G : Matrix J J K) (E : Finset J)
    (e : J) (he : e ∈ E) : DirectedPath G E (singletonPath e) := by
  constructor
  · intro i
    exact he
  · intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    omega

@[simp] theorem singletonPath_range (e : J) :
    Finset.univ.map (singletonPath e) = {e} := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hx
    exact Finset.mem_singleton.mpr hi.symm
  · intro hx
    exact Finset.mem_map.mpr ⟨0,Finset.mem_univ _,(Finset.mem_singleton.mp hx).symm⟩

theorem path_range_subset {G : Matrix J J K} {E : Finset J}
    {s : ℕ} {f : Fin s ↪ J} (P : DirectedPath G E f) :
    Finset.univ.map f ⊆ E := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
  exact P.mem i

@[simp] theorem path_range_card {s : ℕ} (f : Fin s ↪ J) :
    (Finset.univ.map f).card=s := by simp

end
end MixedExchange
#print axioms MixedExchange.NoSmallPrincipal.diag_zero

