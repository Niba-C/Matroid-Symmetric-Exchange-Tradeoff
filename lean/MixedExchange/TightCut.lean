
import MixedExchange.Core
import SerialFour.NormalizedSeparation

open scoped BigOperators Matrix

namespace MixedExchange
open MatroidGap

noncomputable section
variable {K R J : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

/-- Exact donor-coordinate obstruction. No rank or characteristic restriction. -/
structure CutWitness (A : Matrix R J K) (B : Matrix J R K)
    (D : Finset J) (e : J) where
  I : Finset R
  preserve : ∀ d ∈ D, (∀ i ∉ I, A i d = 0) ∨ (∀ i ∈ I, B d i = 0)
  externalCol : ∀ i ∉ I, A i e = 0
  externalRow : ∀ i ∈ I, B e i = 0

def OtherDonors (D : Finset J) (f : R ↪ J) :=
  {j : J // j ∈ D ∧ j ∉ Set.range f}

instance otherDonorsFinite (D : Finset J) (f : R ↪ J) :
    Fintype (OtherDonors D f) := by
  classical
  unfold OtherDonors
  infer_instance

instance otherDonorsDecEq (D : Finset J) (f : R ↪ J) :
    DecidableEq (OtherDonors D f) := by
  classical
  unfold OtherDonors
  infer_instance

def splitDonorEmbedding (D : Finset J) (f : R ↪ J)
    (hf : ∀ i, f i ∈ D) (e : J) (he : e ∉ D) :
    ((R ⊕ OtherDonors D f) ⊕ Unit) ↪ J :=
  ⟨Sum.elim (Sum.elim f Subtype.val) (fun _ => e), by
    intro a b h
    rcases a with (a|a)|a <;> rcases b with (b|b)|b
    · exact congrArg (fun i : R => Sum.inl (Sum.inl i)) (f.injective h)
    · exact False.elim (b.property.2 ⟨a,h⟩)
    · change f a = e at h
      exact False.elim (he (h ▸ hf a))
    · exact False.elim (a.property.2 ⟨b,h.symm⟩)
    · exact congrArg (fun i : OtherDonors D f => Sum.inl (Sum.inr i)) (Subtype.ext h)
    · change a.val = e at h
      exact False.elim (he (h ▸ a.property.1))
    · change e = f b at h
      exact False.elim (he (h.symm ▸ hf b))
    · change e = b.val at h
      exact False.elim (he (h.symm ▸ b.property.1))
    · exact congrArg Sum.inr (Subsingleton.elim a b)⟩

/-- Lift the certified normalized augmenting-path separator from a split
reference chart to arbitrary donor subsets of the actual label type. -/
theorem normalized_tight_cut (A : Matrix R J K) (B : Matrix J R K)
    (D : Finset J) (e : J) (f : R ↪ J)
    (hf : ∀ i, f i ∈ D)
    (hA : A.submatrix id f = 1) (hB : B.submatrix f id = 1)
    (he : e ∉ D)
    (hNo : ∀ T ⊆ insert e D, e ∈ T → ¬ Paired A B T) :
    Nonempty (CutWitness A B D e) := by
  classical
  let N := OtherDonors D f
  let q := splitDonorEmbedding D f hf e he
  let A₀ : Matrix R N K := A.submatrix id Subtype.val
  let B₀ : Matrix N R K := B.submatrix Subtype.val id
  let U : Matrix R Unit K := A.submatrix id (fun _ => e)
  let V : Matrix Unit R K := B.submatrix (fun _ => e) id
  have hFA : fullA A₀ U = A.submatrix id q := by
    ext i d
    rcases d with (r|n)|u
    · rw [fullA_basis]
      exact (congrArg (fun M : Matrix R R K => M i r) hA).symm
    · rfl
    · rfl
  have hFB : fullB B₀ V = B.submatrix q id := by
    ext d i
    rcases d with (r|n)|u
    · rw [fullB_basis]
      exact (congrArg (fun M : Matrix R R K => M r i) hB).symm
    · rfl
    · rfl
  have hqmem : ∀ d : ((R ⊕ N) ⊕ Unit), q d ∈ insert e D := by
    intro d
    rcases d with (r|n)|u
    · exact Finset.mem_insert_of_mem (hf r)
    · exact Finset.mem_insert_of_mem n.property.1
    · exact Finset.mem_insert_self _ _
  have hn : ∀ g : R ↪ ((R ⊕ N) ⊕ Unit), SerialFour.UsesExternal () g →
      ¬ CommonBasis A₀ B₀ U V g := by
    intro g hg hp
    let k := g.trans q
    let T := Finset.univ.map k
    have ht : T ⊆ insert e D := by
      intro j hj
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hj
      rw [←hi]
      exact hqmem (g i)
    have het : e ∈ T := by
      obtain ⟨i,hi,_⟩ := hg
      apply Finset.mem_map.mpr
      refine ⟨i,Finset.mem_univ _,?_⟩
      change q (g i) = e
      rw [hi]
      rfl
    apply hNo T ht het
    obtain ⟨hpa,hpb⟩ := hp
    rw [hFA] at hpa
    rw [hFB] at hpb
    exact ⟨k,rfl,hpa,hpb⟩
  obtain ⟨I,S,_,hc,hr,hU,hV⟩ :=
    SerialFour.normalized_separation A₀ B₀ U V () hn
  have hreal : ∀ d ∈ D, ∃ z : R ⊕ N, q (Sum.inl z) = d := by
    intro d hd
    by_cases hh : d ∈ Set.range f
    · obtain ⟨r,hr⟩ := hh
      exact ⟨Sum.inl r,hr⟩
    · exact ⟨Sum.inr ⟨d,hd,hh⟩,rfl⟩
  refine ⟨{
    I := Finset.univ \ I
    preserve := ?_
    externalCol := ?_
    externalRow := ?_ }⟩
  · intro d hd
    obtain ⟨z,hz⟩ := hreal d hd
    by_cases hs : z ∈ S
    · left
      intro i hi
      have hii : i ∈ I := by simpa using hi
      have hh := hc z hs i hii
      rw [hFA] at hh
      change A i (q (Sum.inl z)) = 0 at hh
      simpa only [hz] using hh
    · right
      intro i hi
      have hii : i ∉ I := (Finset.mem_sdiff.mp hi).2
      have hh := hr z hs i hii
      rw [hFB] at hh
      change B (q (Sum.inl z)) i = 0 at hh
      simpa only [hz] using hh
  · intro i hi
    exact hU i (by simpa using hi)
  · intro i hi
    exact hV i (Finset.mem_sdiff.mp hi).2

/-- Coordinate invariance of every partial aggregate of the donor labels. -/
theorem cut_aggregate_zero {A : Matrix R J K} {B : Matrix J R K}
    {D : Finset J} {e : J} (W : CutWitness A B D e)
    (S : Finset J) (hS : S ⊆ D) {i j : R}
    (hi : i ∉ W.I) (hj : j ∈ W.I) :
    aggregate A B S i j = 0 := by
  rw [aggregate_apply]
  apply Finset.sum_eq_zero
  intro d hd
  rcases W.preserve d (hS hd) with h | h
  · rw [h i hi,zero_mul]
  · rw [h j hj,mul_zero]

#print axioms normalized_tight_cut
#print axioms cut_aggregate_zero

end
end MixedExchange

