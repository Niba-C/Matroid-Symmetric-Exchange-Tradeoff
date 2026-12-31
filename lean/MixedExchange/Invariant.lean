import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Span.Basic

open scoped BigOperators Matrix

namespace MixedExchange
variable {K R : Type} [Field K] [Fintype R] [DecidableEq R]

def coordSupport (I : Finset R) : Submodule K (R → K) where
  carrier := {v | ∀ i ∉ I, v i = 0}
  zero_mem' := by intro i hi; rfl
  add_mem' := by
    intro a b ha hb i hi
    change a i + b i = 0
    rw [ha i hi,hb i hi,zero_add]
  smul_mem' := by
    intro c a ha i hi
    change c * a i = 0
    rw [ha i hi,mul_zero]

@[simp] theorem mem_coordSupport (I : Finset R) (v : R → K) :
    v ∈ coordSupport I ↔ ∀ i ∉ I, v i = 0 := Iff.rfl

theorem coordSupport_invariant (C : Matrix R R K) (I : Finset R)
    (h : ∀ i ∉ I, ∀ j ∈ I, C i j = 0) :
    ∀ v ∈ coordSupport I, C.mulVec v ∈ coordSupport I := by
  intro v hv i hi
  rw [Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j ∈ I
  · rw [h i hi j hj,zero_mul]
  · rw [hv j hj,mul_zero]

theorem support_row_dot_zero (b v : R → K) (I : Finset R)
    (hb : ∀ i ∈ I,b i=0) (hv : v∈coordSupport I) : b ⬝ᵥ v=0 := by
  rw [dotProduct]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i∈I
  · rw [hb i hi,zero_mul]
  · rw [hv i hi,mul_zero]

theorem map_eq_of_trivial_kernel (C : Matrix R R K) (W : Submodule K (R → K))
    (hInv : ∀ v ∈ W,C.mulVec v ∈ W)
    (hKer : ∀ v ∈ W,C.mulVec v=0→v=0) :
    W.map C.mulVecLin = W := by
  let F : W →ₗ[K] W :=
    (C.mulVecLin.comp W.subtype).codRestrict W (by intro v; exact hInv v v.2)
  have hFi : Function.Injective F := by
    intro a b hab
    apply Subtype.ext
    have hEq : C.mulVec (a: R→K)=C.mulVec (b:R→K) := congrArg Subtype.val hab
    have hz : C.mulVec ((a : R → K) - (b : R → K)) = 0 := by
      rw [Matrix.mulVec_sub,hEq,sub_self]
    exact sub_eq_zero.mp (hKer _ (W.sub_mem a.2 b.2) hz)
  have hFs : Function.Surjective F := LinearMap.injective_iff_surjective.mp hFi
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact hInv w hw
  · intro hv
    obtain ⟨w,hw⟩ := hFs ⟨v,hv⟩
    exact ⟨(w:R→K),w.2,congrArg Subtype.val hw⟩

theorem exists_preimage_of_map_eq (C : Matrix R R K) (W : Submodule K (R → K))
    (hEq : W.map C.mulVecLin=W) {v : R→K} (hv:v∈W) :
    ∃ w∈W,C.mulVec w=v := by
  have hh : v ∈ W.map C.mulVecLin := hEq.symm ▸ hv
  exact hh

theorem trivial_kernel_of_map_eq (C : Matrix R R K) (W : Submodule K (R → K))
    (hEq : W.map C.mulVecLin = W) :
    ∀ v∈W,C.mulVec v=0→v=0 := by
  have hInv : ∀v∈W,C.mulVec v∈W := by
    intro v hv
    rw [← hEq]
    exact ⟨v,hv,rfl⟩
  let F : W →ₗ[K] W :=
    (C.mulVecLin.comp W.subtype).codRestrict W (by intro v; exact hInv v v.2)
  have hFs : Function.Surjective F := by
    intro v
    obtain ⟨w,hw,he⟩ := exists_preimage_of_map_eq C W hEq v.2
    exact ⟨⟨w,hw⟩,Subtype.ext he⟩
  have hFi : Function.Injective F := LinearMap.injective_iff_surjective.mpr hFs
  intro v hv hz
  have he : F ⟨v,hv⟩ = F 0 := by
    apply Subtype.ext
    change C.mulVec v=C.mulVec 0
    rwa [Matrix.mulVec_zero]
  exact congrArg Subtype.val (hFi he)

theorem map_iSup_eq_of_each {T : Type} (C : Matrix R R K)
    (W : T → Submodule K (R → K))
    (h : ∀t,(W t).map C.mulVecLin=W t) :
    (⨆t,W t).map C.mulVecLin = ⨆t,W t := by
  rw [Submodule.map_iSup]
  simp only [h]

end MixedExchange

#print axioms MixedExchange.map_eq_of_trivial_kernel
#print axioms MixedExchange.trivial_kernel_of_map_eq
#print axioms MixedExchange.map_iSup_eq_of_each

