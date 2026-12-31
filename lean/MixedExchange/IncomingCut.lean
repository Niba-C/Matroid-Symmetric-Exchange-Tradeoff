import MixedExchange.Core
import MixedExchange.Invariant

open scoped BigOperators Matrix

namespace MixedExchange
variable {K R J R' : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J] [Fintype R'] [DecidableEq R']

theorem aggregate_mulVec_sum (A : Matrix R J K) (B : Matrix J R K)
    (E : Finset J) (v : R→K) :
    (aggregate A B E).mulVec v =
      ∑ f ∈ E, (B f ⬝ᵥ v) • (fun i => A i f) := by
  ext i
  simp only [Matrix.mulVec,dotProduct,aggregate_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f hf
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem dot_mulVec_row (B : Matrix J R K) (N : Matrix R R' K)
    (f : J) (v : R'→K) :
    (B*N) f ⬝ᵥ v = B f ⬝ᵥ N.mulVec v := by
  rw [Matrix.mul_apply_eq_vecMul,Matrix.dotProduct_mulVec]

/-- The incoming labels cannot all have obstruction cuts. The two
hypotheses involving the line spanned by a are supplied by a contracted
Gram path. -/
theorem incoming_cut_contradiction
    (A : Matrix R J K) (B : Matrix J R K) (E : Finset J) (a : R→K)
    (P : Matrix R' R K) (N : Matrix R R' K)
    (ha : a≠0) (hAgg : aggregate A B E=1)
    (hN : Function.Injective N.mulVec)
    (ha0 : P.mulVec a=0)
    (hKer : ∀ v:R'→K,(P*N).mulVec v=0→∃ c:K,N.mulVec v=c • a)
    (hTrace : ∀ f∈E, B f ⬝ᵥ (fun i=>A i f)=0)
    (hDiff : ∀ f∈E, (fun i=>A i f)≠0 → B f ⬝ᵥ a≠0 →
      ∀ w:R'→K, P.mulVec (N.mulVec w)=P.mulVec (fun i=>A i f) →
        ∃ c:K,(fun i=>A i f)=N.mulVec w+c • a)
    (hCut : ∀ f∈E, (fun i=>A i f)≠0 → B f ⬝ᵥ a≠0 →
      ∃ I : Finset R',
        (∀ i∉I,∀ j∈I,(P*N) i j=0) ∧
        (∀ i∉I,(P*A) i f=0) ∧ (∀ i∈I,(B*N) f i=0)) : False := by
  classical
  let F : Finset J := E.filter (fun f => (fun i=>A i f)≠0 ∧ B f ⬝ᵥ a≠0)
  have hf (f : ↥F) : f.val∈E ∧ (fun i=>A i f.val)≠0 ∧ B f.val ⬝ᵥ a≠0 :=
    Finset.mem_filter.mp f.property
  have hCuts : ∀ f : ↥F, ∃ I : Finset R',
      (∀ i∉I,∀ j∈I,(P*N) i j=0) ∧
      (∀ i∉I,(P*A) i f.val=0) ∧ (∀ i∈I,(B*N) f.val i=0) := by
    intro f
    exact hCut f.val (hf f).1 (hf f).2.1 (hf f).2.2
  choose I hInv hCol hRow using hCuts
  let C := P*N
  let W (f:↥F) : Submodule K (R'→K) := coordSupport (I f)
  have hMap (f:↥F) : (W f).map C.mulVecLin = W f := by
    apply map_eq_of_trivial_kernel
    · exact coordSupport_invariant C (I f) (hInv f)
    · intro v hv hz
      obtain ⟨c,hc⟩ := hKer v hz
      have hb := support_row_dot_zero ((B*N) f.val) v (I f) (hRow f) hv
      rw [dot_mulVec_row,hc,dotProduct_smul,smul_eq_mul] at hb
      have hc0 : c=0 := (mul_eq_zero.mp hb).resolve_right (hf f).2.2
      apply hN
      rw [hc,hc0,zero_smul,Matrix.mulVec_zero]
  have hLift (f:↥F) : ∃ w∈W f,N.mulVec w=(fun i=>A i f.val) := by
    have hAcol : (fun i=>(P*A) i f.val) ∈ W f := hCol f
    obtain ⟨w,hw,he⟩ := exists_preimage_of_map_eq C (W f) (hMap f) hAcol
    have hPQ : P.mulVec (N.mulVec w)=P.mulVec (fun i=>A i f.val) := by
      rw [Matrix.mulVec_mulVec]
      exact he
    obtain ⟨c,hc⟩ := hDiff f.val (hf f).1 (hf f).2.1 (hf f).2.2 w hPQ
    have hb := support_row_dot_zero ((B*N) f.val) w (I f) (hRow f) hw
    rw [dot_mulVec_row] at hb
    have ht := hTrace f.val (hf f).1
    rw [hc,dotProduct_add,hb,dotProduct_smul,smul_eq_mul,zero_add] at ht
    have hc0 : c=0 := (mul_eq_zero.mp ht).resolve_right (hf f).2.2
    rw [hc0,zero_smul,add_zero] at hc
    exact ⟨w,hw,hc.symm⟩
  let Wsum : Submodule K (R'→K) := ⨆ f:↥F,W f
  have hMapSum : Wsum.map C.mulVecLin = Wsum := map_iSup_eq_of_each C W hMap
  have hContrib : ∀ f∈E,(B f ⬝ᵥ a) • (fun i=>A i f) ∈ Wsum.map N.mulVecLin := by
    intro f hfE
    by_cases hA : (fun i=>A i f)=0
    · simp [hA]
    by_cases hB : B f ⬝ᵥ a=0
    · simp [hB]
    let t : ↥F := ⟨f,Finset.mem_filter.mpr ⟨hfE,hA,hB⟩⟩
    obtain ⟨w,hw,he⟩ := hLift t
    apply Submodule.smul_mem
    have hw' : w∈Wsum := Submodule.mem_iSup_of_mem t hw
    exact ⟨w,hw',he⟩
  have ha_sum : a = ∑ f∈E,(B f ⬝ᵥ a) • (fun i=>A i f) := by
    rw [← aggregate_mulVec_sum,hAgg,Matrix.one_mulVec]
  have ha_mem : a∈Wsum.map N.mulVecLin := by
    rw [ha_sum]
    exact Submodule.sum_mem _ (fun f hf=>hContrib f hf)
  obtain ⟨w,hw,he⟩ := ha_mem
  have hCw : C.mulVec w=0 := by
    change (P*N).mulVec w=0
    rw [← Matrix.mulVec_mulVec]
    change N.mulVec w=a at he
    rw [he]
    exact ha0
  have hw0 : w=0 := trivial_kernel_of_map_eq C Wsum hMapSum w hw hCw
  apply ha
  rw [hw0] at he
  change N.mulVec (0 : R'→K)=a at he
  rw [Matrix.mulVec_zero] at he
  exact he.symm

end MixedExchange

#print axioms MixedExchange.incoming_cut_contradiction

