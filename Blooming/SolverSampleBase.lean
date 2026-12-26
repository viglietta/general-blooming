import SolverSampleLine
import SolverSampleFence

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve
open Book.Attach Balance.Zigzag
namespace Deck

variable {m : ℕ} (C : Chart m) {p a b : Pt} {s : Set Pt}

def base : Set Pt := {coords C.apex,coords C.pivot}

theorem endpoint (u : p ∈ ({a,b} : Set Pt))
    (v : p ∈ convexHull ℝ (s ∩ {a,b})) : p ∈ s := by
  by_contra ne
  have aux {x y : Pt} (eq : p = x) (w : p ∈ convexHull ℝ (s ∩ {x,y})) : False := by
    have sub : s ∩ {x,y} ⊆ ({y} : Set Pt) := by
      rintro z ⟨l,g|g⟩
      · exact (ne ((g.trans eq.symm) ▸ l)).elim
      exact g
    have i := convexHull_mono sub w
    rw [convexHull_singleton,Set.mem_singleton_iff] at i
    have e : s ∩ {x,y} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro z h
      have e : z = p := (show z = y from sub h).trans i.symm
      exact ne (e ▸ h.1)
    rw [e,convexHull_empty] at w
    exact w
  rcases u with l|l
  · exact aux l v
  rw [Set.pair_comm] at v
  exact aux l v

theorem linear : LinearTest (C.test C.pivot) := by
  intro x y e p q
  let A := C.apex
  let B := C.pivot
  have h := congrArg (· * (C.side.Y A*C.side.base B.z-C.side.Y B*C.side.base A.z)) e
  cases t : C.side <;> rw [t] at h <;>
    simp only [Chart.test,area,t,Side.Y,Side.base,SaddleKin.point,A,B,Prod.fst_add,
      Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h ⊢ <;> linarith only [h]

theorem apex_only {i : Fin m} (v : p ∈ convexHull ℝ (vertices (C.chain.face i.succ)))
    (b : p ∈ convexHull ℝ (base C)) : p = coords C.apex := by
  have w : C.test C.pivot (coords C.apex) = 0 := by
    change area _ C.apex C.pivot C.apex = 0
    simp [area]
  have h := nonneg (negative (linear C)) (s:=base C) (by
    rintro z (rfl|e)
    · exact neg_nonneg.mpr w.le
    rw [show z = coords C.pivot from e]
    exact neg_nonneg.mpr (C.diagonal _).le) b
  have k := constrained (linear C) (s:=vertices (C.chain.face i.succ)) (t:={coords C.apex}) (by
    rw [C.chain.pair]
    rintro z (rfl|rfl|e)
    · exact ⟨w.ge,fun _ => rfl⟩
    · exact ⟨(C.root i.castSucc).le,fun e => ((C.root i.castSucc).ne' e).elim⟩
    rw [show z = coords (C.sample i.succ) from e]
    exact ⟨(C.root i.succ).le,fun e => ((C.root i.succ).ne' e).elim⟩) v
  have z := k.2 (le_antisymm (neg_nonneg.mp h) k.1)
  have u : p ∈ convexHull ℝ ({coords C.apex} : Set Pt) := convexHull_mono Set.inter_subset_right z
  simpa only [convexHull_singleton,Set.mem_singleton_iff] using u

theorem refine_face (j : Fin (m+1)) (v : p ∈ convexHull ℝ (vertices (C.chain.face j)))
    (b : p ∈ convexHull ℝ (s ∩ base C)) :
    p ∈ convexHull ℝ (s ∩ vertices (C.chain.face j)) := by
  induction j using Fin.cases with
  | zero =>
    have sub : base C ⊆ vertices (C.triangle 0) := by
      rw [Chart.triangle,C.before_zero]
      rintro _ (rfl|e)
      · exact .inl rfl
      exact .inr (.inl e)
    have k : s ∩ base C ⊆ s ∩ vertices (C.triangle 0) := fun _ h => ⟨h.1,sub h.2⟩
    exact convexHull_mono k b
  | succ i =>
    have w := apex_only C v (convexHull_mono Set.inter_subset_right b)
    have u : p ∈ base C := .inl w
    exact subset_convexHull ℝ _ ⟨endpoint u b,.inl w⟩

#print axioms refine_face

end Deck
end TriangleTree.FanSample
