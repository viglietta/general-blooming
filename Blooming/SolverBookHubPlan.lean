import SolverBookCenter
import SolverBookAxes
import SolverBookLaunch
import SolverFanJointHubPlan

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V coords)
open Comparisons Comparisons.Wing Attach Crossing
open TriangleTree.Blade.Joint (Entry)
open scoped Classical
set_option maxHeartbeats 165000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r t l u : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {ι : Type} {f g : ι → Face} {E G : Entry f}

def hubPlan (pos : 0 < t) (sm : t ≤ r^140) (order : l < u)
    (d : G.label ≠ E.label)
    (a : G.model = coverL I S T l u) (b : E.model = coverR I S T l u)
    (e : G.start = ambient S T (Front.dial r (home I)) (first S T t) (.inl none))
    (k : E.start = ambient S T (Front.dial r (home I)) (first S T t) (.inr none))
    (h : g G.label = transport (ambient S T (finish S T) Real.pi (.inl none)) G.model)
    (j : g E.label = transport (ambient S T (finish S T) Real.pi (.inr none)) E.model) :
    HubPlan I S T g E G l u := by
  have y := binding I S T
  have z := chart_ok y pos sm
  have c := normalized y z.2.2.1 (Real.sin_pos_of_pos_of_lt_pi z.1
    (z.2.1.trans_lt (half_lt_self Real.pi_pos)))
  refine ⟨a,b,d,spin (first S T t),spin_valid y _,?_,c.1.le,c.2.le,order,?_,?_,?_⟩
  · change 0 ≤ 1-(1-Real.cos (first S T t))
    rw [sub_sub_cancel]
    exact z.2.2.1.2
  · rw [j,h,a,b]
    exact (spine_hinge S T (finish S T) Real.pi l).symm
  · rw [j,h,a,b]
    exact (spine_hinge S T (finish S T) Real.pi u).symm
  intro q
  rw [e,k]
  rfl

#print axioms hubPlan
end TriangleTree.Book.Clear
