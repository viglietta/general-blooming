import SolverBookMountAction

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V coords)
open Comparisons Comparisons.Wing Attach Crossing
open TriangleTree.Blade.Joint (Entry Corner Segment Bound)
open scoped Classical
set_option maxHeartbeats 150000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    {ι : Type} {f g : ι → Face} {E G : Entry f}

structure Driven (θ : ℝ) (κ : Key I) (g : ι → Face) (G : Entry f) : Prop where
  start : G.start = ambient S T (Front.dial r (home I)) θ κ
  stop : g G.label = transport (ambient S T (finish S T) Real.pi κ) G.model

variable {S T} {θ : ℝ}

theorem rowPressed (i : A I) (e : Driven S T θ (.inl none) g E)
    (a : Driven S T θ (.inl (some i)) g G)
    (h : Segment E.model G.model (rowAxis S i) (rowOrigin S i)) :
    Bound g E G (rowAxis S i) (rowOrigin S i)
      (Spin.dial (rowAxis S i) (r^27/2) (FreeNet.readL (home I) i)) := by
  have k := a.stop
  rw [rowAction] at k
  refine pressed h e.stop k ?_
  rw [a.start,e.start,rowAction]
  rfl

theorem colPressed (j : B I) (e : Driven S T θ (.inr none) g E)
    (a : Driven S T θ (.inr (some j)) g G)
    (h : Segment E.model G.model (colAxis T j) (colOrigin T j)) :
    Bound g E G (colAxis T j) (colOrigin T j)
      (Spin.dial (colAxis T j) (r^27/2) (FreeNet.readR (home I) j)) := by
  have k := a.stop
  rw [colAction] at k
  refine pressed h e.stop k ?_
  rw [a.start,e.start,colAction]
  rfl

#print axioms rowPressed
#print axioms colPressed
end TriangleTree.Book.Clear
