import SolverWingLimits
import SolverWingAnchors
import SolverWingAxis
import SolverWingRadii
import SolverWingSeparated

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Pattern Comparisons.Wing
open Book.Attach Balance.Zigzag
open SaddleShell (Placement)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} {I : SingleCut.Instance k} {r H : ℝ}
  {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}

open Blade.Joint.Error (Close)
open SaddleKin (V Side coords)
open FanSample.Junction (track)
namespace Budget
variable {n : ℕ} {E : Type} [Fintype E] {d : Side}

theorem long {i j : ℕ} {C : Balance.Chain n} (h : Separated r C)
    (s : SaddleMount.Pair.Small r) (d : Side) (a : i < j) (b : j ≤ n) :
    1 ≤ Book.Spine.sq (coords (vertex C d r i) - coords (vertex C d r j)) := by
  apply spread d
  rw [vertex,vertex,transverse,transverse]
  exact separation C h s a b

theorem support (G : Incidence E n) (S : Space r n) (d : Side)
    (gap : Separated r (track G S d)) (j : Cut n)
    (p : Close (coords (vertex (track G S d) d r (start j))) (radius r)) :
    let C := track G S d
    Axis r (supportAxis C d r j).d (supportAxis C d r j).o
      (coords (vertex C d r (start j))) (coords (vertex C d r (stop j))) := by
  obtain ⟨l,u,v⟩ := order j
  obtain ⟨s,t,_,a,b⟩ := Strip.chord (track G S d) d S.pos j
  refine ⟨?_,pivot G S d j,p,⟨s,t,a,b⟩,long gap S.toSmall d (l.trans u) v⟩
  rw [support_one]
  exact zero_lt_one

theorem row_support (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (a : BoardSize I r H) (q : Cut (Fintype.card (A I))) :
    let C := leftChain (K:=I) S
    Axis r (supportAxis C .left r q).d (supportAxis C .left r q).o
      (coords (vertex C .left r (start q))) (coords (vertex C .left r (stop q))) :=
  support (rows I) S .left (row_mass S a) q
    (left_end (S:=S) (T:=T) ((order q).1.le.trans ((order q).2.1.le.trans (order q).2.2)))

theorem col_support (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (a : BoardSize I r H) (q : Cut (Fintype.card (B I))) :
    let C := rightChain (K:=I) T
    Axis r (supportAxis C .right r q).d (supportAxis C .right r q).o
      (coords (vertex C .right r (start q))) (coords (vertex C .right r (stop q))) :=
  support (cols I) T .right (col_mass T a) q
    (right_end (S:=S) (T:=T) ((order q).1.le.trans ((order q).2.1.le.trans (order q).2.2)))

#print axioms row_support
#print axioms col_support
end Budget
end TriangleTree.Crossing
