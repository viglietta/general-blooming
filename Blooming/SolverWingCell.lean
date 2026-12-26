import SolverWingConduct
import SolverWingStationsReal
import SolverWingAssembly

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

variable {α : Type} {f : α → Face} {i : A I} {j : B I}
  {w : Assembly I S T} {b : BoardSize I r H} {s t : ℝ}

structure Cell (w : Assembly I S T) (b : BoardSize I r H)
    (f : α → Face) (i : A I) (j : B I) (s t : ℝ) where
  low : |s| ≤ 4
  high : |t| ≤ 4
  row : (Profile.station (paint I r) i j).1.Covers t
  col : (Profile.station (paint I r) i j).2.Covers s
  l : α
  k : α
  ne : l ≠ k
  m : MotionData r H
  n : MotionData r H
  L : (leftSite S T b.modest i j).posed row b.standard.zoom m s false (w.L i) = f l
  R : (rightSite S T b.modest i j).posed col b.standard.zoom n t true (w.R j) = f k

namespace Cell
variable (a : Cell w b f i j s t)
abbrev X (i : A I) (j : B I) (r : ℝ) := (Profile.station (paint I r) i j).1
abbrev Y (i : A I) (j : B I) (r : ℝ) := (Profile.station (paint I r) i j).2

theorem opposed : (leftSite S T b.modest i j).Opposed (rightSite S T b.modest i j) :=
  ⟨rfl,rfl,rfl⟩

theorem ordinary :
    Experiment f r (r^44) (error (quota I)) 0 0
      (a.m.loss (X i j r) t) (a.n.loss (Y i j r) s)
      ((X i j r).height t) ((Y i j r).height s) := by
  have z := Station.experiment (opposed (S:=S) (T:=T) (b:=b) (i:=i) (j:=j))
    a.low a.high a.row a.col b.standard b.count b.thin
    (w.ordinaryL i j b) (w.ordinaryR i j b) a.L a.R a.ne
  rw [mul_zero] at z
  exact z

theorem fine :
    Experiment f r (unit r) (error (quota I)) (unit r*w.responseL i) (unit r*w.responseR j)
      (a.m.loss (X i j r) t) (a.n.loss (Y i j r) s)
      ((X i j r).height t) ((Y i j r).height s) :=
  Station.experiment (opposed (S:=S) (T:=T) (b:=b) (i:=i) (j:=j))
    a.low a.high a.row a.col b.guard b.count b.thin
    (w.exactL i j b) (w.exactR i j b) a.L a.R a.ne

include a in
theorem logical (u : (X i j r).height t ≤ -1/64) (v : (Y i j r).height s ≤ -1/64) :
    ∃ T : Trial f, LogicTest T :=
  a.ordinary.logic (by unfold error; linarith only [min_le_right (quota I/32) (1/512:ℝ)]) u v

#print axioms ordinary
#print axioms fine
end Cell
end TriangleTree.Crossing
