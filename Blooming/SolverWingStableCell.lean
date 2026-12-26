import SolverWingCell
import SolverWingStableMeet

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

namespace Cell
variable (a : Cell w b f i j s t)

variable {g : α → Face} (δ : ∀ k, NearFace (r^47) (f k) (g k))

theorem reserve (I : SingleCut.Instance k) : error (quota I) ≤ 1/24 :=
  (min_le_right _ _).trans (by norm_num)

include δ in
theorem leftNoise :
    NearFace (r^47) ((leftSite S T b.modest i j).posed a.row b.standard.zoom a.m s false (w.L i)) (g a.l) :=
  by rw [a.L]; exact δ a.l

include δ in
theorem rightNoise :
    NearFace (r^47) ((rightSite S T b.modest i j).posed a.col b.standard.zoom a.n t true (w.R j)) (g a.k) :=
  by rw [a.R]; exact δ a.k

include δ in
theorem ordinaryNear :
    Experiment g r (r^44) (error (quota I)) 0 0
      (a.m.loss (X i j r) t) (a.n.loss (Y i j r) s)
      ((X i j r).height t) ((Y i j r).height s) := by
  have z := Station.stableExperiment (reserve I) (opposed (S:=S) (T:=T) (b:=b) (i:=i) (j:=j))
    a.low a.high a.row a.col b.standard b.count b.thin
    (w.ordinaryL i j b) (w.ordinaryR i j b) (a.leftNoise δ) (a.rightNoise δ) a.ne
  rw [mul_zero] at z
  exact z

include δ in
theorem fineNear :
    Experiment g r (unit r) (error (quota I)) (unit r*w.responseL i) (unit r*w.responseR j)
      (a.m.loss (X i j r) t) (a.n.loss (Y i j r) s)
      ((X i j r).height t) ((Y i j r).height s) :=
  Station.stableExperiment (reserve I) (opposed (S:=S) (T:=T) (b:=b) (i:=i) (j:=j))
    a.low a.high a.row a.col b.guard b.count b.thin
    (w.exactL i j b) (w.exactR i j b) (a.leftNoise δ) (a.rightNoise δ) a.ne

include a δ in
theorem logicalNear (u : (X i j r).height t ≤ -1/64) (v : (Y i j r).height s ≤ -1/64) :
    ∃ T : Trial g, LogicTest T :=
  (a.ordinaryNear δ).logic (by unfold error; linarith only [min_le_right (quota I/32) (1/512:ℝ)]) u v

#print axioms logicalNear
end Cell
end TriangleTree.Crossing
