import SolverWingCellTest
import SolverWingStableCell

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

variable {g : α → Face} (δ : ∀ k, NearFace (r^47) (f k) (g k))
include δ
theorem wallNear {e : Edge (links I)}
    (a : Cell w b f ((plan I).l e) ((plan I).r e) s t) :
    ∃ U : Trial g, (actual I S T).Check w.α w.β w.z U e := by
  have g := a.fineNear δ
  have x : X ((plan I).l e) ((plan I).r e) r = Profile.wide (paint I r) := by
    unfold X Profile.station
    rw [show rect (padded I) (selector I) (marked I) _ _ = none from edge_vacant I e]
    rfl
  have y : Y ((plan I).l e) ((plan I).r e) r = Profile.wide (paint I r) := by
    unfold Y Profile.station
    rw [show rect (padded I) (selector I) (marked I) _ _ = none from edge_vacant I e]
    rfl
  rw [x,y] at g
  have h (a : ℝ) : (Profile.wide (paint I r)).height a = paint I r := by
    simp [Profile.height,Profile.wide,Profile.uniform]
  rw [h,h] at g
  have p : 4*error (quota I) ≤ quota I/8 := by
    unfold error
    linarith only [min_le_left (quota I/32) (1/512:ℝ)]
  exact g.check (b.small (w.boundL _)) (b.small (w.boundR _)) (actual I S T)
    w.α w.β w.z e p (w.gap e) b.ratio

variable (a : Cell w b f i j s t) {u d : ℝ}

omit δ in
private theorem looseNear (I : SingleCut.Instance k) : 4*error (quota I) ≤ 1 := by
  unfold error
  linarith only [min_le_right (quota I/32) (1/512:ℝ)]

theorem row_testNear (h : Profile.good (Profile.station (paint I r) i j))
    (hu : 1 ≤ u) (q : a.m.g = u*(d*r^44)) : ∃ U : Trial g, TerminalTest U d := by
  have p := (Profile.station_short (paint I r) i j).1
  have m := a.m.terminal (X i j r) t h.1 p hu q b.pos
  exact (a.ordinaryNear δ).first (looseNear I) a.high hu (h.1 _ a.high).2 (h.2 _ a.low).2 m

theorem col_testNear (h : Profile.good (Profile.station (paint I r) i j))
    (hu : 1 ≤ u) (q : a.n.g = u*(d*r^44)) : ∃ U : Trial g, TerminalTest U d := by
  have p := (Profile.station_short (paint I r) i j).2
  have m := a.n.terminal (Y i j r) s h.2 p hu q b.pos
  exact (a.ordinaryNear δ).second (looseNear I) a.low hu (h.1 _ a.high).2 (h.2 _ a.low).2 m

#print axioms wallNear
#print axioms row_testNear
#print axioms col_testNear
end Cell
end TriangleTree.Crossing
