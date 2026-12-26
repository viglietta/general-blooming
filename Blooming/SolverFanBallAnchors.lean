import SolverFanBallFront
import SolverFanBallMarks
import SolverFanBallSelected
import SolverFanShiftBook

noncomputable section
namespace TriangleTree.Book.Jacket.Grid
open SaddleShell
open SaddleKin (V coords)
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FanSample Attach Comparisons Comparisons.Wing
open FanSample.Clip (Interval)
open Clear.Order.Layout (corner upper)
open scoped Classical
set_option maxHeartbeats 255000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {r δ : ℝ}

namespace Source
variable (X : Source I r δ)

open Growth Growth.Cover Casing Output
open TriangleTree.Blade.Joint (Corner)
open Clear.Order.Layout (Tile)
open Front (dial)
open FanSample.Deck (vertices)
open Crossing (transport)
open Set
variable {μ : ℝ} (f : X.model.Fits μ) (a : (X.model.wrap f).Closed)

open CutBook (hubL hubR)
open Deform (Gap)

theorem all_sites (I : SingleCut.Instance k) (s : Site I) :
    ∃ t, s ∈ patches I t := by
  rcases s with ⟨b,x⟩
  obtain ⟨i,c,rfl⟩ := (halfframe I).uses x
  cases b
  · exact ⟨Rim.top i,c,rfl⟩
  exact ⟨Rim.bottom i,c,rfl⟩

theorem distinct_sites {d : ℝ} {p : Site I → Point} (pos : 0 < d)
    (g : Gap (complex I) p d) : Function.Injective p := by
  intro i j h
  obtain ⟨x,u⟩ := all_sites I i
  obtain ⟨y,v⟩ := all_sites I j
  exact g.vertex pos (mem_range_self x) (mem_range_self y) u v h

include a

theorem front_axis :
    (X.model.wrap f).position (axisHi I) = (X.front (hubR I)).hi ∧
    (X.model.wrap f).position (axisLo I) = (X.front (hubR I)).lo ∧
    (X.model.wrap f).position (eastApex I) = (X.front (hubR I)).apex ∧
    (X.model.wrap f).position (westApex I) = (X.front (hubL I)).apex := by
  have u := X.file.rightName X.S X.T X.w (Clear.Order.Layout.spine .right _)
  have v := X.file.leftName X.S X.T X.w (Clear.Order.Layout.spine .left _)
  simp only [front,CutBook.placed,hubR,hubL,u.1,u.2,v.1,v.2]
  exact ⟨X.right_point f a ⟨2*Fintype.card (B I),by omega⟩,
    X.right_point f a ⟨2*Fintype.card (B I)+1,by omega⟩,
    X.right_point f a 0,X.left_point f 0⟩

theorem calibrated {d : ℝ} (pos : 0 < d) (g : Gap (complex I) (X.model.wrap f).position d) :
    ∃ H : Calibration I X.front (X.model.wrap f).position,
      H.address (hubR I) .hi = axisHi I ∧ H.address (hubR I) .lo = axisLo I ∧
      H.address (hubR I) .apex = eastApex I ∧ H.address (hubL I) .apex = westApex I := by
  obtain ⟨H⟩ := calibrate I g pos (X.front_labels f a)
  obtain ⟨u,v,w,y⟩ := X.front_axis f a
  have m (i : Tag I) (c : Corner) (x : Site I)
      (h : (X.model.wrap f).position x = c.get (X.front i)) : H.address i c = x :=
    distinct_sites pos g ((h.trans (H.before i c)).symm)
  exact ⟨H,m _ .hi _ u,m _ .lo _ v,m _ .apex _ w,m _ .apex _ y⟩

#print axioms calibrated
end Source
end TriangleTree.Book.Jacket.Grid
