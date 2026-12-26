import SolverBookHingeRoom
import SolverSampleShellWorld
import SolverSampleShellAlong
import SolverSampleShellScale

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}
open Growth Growth.Cover Output Set

set_option synthInstance.maxHeartbeats 100000

namespace Landing

def frame (H : Side) : Placement where
  f P := (line H P,P.2.2,Joint.along H P)
  cont := by unfold line SaddleShell.excess Joint.along; fun_prop
  rigid P Q := by
    rw [Joint.metric H P Q]
    simp only [sqDist]
    ring
  affine P Q w := by ext <;> simp [mix3,line,SaddleShell.excess,Joint.along] <;> ring

variable {n : ℕ} {C : Profile n μ} {R t S : ℝ} {P Q : Point}
    {i j : Fin (n+1)}

theorem side (p : 0 < t) (e : (C.K i).shift = S) (a : RimAt C.K i P) :
    Dock.last S t ((frame (C.K i)).f (SaddleShell.placed t P)) 2 =
      (frame (C.K i)).f (SaddleShell.pose (C.K i) t 0 P) := by
  have x : ((frame (C.K i)).f (SaddleShell.placed t P)).1 = P.2.2 * S := by
    change line (C.K i) P = _
    rw [a.own,e,mul_comm]
  have y : ((frame (C.K i)).f (SaddleShell.placed t P)).2.1 = P.2.2 * t := rfl

  rw [Dock.strip p a.1.1 x y,(bridge_ends S t _ 0).2.2.2]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change P.2.2*spanLen S t = line (C.K i) _
    rw [a.gain_line,e,Gauge.gain_end]
    ring
  · simp [frame,SaddleShell.pose]
  simp only [frame,Joint.along,SaddleShell.placed,SaddleShell.pose,push]
  ring

def anchored (C : Profile n μ) (i : Fin (n+1)) (Q : Point) :=
  ∃ P, RimAt C.K i P ∧ Q = (frame (C.K i)).f (SaddleShell.placed (thickness μ) P)

def loose (C : Profile n μ) (i : Fin (n+1)) (Q : Point) :=
  ∃ j P, i ≠ j ∧ (C.K j).shift = μ^10 ∧ RimAt C.K j P ∧
    Q = (frame (C.K i)).f (SaddleShell.pose (C.K j) (thickness μ) 0 P)

theorem usable (p : μ ∈ Ioo (0:ℝ) (1/100)) (e : (C.K i).shift = μ^10)
    (a : RimAt C.K i P) : Part C.K none μ P (some (false,i)) := by
  exact ⟨a,Proper.active (e.trans (show μ^10 = sign false * μ^10 from
    (one_mul _).symm)) (nominal p false),by simp⟩

theorem separate (h : Gauge.Sized C R) (e : (C.K i).shift = μ^10)
    (a : RimAt C.K i P) (b : loose C i Q) :
    Gauge.force μ R * P.2.2 ≤
      dist (Dock.last (μ^10) (thickness μ) ((frame (C.K i)).f (SaddleShell.placed (thickness μ) P)) 2) Q := by
  obtain ⟨j,Y,d,l,m,rfl⟩ := b
  rw [side (Gauge.thick C.F.small).1 e a]
  have r := Gauge.local_force h (usable C.F.small e a) (usable C.F.small l m)
    (show some (false,i) ≠ some (false,j) from fun w => d (congrArg Prod.snd (Option.some.inj w)))
    (show (0:ℝ) ∈ Ico (0:ℝ) 1 from ⟨le_rfl,zero_lt_one⟩)
  change 2*Gauge.force μ R * P.2.2 * (1-0) ≤ dist
    (SaddleShell.pose (C.K i) (thickness μ) 0 P) (SaddleShell.pose (C.K j) (thickness μ) 0 Y) at r
  linarith only [r,closer (frame (C.K i)) (SaddleShell.pose (C.K i) (thickness μ) 0 P)
    (SaddleShell.pose (C.K j) (thickness μ) 0 Y)]

#print axioms separate
end Landing
end TriangleTree.Book.Jacket
