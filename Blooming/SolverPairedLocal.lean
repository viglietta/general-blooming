import SolverPairedMaterial

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddleShell SaddleShell.DividerMotion
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {μ t : Ω → ℝ}
  {A : ∀ x, Plate (μ x) (t x)} {l : ∀ x, (A x).Face}
  {K : ∀ x, Key (l x)} {C : ∀ x, Corners (A x).K (μ x)}

structure LocalData (s : Ω → Word)
    (C : ∀ x, Corners (A x).K (μ x)) (K : ∀ x, Key (l x)) : Prop where
  along : Computes s (fun x => [(K x).along])
  high : Computes s (fun x => [(K x).high])
  swing : Computes s (fun x => [(K x).swinging])
  side : SideData s (fun x => (A x).K (K x).edge)
  left : SideData s (fun x => (A x).K ((C x).left (K x).edge))
  right : SideData s (fun x => (A x).K ((C x).right (K x).edge))

namespace LocalData

theorem pos (h : LocalData s C K) :
    Spatial s (fun x => (K x).pos (C x)) :=
  edge_point (A:=fun x => (A x).K) (i:=fun x => (K x).edge)
    C (fun x => (A x).F.small.1) h.side h.left h.right
    (bit_read h.along) (bit_read h.high)

theorem rear (h : LocalData s C K) :
    Computes s (fun x => [((K x).material (C x)).rear]) := by
  apply (h.swing.choose (Computes.const s [false]) h.high).change
  intro x
  rw [Key.rear_flag]
  cases (K x).swinging <;> rfl

theorem folded (h : LocalData s C K) (ht : Scalar s t) :
    Spatial s (fun x => SaddleShell.placed (t x) ((K x).material (C x)).pos) := by
  simp only [Key.position]
  exact placed_read ht h.pos

theorem open_rim (h : LocalData s C K) (ht : Scalar s t) :
    Spatial s (fun x => ((K x).material (C x)).localAt 0) := by
  simp only [Key.local_open]
  exact if_point h.swing (pose_read ht h.pos h.side) (placed_read ht h.pos)

#print axioms folded
#print axioms open_rim
#print axioms rear
end LocalData
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
