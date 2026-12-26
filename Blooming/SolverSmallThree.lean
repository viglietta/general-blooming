import SolverSmallVolume

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
variable {X : Type} {s : X → Word} {f : X → ℝ}

open SaddleShell (Point)
open SaddleKin (point)
open Deform
set_option synthInstance.maxSize 512

namespace Spatial
variable {p q : X → Point} {t : X → ℝ}
theorem diff (h : Spatial s p) (k : Spatial s q) :
    Spatial s (fun x => p x - q x) := h.minus k
theorem sum (h : Spatial s p) (k : Spatial s q) :
    Spatial s (fun x => p x + q x) := h.plus k
theorem mul (h : Spatial s p) (a : Scalar s t) :
    Spatial s (fun x => t x • p x) := h.scale a
theorem pull {Y : Type} {r : Y → Word} (h : Spatial s p) (v : Y → X)
    (a : FiniteDrawing.Compile.Serial.Computes r (fun y => s (v y))) :
    Spatial r (fun y => p (v y)) := ⟨h.fst.lift v a,h.snd.lift v a,h.thd.lift v a⟩
end Spatial

structure Three (s : X → Word) (p : X → Vectors) : Prop where
  a : Spatial s (fun x => (p x).a)
  b : Spatial s (fun x => (p x).b)
  c : Spatial s (fun x => (p x).c)

theorem Three.cost {u v : X → Vectors} (h : Three s u) (k : Three s v) :
    Scalar s (fun x => (u x).cost (v x)) :=
  cubic_read (volume_read h.a h.b h.c)
    (((volume_read k.a h.b h.c).add (volume_read h.a k.b h.c)).add (volume_read h.a h.b k.c))
    (((volume_read h.a k.b k.c).add (volume_read k.a h.b k.c)).add (volume_read k.a k.b h.c))
    (volume_read k.a k.b k.c)

#print axioms Three.cost

end TriangleTree.SmallTest
