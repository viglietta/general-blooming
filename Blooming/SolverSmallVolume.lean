import SolverSmallMarks
import SolverShellShiftVector

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
variable {X : Type} {s : X → Word} {f : X → ℝ}

open SaddleShell (Point volume)
open SaddleKin (point)
open Deform
set_option synthInstance.maxSize 512
abbrev Spatial (s : X → Word) (p : X → Point) := VectorData s (fun x => point (p x))

variable {p q r : X → Point} {a b c d : X → ℝ}

theorem inv_read (e : Scalar s a) : Scalar s (fun x => (a x)⁻¹) :=
  ((Scalar.one s).div e).change (fun _ => one_div _)

theorem min_read (u : Scalar s a) (v : Scalar s b) : Scalar s (fun x => min (a x) (b x)) := by
  apply (((u.add v).sub (absolute (u.sub v))).div (Scalar.numeral s 2)).change
  intro x
  rcases le_total (a x) (b x) with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
  ring

theorem size_read (x : Scalar s a) (y : Scalar s b) (z : Scalar s c) (w : Scalar s d) :
    Scalar s (fun i => Cubic.size (a i) (b i) (c i) (d i)) :=
  (((absolute x).add (absolute y)).add (absolute z)).add (absolute w)

theorem cubic_read (x : Scalar s a) (y : Scalar s b) (z : Scalar s c) (w : Scalar s d) :
    Scalar s (fun i => Cubic.cost (a i) (b i) (c i) (d i)) :=
  (Scalar.one s).add ((size_read x y z w).mul
    (size_read (inv_read x) (inv_read y) (inv_read z) (inv_read w)))

theorem volume_read (x : Spatial s p) (y : Spatial s q) (z : Spatial s r) :
    Scalar s (fun i => volume (p i) (q i) (r i)) :=
  ((x.fst.mul ((y.snd.mul z.thd).sub (y.thd.mul z.snd))).sub
    (x.snd.mul ((y.fst.mul z.thd).sub (y.thd.mul z.fst)))).add
      (x.thd.mul ((y.fst.mul z.snd).sub (y.snd.mul z.fst)))

theorem travel_read (x : Spatial s p) (y : Spatial s q) :
    Scalar s (fun i => travel (p i) (q i)) :=
  ((absolute (y.fst.sub x.fst)).add (absolute (y.snd.sub x.snd))).add
    (absolute (y.thd.sub x.thd))

#print axioms cubic_read
#print axioms volume_read

end TriangleTree.SmallTest
