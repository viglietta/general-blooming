import SolverSamplePoint
import SolverTriangularSerialWingStation

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Comparisons Comparisons.Wing Book.Attach
variable {Ω : Type} {s : Ω → Word} {r a t : Ω → ℝ} {p : Ω → Profile}
    {i j : Ω → ℕ} {b : Ω → Bool}

theorem center_read (u : Count s i) : Scalar s (fun x => center (i x)) :=
  (Scalar.natural u).add (Scalar.one s)

theorem tangent_read (h : Scalar s r) (u : Count s i) :
    Scalar s (fun x => tangent (r x) (i x)) :=
  ((Scalar.numeral s 2).mul (h.pow 20)).mul (center_read u)

theorem alpha_read (h : Scalar s r) (u : Count s i) (w : Scalar s a) :
    Scalar s (fun x => alpha (tangent (r x) (i x)) (r x^10) (a x)) :=
  let v := (tangent_read h u).mul (h.pow 10)
  (((Scalar.one s).sub v).mul w).add v

theorem end_read (z : ProfileData s p) (e : Computes s (fun x => [b x])) :
    Scalar s (fun x => atEnd (p x) (b x)) :=
  (Scalar.choose e z.high z.low).change (fun _ => rfl)

theorem signed_read (h : Scalar s r) (u : Count s i) (v : Count s j) (w : Scalar s a)
    (z : ProfileData s p) (e : Scalar s t) :
    VectorData s (fun x => signed (r x) (i x) (j x) (a x) (p x) (t x)) := by
  have y := (center_read v).add ((h.pow 24).mul e)
  have line := ((h.pow 20).mul (((center_read v).pow 2).sub ((center_read u).pow 2))).add
    ((tangent_read h v).mul (y.sub (center_read v)))
  have g := line.add ((h.pow 44).mul (z.base.add (z.slope.mul e)))
  exact ⟨((center_read u).add ((alpha_read h u w).mul y)).add ((tangent_read h u).mul g),y,g⟩

theorem expose_read {f : Ω → V} (d : Side) (z : VectorData s f) :
    VectorData s (fun x => expose d (f x)) := by
  cases d
  · exact z
  · exact ⟨z.snd,z.fst,z.thd.neg⟩

theorem point_read (d : Side) (h : Scalar s r) (u : Count s i) (v : Count s j) (w : Scalar s a)
    (z : ProfileData s p) (e : Computes s (fun x => [b x])) :
    VectorData s (fun x => point d (r x) (i x) (j x) (a x) (p x) (atEnd (p x) (b x))) :=
  expose_read d (signed_read h u v w z (end_read z e))

#print axioms point_read

end TriangleTree.FanSample
