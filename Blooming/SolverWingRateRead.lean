import SolverSampleUniform
import SolverWingBoundRead

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing Book.Attach
open scoped Classical
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

namespace Canonical

open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open TriangleTree.Scale
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
  {f g : Ω → ℝ} {i j : Ω → ℕ}

theorem accuracy_read (a : Scalar s f) :
    Scalar s (fun x => accuracy (f x)) := by
  have d : Scalar s (fun x => axial (f x)) := ((Scalar.numeral s 2).mul a).mul a
  have c : Scalar s (fun x => normal (f x)) :=
    (((Scalar.numeral s 4).mul d).mul a).add (a.mul (Scalar.numeral s 10000))
  have w := (Scalar.numeral s 2).mul (Scalar.numeral s 10000)
  have v : Scalar s (fun x => vertical (f x)) := c.add w
  have l : Scalar s (fun x => lateral (f x)) := (Scalar.numeral s 300).mul a
  have t := d.mul (Scalar.one s)
  have q : Scalar s (fun x => cq (f x)) :=
    (t.add (v.mul (Scalar.one s))).add (l.mul (Scalar.one s))
  have p : Scalar s (fun x => cv (f x)) := (t.add (v.mul a)).add (l.mul a)
  have b : Scalar s (fun x => ch (f x)) := p.add c
  have z : Scalar s (fun x => rest (f x)) :=
    ((twice_read b).add (a.mul w)).add (a.mul w)
  have m : Scalar s (fun x => maxMove (f x)) :=
    readMax (readMax (twice_read q) (twice_read p)) (z.add (Scalar.numeral s 20000))
  exact (((Scalar.one s).add m).add ((Scalar.numeral s 24).mul m)).add z

theorem coefficient_read (a : Count s i) (b : Count s j) :
    Scalar s (fun x => coefficient (FanSample.budgetSize (i x) (j x)) (i x) (j x)) := by
  have u := Scalar.natural a
  have v := Scalar.natural b
  have z := Scalar.one s
  have w := Scalar.numeral s 2
  have l : Scalar s (fun x => FanSample.budgetSize (i x) (j x)) :=
    (Scalar.numeral s 640).mul ((u.add v).add z)
  have p : Scalar s (fun x => price (i x) (j x)) :=
    ((w.mul ((u.add z).pow 2)).add (w.mul ((v.add z).pow 2))).add z
  exact (w.mul ((accuracy_read l).add w)).add ((Scalar.numeral s 8).mul p)

#print axioms accuracy_read
#print axioms coefficient_read
end Canonical
end TriangleTree.Crossing
