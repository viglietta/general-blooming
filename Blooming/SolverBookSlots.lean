import SolverBookRead
import SolverWingChord

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout labels Listed code)

variable {Ω : Type} {s : Ω → Word} {n k j : Ω → ℕ}
    {E : Ω → Type} [∀ x, Fintype (E x)] [∀ x, Layout (E x)] [∀ x, SerialTag (E x)]
    {G : ∀ x, Incidence (E x) (n x)} {r z : Ω → ℝ}

namespace Access
variable (a : Access s G) (S : ∀ x, Space (r x) (n x)) (b : ∀ x, z x*z x = 1)
    (u : Scalar s r) (v : Scalar s z) (h : Count s k)
include a h

theorem speed :
    Scalar s (fun x => ((G x).track (S x) (b x)).speed (k x)) := by
  have q := a.initial h (fun _ _ => 1) (Scalar.one _)
  have t : Scalar s (fun x => ∑ i ∈ range (k x), mass (G x).p (G x).rank i) :=
    q.change fun _ => by simp only [mul_one]
  exact (Scalar.one s).sub (t.div (Scalar.numeral s 1001))

theorem time : Scalar s (fun x => ((G x).track (S x) (b x)).time (k x)) :=
  (Scalar.one s).div (a.speed S b h)

include u v

theorem moment :
    Scalar s (fun x => ((G x).track (S x) (b x)).moment (k x)) := by
  have w := Computes.outer s (labels E)
  have q := a.initial h (fun x => interceptAt (r x) (z x))
    (Scalar.aim (u.lift Sigma.fst w) (v.lift Sigma.fst w) a.rank)
  exact (Scalar.aim u v (Count.const _ 0)).sub (q.div (Scalar.numeral s 1001))

theorem slope : Scalar s (fun x => ((G x).track (S x) (b x)).slope (k x)) :=
  ((Scalar.aim u v h).mul (a.speed S b h)).sub (a.moment S b u v h)

theorem place : Scalar s (fun x => ((G x).track (S x) (b x)).place (k x)) :=
  (a.moment S b u v h).div (a.speed S b h)

theorem intercept (t : Count s j) :
    Scalar s (fun x => ((G x).track (S x) (b x)).intercept (k x) (j x)) :=
  ((a.moment S b u v h).sub (a.moment S b u v t)).div ((a.speed S b h).sub (a.speed S b t))

theorem chordSlope (t : Count s j) :
    Scalar s (fun x => ((G x).track (S x) (b x)).chordSlope (k x) (j x)) :=
  ((a.intercept S b u v h t).mul (a.speed S b h)).sub (a.moment S b u v h)

#print axioms time
#print axioms place
#print axioms chordSlope
end Access
end TriangleTree.Book.Attach
