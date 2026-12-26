import SolverBookPlanes
import SolverBookVertex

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

open SaddleKin (Side)

variable {Ω : Type} {s : Ω → Word} {n k j : Ω → ℕ}
    {E : Ω → Type} [∀ x, Fintype (E x)] [∀ x, Layout (E x)] [∀ x, SerialTag (E x)]
    {G : ∀ x, Incidence (E x) (n x)} {r z : Ω → ℝ}

structure RailData (s : Ω → Word) (C : ∀ x, Balance.Chain (n x))
    (d : Side) (r : Ω → ℝ) (k : Ω → ℕ) : Prop where
  weight : Scalar s (fun x => (C x).w (k x))
  first : Scalar s (fun x => (C x).time (k x))
  last : Scalar s (fun x => (C x).time (k x+1))
  offset : Scalar s (fun x => (C x).line (k x))
  slope : Scalar s (fun x => (C x).slope (k x))
  rate : Scalar s (fun x => (C x).slope (k x)/reach (r x))
  near : VectorData s (fun x => vertex (C x) d (r x) (k x))
  far : VectorData s (fun x => vertex (C x) d (r x) (k x+1))

theorem sign_read (s : Ω → Word) (d : Side) : Scalar s (fun _ => d.base 1) := by
  cases d
  · exact Scalar.one s
  exact (Scalar.one s).neg

theorem Access.rail (a : Access s G) (d : Side) (S : ∀ x, Space (r x) (n x))
    (u : Scalar s r) (h : Count s k) :
    RailData s (fun x => (G x).track (S x) (sign d)) d r k := by
  let z : Ω → ℝ := fun _ => d.base 1
  have b : ∀ x, z x*z x = 1 := fun _ => sign d
  have v : Scalar s z := sign_read s d
  have next := Count.add h (Count.const s 1)
  exact ⟨a.weight h,a.time S b h,a.time S b next,Scalar.aim u v h,
    a.slope S b u v h,a.axial S b u v h,a.endpoint S b u v h d,
    a.endpoint S b u v next d⟩

#print axioms Access.rail
end TriangleTree.Book.Attach
