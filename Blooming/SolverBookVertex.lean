import SolverBookLift
import SolverBookSlots
import SolverShellShiftVector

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

theorem lift_read (d : Side) {x y : Ω → ℝ}
    (a : Scalar s r) (p : Scalar s x) (q : Scalar s y) :
    VectorData s (fun u => lift d (r u) (x u) (y u)) := by
  have m := (Scalar.one s).div (a.pow 3)
  cases d
  · exact ⟨p,q,m.add ((a.pow 10).mul (p.sub q))⟩
  exact ⟨q,p,m.add ((a.pow 10).mul (q.sub p))⟩

theorem reach_read (a : Scalar s r) : Scalar s (fun x => reach (r x)) :=
  (Scalar.one s).div (a.pow 40)

theorem travel_read {t : Ω → ℝ} (a : Scalar s r) (v : Scalar s t) :
    Scalar s (fun x => travel (r x) (t x)) := (reach_read a).neg.mul v

namespace Access
variable (a : Access s G) (S : ∀ x, Space (r x) (n x)) (b : ∀ x, z x*z x = 1)
    (u : Scalar s r) (v : Scalar s z) (h : Count s k)
include a h u v

theorem endpoint (d : Side) :
    VectorData s (fun x => vertex ((G x).track (S x) (b x)) d (r x) (k x)) :=
  lift_read d u (a.place S b u v h) (travel_read u (a.time S b h))

theorem axial : Scalar s (fun x => ((G x).track (S x) (b x)).slope (k x) / reach (r x)) :=
  (a.slope S b u v h).div (reach_read u)

theorem diagonal_rate (w : Count s j) :
    Scalar s (fun x => ((G x).track (S x) (b x)).chordSlope (k x) (j x) / reach (r x)) :=
  (a.chordSlope S b u v h w).div (reach_read u)

#print axioms endpoint
#print axioms diagonal_rate
end Access
end TriangleTree.Book.Attach
