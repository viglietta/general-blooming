import SolverFanWriteBlock
import SolverSampleShellMatched

noncomputable section
namespace TriangleTree.Book.Jacket
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.GateInit Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Serial (labels code Listed)
open Output (family vector_lift vector_cases vector_eq)
open SaddleShell (Point mix3)
open SaddleKin (V point coords)
open scoped Classical
set_option maxHeartbeats 230000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
variable {X : Type} {s : X → Word}
  {μ : X → ℝ} {n : X → ℕ}

open SaddleShell (Placement Side)
variable {Y : Type} {v : Y → Word} {m : X → ℕ} {φ : X → ℝ}

theorem read_sign (s : X → Word) (b : Bool) : Scalar s (fun _ => sign b) := by
  cases b
  · exact Scalar.one s
  exact (Scalar.one s).neg

theorem read_abs {f : X → ℝ} (a : Scalar s f) : Scalar s (fun x => |f x|) :=
  (a.pow 2).sqrt.change (fun _ => Real.sqrt_sq_eq_abs _)

structure NormalData (s : X → Word) (H : X → Side) : Prop where
  fst : Scalar s (fun x => (H x).a)
  snd : Scalar s (fun x => (H x).b)

namespace NormalData
variable {H K : X → Side} (a : NormalData s H) (b : NormalData s K)
include a b

theorem det : Scalar s (fun x => (H x).det (K x)) :=
  (a.fst.mul b.snd).sub (a.snd.mul b.fst)

theorem radial : Scalar s (fun x => radius (H x) (K x)) :=
  ((a.fst.mul b.fst).add (a.snd.mul b.snd)).neg

theorem dx (h : Scalar s (fun x => (H x).shift)) (k : Scalar s (fun x => (K x).shift)) :
    Scalar s (fun x => (H x).dx (K x)) :=
  ((h.mul b.snd).sub (a.snd.mul k)).div (a.det b)

theorem dy (h : Scalar s (fun x => (H x).shift)) (k : Scalar s (fun x => (K x).shift)) :
    Scalar s (fun x => (H x).dy (K x)) :=
  ((a.fst.mul k).sub (h.mul b.fst)).div (a.det b)
end NormalData

structure Polygon.Read (s : X → Word) (P : ∀ x, Polygon (n x)) : Prop where
  size : Count s (fun x => n x + 1)
  direction : Scalar s (fun x => sign (P x).clockwise)
  xy : PointData (family s (fun x => Fin (n x+1))) (fun y => (P y.1).p y.2)

namespace Polygon.Read
variable {P : ∀ x, Polygon (n x)} (a : Polygon.Read s P)
include a

theorem at_node (k : Y → X) (u : Computes v (fun y => s (k y)))
    (j : ∀ y, Fin (n (k y)+1)) (l : Count v (fun y => (j y).val)) :
    PointData v (fun y => (P (k y)).p (j y)) :=
  ⟨a.xy.fst.lift (fun y => ⟨k y,j y⟩) (u.pair l),
    a.xy.snd.lift (fun y => ⟨k y,j y⟩) (u.pair l)⟩

theorem lift (k : Y → X) (u : Computes v (fun y => s (k y))) :
    Polygon.Read v (fun y => P (k y)) :=
  ⟨a.size.lift k u,a.direction.lift k u,
    a.at_node (fun z : Sigma (fun y => Fin (n (k y)+1)) => k z.1)
      (u.weaken (labels _)) (fun z => z.2) (Computes.inner v _)⟩

theorem normal (j : ∀ x, Fin (n x+1)) (l : Count s (fun x => (j x).val))
    (w : X → ℝ) : NormalData s (fun x => (P x).normal (j x) (w x)) := by
  have u := a.at_node (fun x => x) (Computes.source s) j l
  have t := a.at_node (fun x => x) (Computes.source s) (fun x => j x+1) (Count.nextIndex a.size j l)
  have x := t.fst.sub u.fst
  have y := t.snd.sub u.snd
  have r := ((x.pow 2).add (y.pow 2)).sqrt
  exact ⟨(a.direction.mul y).div r,(a.direction.neg.mul x).div r⟩

#print axioms normal
end Polygon.Read
end TriangleTree.Book.Jacket
