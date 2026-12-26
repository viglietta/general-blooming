import SolverFanWritePolygon
import SolverSampleShellFrame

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

structure FrameData (s : X → Word) (E : X → Placement) : Prop where
  read : ∀ {Y : Type} {v : Y → Word} (k : Y → X), Computes v (fun y => s (k y)) →
    ∀ {p : Y → Point}, VectorData v (fun y => point (p y)) →
      VectorData v (fun y => point ((E (k y)).f (p y)))

theorem FrameData.lift {E : X → Placement} (a : FrameData s E)
    (k : Y → X) (u : Computes v (fun y => s (k y))) : FrameData v (fun y => E (k y)) := by
  constructor
  intro Z w l t p q
  exact a.read (fun z => k (l z)) (u.lift l t) (p:=p) q

structure Mounted.Read (s : X → Word) (M : ∀ x, Mounted (n x)) : Prop where
  shape : Polygon.Read s (fun x => (M x).shape)
  frame : FrameData s (fun x => (M x).E)

namespace Mounted.Read
variable {M : ∀ x, Mounted (n x)} (a : Mounted.Read s M)
include a

theorem lift (k : Y → X) (u : Computes v (fun y => s (k y))) :
    Mounted.Read v (fun y => M (k y)) :=
  ⟨a.shape.lift k u,a.frame.lift k u⟩

open Polygon
variable (h : Scalar s μ) (f : ∀ x, (M x).shape.Fits (μ x))
    (z : ∀ x, Fin (n x+1) → ℝ) (d : ∀ x, Bounded (μ x) (z x))
include h

theorem local_mark (j : ∀ x, Fin (n x+1)) (l : Count s (fun x => (j x).val))
    (u : Scalar s (fun x => z x (j x))) (w : Scalar s (fun x => z x (j x-1)))
    (b : Bool) :
    VectorData s (fun x => point (Block.mark ((M x).add (f x) (z x) (d x))
      (j x) 0 (Casing.depth b))) := by
  have p := a.shape.at_node id (Computes.source s) j l
  have n₁ := a.shape.normal j l (fun x => z x (j x))
  have n₂ := a.shape.normal (fun x => j x-1) (Count.prevIndex a.shape.size j l)
    (fun x => z x (j x-1))
  have r : Scalar s (fun _ => Casing.depth b) := by
    cases b
    · exact Scalar.zero s
    exact Scalar.one s
  have q := a.frame.read id (Computes.source s)
    (p:=fun x => SaddleShell.placed (thickness (μ x))
      ((((M x).add (f x) (z x) (d x)).A.l (j x)).X (Casing.depth b),
       (((M x).add (f x) (z x) (d x)).A.l (j x)).Y (Casing.depth b),Casing.depth b))
    ⟨p.fst.add (r.mul (n₁.dx n₂ u w)),p.snd.add (r.mul (n₁.dy n₂ u w)),
      r.mul ((h.pow 10).pow 2)⟩
  refine vector_eq q ?_
  intro x
  simp only [Block.mark,Block.physical,SaddleShell.Corners.edge,sub_zero,one_mul,
    zero_mul,add_zero]
  rfl

theorem write (u : Scalar (family s (fun x => Fin (n x+1))) (fun y => z y.1 y.2)) :
    Block.Read s (fun x => (M x).add (f x) (z x) (d x)) := by
  let D := labels (fun x => Fin (n x+1))
  have v := Computes.outer s D
  have l : Count (Computes.extend s D) (fun y => y.2.val) := Computes.inner s D
  have r := Count.prevIndex (a.shape.size.weaken D) (fun y => y.2) l
  have w := u.lift (fun y : Sigma (fun x => Fin (n x+1)) => ⟨y.1,y.2-1⟩) (v.pair r)
  exact ⟨a.shape.size,fun b => (a.lift Sigma.fst v).local_mark (h.lift Sigma.fst v)
    (fun y => f y.1) (fun y => z y.1) (fun y => d y.1) (fun y => y.2) l u w b⟩

#print axioms write
end Mounted.Read
end TriangleTree.Book.Jacket
