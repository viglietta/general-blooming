import SolverBookDevelopmentJoint
import SolverBookOutputMachine

noncomputable section
namespace TriangleTree.Book.Development
open FreeNet FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open SaddleKin (V coords point)
open SaddleShell (Placement Point mix3)
open TriangleTree.Blade.Joint (rotation chain chain_eq orbit)
open Crossing (transport)
open Attach (PageData)
open scoped Classical
set_option maxHeartbeats 235000
set_option synthInstance.maxSize 512
variable {Ω : Type} {s : Ω → Word} {J : Ω → Type}
    {d o : ∀ x, J x → V} {z : ∀ x, J x → Spin}
    {l : ∀ x, List (J x)} {c : ∀ x, J x → Word} {p : Ω → V}

open Spine
variable {f g : Ω → Face}

theorem flatten_read (a : PageData s f) (b : PageData s g) (h : ∀ x, Joint (f x) (g x)) :
    AxisData s (fun x => axis (f x)) (fun x => origin (f x))
      (fun x => flatten (f x) (g x)) := by
  have e := a.lo.minus a.hi
  have d := b.lo.minus b.hi
  have u := a.apex.minus a.hi
  have v := b.apex.minus b.hi
  have k := e.wedge u
  have l := d.wedge v
  have n : Scalar s (fun x => normPair (f x) (g x)) := (k.square.mul l.square).sqrt
  exact ⟨e,a.hi,(k.inner v).div n,
    ((Scalar.one _).add ((k.inner (e.wedge v)).div n)).div e.square,fun x => (h x).valid⟩

structure Hinges (s : Ω → Word) (c : ∀ x, J x → Word) (l : ∀ x, List (J x))
    (u w : ∀ x, J x → Face) : Prop where
  codes : Computes s (fun x => encodeList ((l x).reverse.map (c x)))
  parent : PageData (Computes.extend s c) (fun y => u y.1 y.2)
  child : PageData (Computes.extend s c) (fun y => w y.1 y.2)
  proper : ∀ x i, Joint (u x i) (w x i)

namespace Hinges
variable {u w : ∀ x, J x → Face}

theorem paths (a : Hinges s c l u w) :
    Paths s c l (fun x i => axis (u x i)) (fun x i => origin (u x i))
      (fun x i => flatten (u x i) (w x i)) :=
  ⟨a.codes,flatten_read a.parent a.child (fun y => a.proper y.1 y.2)⟩

def placement (a : Hinges s c l u w) (x : Ω) :=
  chain Clear.unaltered (fun i => axis (u x i)) (fun i => origin (u x i))
    (fun i => flatten (u x i) (w x i)) (fun i => (a.proper x i).valid) (l x)

theorem pages (a : Hinges s c l u w) (p : PageData s f) :
    PageData s (fun x => transport (a.placement x) (f x)) :=
  a.paths.apply_face p

end Hinges

section
variable {F : Ω → Type} {E : Sigma F → Type}
    {code : ∀ x, F x → Word} {faces : ∀ x, List (F x)} {material : ∀ x, F x → Face}
    {steps : ∀ y, List (E y)} {letter : ∀ y, E y → Word}
    {parent child : ∀ y, E y → Face}

structure Source (s : Ω → Word) (code : ∀ x, F x → Word)
    (faces : ∀ x, List (F x)) (material : ∀ x, F x → Face) : Prop where
  full : ∀ x, Function.Bijective (faces x).get
  order : Computes s (fun x => encodeList ((faces x).map (code x)))
  start : PageData (Computes.extend s code) (fun y => material y.1 y.2)

def flatFaces (material : ∀ x, F x → Face)
    (a : Hinges (Computes.extend s code) letter steps parent child)
    (x : Ω) (j : F x) := transport (a.placement ⟨x,j⟩) (material x j)

def writer (b : Source s code faces material)
    (a : Hinges (Computes.extend s code) letter steps parent child) :
    Output.Plan s F material (flatFaces material a) where
  c := code
  l := faces
  full := b.full
  words := b.order
  start := b.start
  stop := a.pages b.start

open FiniteDrawing
open SaddleShell (ContactPolicy)

theorem machine (b : Source s code faces material)
    (a : Hinges (Computes.extend s code) letter steps parent child) :
    ∃ u : Word → Word, PolyTime u ∧ ∀ x, ∃ p,
      Physical.Drawing.decodeFile (u (s x)) = some p ∧
      Nonempty (Same (Paired.contents (decodeRows p))
        (Output.data (material x) (flatFaces material a x))) ∧
      (∀ l ∈ p, ∃ i, l.map Binary.coords = Output.row (material x i) (flatFaces material a x i)) ∧
      (∀ r : ContactPolicy, ∀ z : Bool, Occurrence.Affine.onWord r z (u (s x)) ↔
        ExplicitFile.feasible (Output.data (material x) (flatFaces material a x)) r z) :=
  (writer b a).machine

#print axioms machine
end
end TriangleTree.Book.Development
