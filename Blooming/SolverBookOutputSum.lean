import SolverBookOutputCorners
import SolverTriangularSerialSum

noncomputable section
namespace TriangleTree.Book.Output
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open SaddleKin (V coords point)
open TriangleTree.Blade.Joint (Corner Corners)
open Attach (PageData)
open scoped Classical
set_option maxHeartbeats 155000
set_option synthInstance.maxSize 512
variable {Ω : Type} {s : Ω → Word} {A : Ω → Type}

open Serial (Layout labels)
open Bridge.GateInit Bridge.Emit
variable {B : Ω → Type} [∀ x, Layout (A x)] [∀ x, Layout (B x)]

abbrev family (s : Ω → Word) (A : Ω → Type) [∀ x, Layout (A x)] :=
  Computes.extend s (labels A)

abbrev plus (A B : Ω → Type) (x : Ω) := A x ⊕ B x

theorem select (f : ∀ x, A x ⊕ B x → ℝ)
    (u : Scalar (family s A) (fun y => f y.1 (.inl y.2)))
    (v : Scalar (family s B) (fun y => f y.1 (.inr y.2))) :
    Scalar (family s (plus A B)) (fun y => f y.1 y.2) := by
  obtain ⟨m,⟨l,p,e⟩,a⟩ := u
  obtain ⟨n,⟨r,q,d⟩,b⟩ := v
  have h := Computes.inner s (labels (plus A B))
  have t := (Computes.outer s (labels (plus A B))).pair (h.map (tail_poly polyTime_id))
  refine ⟨fun y => Sum.elim (fun i => m ⟨y.1,i⟩) (fun i => n ⟨y.1,i⟩) y.2,?_,?_⟩
  · apply (h.choose (t.map q) (t.map p)).change
    rintro ⟨x,i|j⟩
    · exact e ⟨x,i⟩
    exact d ⟨x,j⟩
  rintro ⟨x,i|j⟩
  · exact a ⟨x,i⟩
  exact b ⟨x,j⟩

theorem vector_cases (f : ∀ x, A x ⊕ B x → V)
    (u : VectorData (family s A) (fun y => f y.1 (.inl y.2)))
    (v : VectorData (family s B) (fun y => f y.1 (.inr y.2))) :
    VectorData (family s (plus A B)) (fun y => f y.1 y.2) :=
  ⟨select (A:=A) (B:=B) (fun x j => (f x j).x) u.fst v.fst,
   select (A:=A) (B:=B) (fun x j => (f x j).y) u.snd v.snd,
   select (A:=A) (B:=B) (fun x j => (f x j).z) u.thd v.thd⟩

theorem pages (f : ∀ x, A x ⊕ B x → Face)
    (u : PageData (family s A) (fun y => f y.1 (.inl y.2)))
    (v : PageData (family s B) (fun y => f y.1 (.inr y.2))) :
    PageData (family s (plus A B)) (fun y => f y.1 y.2) :=
  ⟨vector_cases (A:=A) (B:=B) (fun x j => point (f x j).apex) u.apex v.apex,
   vector_cases (A:=A) (B:=B) (fun x j => point (f x j).lo) u.lo v.lo,
   vector_cases (A:=A) (B:=B) (fun x j => point (f x j).hi) u.hi v.hi⟩

#print axioms pages
end TriangleTree.Book.Output
