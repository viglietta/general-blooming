import SolverBookOutputSum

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

open Serial (labels)

theorem bit (f : Ω → Bool → ℝ) (a : Scalar s (fun x => f x false))
    (b : Scalar s (fun x => f x true)) :
    Scalar (family s (fun _ => Bool)) (fun y => f y.1 y.2) := by
  let c := labels (fun _ : Ω => Bool)
  have z := Computes.outer s c
  refine (Scalar.choose (Computes.inner s c) (b.lift Sigma.fst z) (a.lift Sigma.fst z)).change ?_
  rintro ⟨x,j⟩
  cases j <;> rfl

theorem vec_bit (f : Ω → Bool → V) (a : VectorData s (fun x => f x false))
    (b : VectorData s (fun x => f x true)) :
    VectorData (family s (fun _ => Bool)) (fun y => f y.1 y.2) :=
  ⟨bit (fun x j => (f x j).x) a.fst b.fst,
    bit (fun x j => (f x j).y) a.snd b.snd,
    bit (fun x j => (f x j).z) a.thd b.thd⟩

theorem hubs (f : Ω → Bool → Face) (a : PageData s (fun x => f x false))
    (b : PageData s (fun x => f x true)) :
    PageData (family s (fun _ => Bool)) (fun y => f y.1 y.2) :=
  ⟨vec_bit (fun x j => point (f x j).apex) a.apex b.apex,
    vec_bit (fun x j => point (f x j).lo) a.lo b.lo,
    vec_bit (fun x j => point (f x j).hi) a.hi b.hi⟩

#print axioms hubs
end TriangleTree.Book.Output
