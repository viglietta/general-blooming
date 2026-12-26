import SolverBookAddressRead

noncomputable section
namespace TriangleTree.Book.Development.Address
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity ConvexUnfolding Bridge.GateInit Bridge.Emit
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg3 (encodeList_append)
open SectionF.RegisteredIteration
open FiniteDrawing.Compile.Serial (Computes)
open Growth (Rooted)
open Balanced (pack pad)
open scoped Classical
set_option maxHeartbeats 195000
set_option synthInstance.maxSize 512
variable {ι : Type} {T : Rooted ι} {i j : ι} {s : Word} {c : ι → Word}

open Attach (PageData)
open Blade.Joint (Corner)
open Crossing (transport)
variable {X : Type} {src : X → Word} {F : X → Type}
    {code : ∀ x, F x → Word} {tree : ∀ x, Rooted (F x)}
    {faces : ∀ x, List (F x)} {material : ∀ x, F x → Face}
    {L : ∀ x, Linkage (tree x)}

theorem page_lift {Y : Type} {u : Y → Word} {f : X → Face} (h : PageData src f)
    (j : Y → X) (b : Computes u (fun y => src (j y))) :
    PageData u (fun y => f (j y)) :=
  ⟨Output.vector_lift h.apex j b,Output.vector_lift h.lo j b,Output.vector_lift h.hi j b⟩

structure Reorder (src : X → Word) (f g : X → Face) : Prop where
  picks : ∀ c : Corner, ∃ j : X → Corner, Count src (fun x => Output.index (j x)) ∧
     ∀ x, c.get (g x) = (j x).get (f x)

theorem Reorder.page {f g : X → Face} (r : Reorder src f g) (a : PageData src f) :
    PageData src g := by
  have k (c : Corner) : VectorData src (fun x => SaddleKin.point (c.get (g x))) := by
    obtain ⟨j,m,h⟩ := r.picks c
    simp only [h]
    exact Output.sample_read a m
  exact ⟨k .apex,k .lo,k .hi⟩

structure Tables (src : X → Word) (code : ∀ x, F x → Word)
    (L : ∀ x, Linkage (tree x))  : Prop extends Parents src code tree where
  upper : PageData (Computes.extend src code) (fun y => (L y.1).upper y.2)
  lower : PageData (Computes.extend src code) (fun y => (L y.1).lower y.2)

theorem from_corners (b : Source src code faces material) (p : Parents src code tree)
    (u : Reorder (Computes.extend src code)
      (fun y => material y.1 ((tree y.1).parent y.2)) (fun y => (L y.1).upper y.2))
    (v : Reorder (Computes.extend src code)
      (fun y => material y.1 y.2) (fun y => (L y.1).lower y.2)) : Tables src code L := by
  let j := fun y : Sigma F => (⟨y.1,(tree y.1).parent y.2⟩ : Sigma F)
  have h := page_lift b.start j ((Computes.outer src code).pair p.above)
  exact ⟨p,u.page h,v.page b.start⟩

def terminal (L : Linkage T) (f : ι → Face) (i : ι) :=
  transport (L.placed L.goal L.finish i) (f i)

theorem rows (b : Source src code faces material) (p : Tables src code L) :
    Hinges (Computes.extend src code) (fun y => code y.1)
      (fun y => descend (tree y.1) y.2)
      (fun y => (L y.1).upper) (fun y => (L y.1).lower) := by
  let c := fun y : Sigma F => code y.1
  let d := Computes.extend src code
  let j := fun y : Sigma (fun y : Sigma F => F y.1) => (⟨y.1.1,y.2⟩ : Sigma F)
  have h := ((Computes.outer src code).weaken c).pair (Computes.inner d c)
  refine ⟨?_,page_lift p.upper j h,page_lift p.lower j h,fun y => (L y.1).joints⟩
  simp only [descend,List.reverse_reverse]
  exact all p.toParents b.full b.order

def plan (b : Source src code faces material) (p : Tables src code L) :
    Output.Plan src F material (fun x => terminal (L x) (material x)) :=
  writer b (rows b p)

#print axioms from_corners
#print axioms rows
#print axioms plan
end TriangleTree.Book.Development.Address
