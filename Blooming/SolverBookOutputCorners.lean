import SolverSampleCorners
import SolverFanJointShared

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

def order : List Corner := [.apex,.lo,.hi]

def index : Corner → ℕ
  | .apex => 0
  | .lo => 1
  | .hi => 2

def letter (_ : Ω) (c : Corner) := Emit.ones (index c)

private theorem field_read {f : Ω → Face} {c : Ω → Corner} (k : Count s (fun x => index (c x)))
    (b : V → ℝ)
    (u : Scalar s (fun x => b (point (f x).apex)))
    (v : Scalar s (fun x => b (point (f x).lo)))
    (w : Scalar s (fun x => b (point (f x).hi))) :
    Scalar s (fun x => b (point ((c x).get (f x)))) := by
  have a := Count.eq k (Count.const s 0)
  have l := Count.eq k (Count.const s 1)
  refine (Scalar.branch a u (Scalar.branch l v w)).change ?_
  intro x
  cases c x <;> rfl

theorem sample_read {f : Ω → Face} {c : Ω → Corner} (a : PageData s f)
    (k : Count s (fun x => index (c x))) :
    VectorData s (fun x => point ((c x).get (f x))) :=
  ⟨field_read (f:=f) (c:=c) k V.x a.apex.fst a.lo.fst a.hi.fst,
   field_read (f:=f) (c:=c) k V.y a.apex.snd a.lo.snd a.hi.snd,
   field_read (f:=f) (c:=c) k V.z a.apex.thd a.lo.thd a.hi.thd⟩

theorem vector_lift {X : Type} {u : X → Word} {P : Ω → V} (a : VectorData s P)
    (j : X → Ω) (b : Computes u (fun y => s (j y))) :
    VectorData u (fun y => P (j y)) :=
  ⟨a.fst.lift j b,a.snd.lift j b,a.thd.lift j b⟩

theorem extended {f : Ω → Face} (u : PageData s f) :
    VectorData (Computes.extend (A:=fun _ => Corner) s letter)
      (fun y => point (y.2.get (f y.1))) := by
  have b := Computes.outer (A:=fun _ => Corner) s letter
  have q : PageData (Computes.extend (A:=fun _ => Corner) s letter) (fun y => f y.1) :=
    ⟨vector_lift u.apex Sigma.fst b,vector_lift u.lo Sigma.fst b,vector_lift u.hi Sigma.fst b⟩
  have k : Count (Computes.extend (A:=fun _ => Corner) s letter)
      (fun y => index y.2) := Computes.inner (A:=fun _ => Corner) s letter
  exact sample_read (Ω:=Sigma (fun _ : Ω => Corner)) (f:=fun y => f y.1)
    (c:=fun y => y.2) q k

#print axioms extended
end TriangleTree.Book.Output
