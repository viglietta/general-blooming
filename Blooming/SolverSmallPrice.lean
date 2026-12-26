import SolverSmallThree
import SolverBookRead

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
variable {X : Type} {s : X → Word}
open Set Filter Topology
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout Listed list labels)
variable {A : X → Type} [∀ x, Layout (A x)] [∀ x, SerialTag (A x)]

open Deform
open SaddleShell (Point)
open SaddleKin (point)
open Serial (code)
set_option synthInstance.maxSize 512
variable {M : ∀ x, Marks (A x)} {p q : ∀ x, A x → Point}

abbrev OnSites (s : X → Word) {A : X → Type} [∀ x, Layout (A x)]
    (p : ∀ x, A x → Point) :=
  Spatial (Computes.extend s (labels A)) (fun y => p y.1 y.2)

omit [∀ x, SerialTag (A x)] in
theorem OnSites.select {Y : Type} {r : Y → Word}
    (a : OnSites s p) (v : Y → X) (w : Computes r (fun y => s (v y)))
    (i : ∀ y, A (v y)) (h : Computes r (fun y => code (i y))) :
    Spatial r (fun y => p (v y) (i y)) :=
  Spatial.pull (p:=fun y : Sigma A => p y.1 y.2) a (fun y => ⟨v y,i y⟩) (w.pair h)

omit [∀ x, SerialTag (A x)] in theorem OnSites.three (a : OnSites s p) :
    Three (Computes.extend s (labels (fun x => Four (A x))))
      (fun y => Four.edges (p y.1) y.2) := by
  let E := fun x => Four (A x)
  have m := Computes.outer s (labels E)
  have k := Computes.inner s (labels E)
  have w := OnSites.select (p:=p) a Sigma.fst m (fun y => y.2.1) k.fst
  have x := OnSites.select (p:=p) a Sigma.fst m (fun y => y.2.2.1) k.snd.fst
  have y := OnSites.select (p:=p) a Sigma.fst m (fun y => y.2.2.2.1) k.snd.snd.fst
  have z := OnSites.select (p:=p) a Sigma.fst m (fun y => y.2.2.2.2) k.snd.snd.snd
  exact ⟨x.diff w,y.diff w,z.diff w⟩

omit [∀ x, SerialTag (A x)] in theorem fee_read (a : OnSites s p) (b : OnSites s q) :
    Scalar (Computes.extend s (labels (fun x => Four (A x))))
      (fun y => Four.fee (p y.1) (q y.1) y.2) := by
  have h : OnSites (A:=A) s (fun x => q x - p x) := Spatial.diff
    (p:=fun y : Sigma A => q y.1 y.2) (q:=fun y => p y.1 y.2) b a
  unfold Four.fee
  exact Three.cost (OnSites.three (A:=A) (p:=p) a)
    (OnSites.three (A:=A) (p:=fun x => q x - p x) h)

theorem price_read [∀ x, Fintype (A x)] (L : Listed s A) (a : OnSites s p) (b : OnSites s q) :
    Scalar s (fun x => Deform.budget (p x) (q x)) := by
  have H : Listed s (fun x => Four (A x)) := L.prod (L.prod (L.prod L))
  have t := Book.Attach.total_cost (E:=fun x => Four (A x)) H
    (fun x => Four.fee (p x) (q x)) (fee_read (p:=p) (q:=q) a b)
  have u := Book.Attach.total_cost (E:=A) L (fun x i => travel (p x i) (q x i))
    (travel_read (p:=fun y : Sigma A => p y.1 y.2) (q:=fun y => q y.1 y.2) a b)
  unfold Deform.budget
  exact ((Scalar.one s).add t).add u

#print axioms fee_read
#print axioms price_read

end TriangleTree.SmallTest
