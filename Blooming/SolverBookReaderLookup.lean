import SolverBookReaderDiagram
import SolverBookAddressCut

noncomputable section
namespace TriangleTree.Book.Development.Address
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.GateInit
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)
open Serial (Layout labels code Listed)
open Output (family plus)
open Growth (Rooted)
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
variable {X : Type} {s : X → Word}

open Reader Growth
open Blade.Joint (Corner)
open Attach (PageData)
variable {F A : X → Type} [∀ x, Layout (F x)] [∀ x, Layout (A x)]
    [∀ x, FreeNet.SerialTag (A x)] {P : ∀ x, Patch (F x) (A x)}
    {D : ∀ x, Diagram (P x)}

private theorem lookup {E : Type} (l : List E) {u : X → E → Bool}
    (h : ∀ i, Computes s (fun x => [u x i])) (f : (E → Bool) → Word) :
    Computes s (fun x => f (fun i => if i ∈ l then u x i else false)) := by
  induction l generalizing f with
  | nil =>
    exact (Computes.const s (f (fun _ => false))).change (by intro x; simp)
  | cons i l ih =>
    let sub := fun (b : Bool) (g : E → Bool) => f (fun j => if j = i then b else g j)
    apply ((h i).choose (ih (sub true)) (ih (sub false))).change
    intro x
    let g := fun j => if j ∈ l then u x j else false
    have eq : (fun j => if j ∈ i::l then u x j else false) =
        fun j => if j = i then u x i else g j := by
      funext j
      by_cases a : j = i <;> simp [g,a]
    rw [eq]
    change (if u x i then sub true g else sub false g) = sub (u x i) g
    cases u x i <;> rfl

theorem finite_table {u : X → Reader.Matrix}
    (h : ∀ i, Computes s (fun x => [u x i])) (f : Reader.Matrix → Word) :
    Computes s (fun x => f (u x)) := by
  let c : List Corner := [.apex,.lo,.hi]
  have t (j : Corner) : j ∈ c := by cases j <;> simp [c]
  have b (i : Corner × Corner) : i ∈ c.product c := List.mem_product.mpr ⟨t _,t _⟩
  apply (lookup (c.product c) h f).change
  intro x
  simp only [b, ite_true]

def towards (P : ∀ x, Patch (F x) (A x)) (y : Sigma F) : Sigma F :=
  ⟨y.1,Diagram.base (P y.1).toRooted y.2⟩

variable (u : Parents s (labels F) (fun x => (P x).toRooted)) (w : Listed s A)
    (r : ∀ c : Corner, Read (A:=F) s (fun x i => code ((D x).id i c)))

include u in
omit [∀ x, Layout (A x)] [∀ x, FreeNet.SerialTag (A x)] in
theorem towards_cost :
    Computes (family s F) (fun y => family s F (towards P y)) := by
  have e := u.root.choose (Computes.inner s (labels F)) u.above
  apply ((Computes.outer s (labels F)).pair e).change
  rintro ⟨x,i⟩
  by_cases b : i = (P x).root
  · simp [Output.family,towards,Diagram.base,b,Computes.extend,labels]; rfl
  simp [Output.family,towards,Diagram.base,b,Computes.extend,labels]; rfl

include u w r

theorem tests_read (i : Corner × Corner) :
    Read (A:=F) s (fun x j => [(D x).tests j i]) := by
  have a := Computes.outer s (labels F)
  have b := w.tag (fun y : Sigma F => y.1) a
    (i:=fun y => (D y.1).id y.2 i.1) (r i.1)
  have d := w.tag (fun y : Sigma F => y.1) a
    (i:=fun y => (D y.1).id (towards P y).2 i.2)
    ((r i.2).lift (towards P) (towards_cost u))
  apply (Count.eq b d).change
  intro y
  exact @switch _ _ _ (Classical.propDecidable _)
    ⟨fun v => FreeNet.SerialTag.inj v,fun v => congrArg FreeNet.SerialTag.tag v⟩

theorem select_cost (f : Reader.Matrix → Word) :
    Read (A:=F) s (fun x j => f ((D x).tests j)) :=
  finite_table (u:=fun y : Sigma F => (D y.1).tests y.2) (tests_read u w r) f

#print axioms select_cost
end TriangleTree.Book.Development.Address
