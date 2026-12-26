import IntegerTriangleFileTable
noncomputable section
namespace TriangleTree.Book.Jacket.Repaired.Transfer
open SaddleShell (Point Placement sqDist)
open Blade.Joint (Corner)
open SaddleMount.ExplicitNormal
open SaddleMount.EffectivePlane (lift)
open Development Development.Reader
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open PairedInteger Complexity
open FiniteDrawing.Compile.Serial (Computes)
open FreeNet.Distributed.Twelve.ShellScale.Code
open Growth.Cover
open ContinuousBlooming.Drawings
variable {X : Type} {s : X → Word}

variable {ι α : X → Type} {P : ∀ x, Growth.Patch (ι x) (α x)} {D : ∀ x, Diagram (P x)}
    {c : ∀ x, ι x → Word} {q : ∀ x, ι x → Corner → V} {n : ∀ x, ι x → V}
    {ls : ∀ x, List (ι x)}

theorem triple_time {p r : X → Corner → V} (x : TripleRead s p) (y : TripleRead s r) :
    Computes s (fun i => PairedInteger.rows (triple (p i) (r i))) :=
  ((x .apex).pair (y .apex)).pair (((x .lo).pair (y .lo)).pair
    (((x .hi).pair (y .hi)).pair (Computes.const s [])))

theorem root_matrix {w : X → Corner → V} (u : TripleRead s w) :
    Computes s (fun x => matrixCode (tuple (w x))) := by
  simp only [matrixCode,tuple]
  exact (u .apex).pair ((u .lo).pair (u .hi))

theorem end_time {w : X → Corner → V} (r : TripleRead s w)
    {l : X → List Matrix3} (d : Computes s (fun x => FiniteDrawing.Binary.pack matrixCode (l x)))
    (v : Corner) : VecQ s (fun y => applyM ((l y).foldl applyM (basis v)) (tuple (w y))) := by
  have a : VecQ s (fun y => (l y).foldl applyM (basis v)) :=
    multiply_path (s:=s) (x:=fun _ => basis v) (l:=l) (VecQ.const s (basis v)) d
  exact multiply (s:=s) (x:=fun y => (l y).foldl applyM (basis v)) (t:=fun y => tuple (w y))
    a (root_matrix r)

theorem flat_time
    (L : Computes (Computes.extend s c)
      (fun y => FiniteDrawing.Binary.pack matrixCode (path (D y.1) (q y.1) (n y.1) y.2)))
    {w : X → Corner → V} (u : TripleRead s w) :
    TripleRead (Computes.extend s c) (fun y => write (q y.1) (n y.1) (D y.1) (w y.1) y.2) := by
  intro v
  unfold write
  exact end_time (s:=Computes.extend s c) (w:=fun y => w y.1) (fun j => (u j).weaken c)
    (l:=fun y => path (D y.1) (q y.1) (n y.1) y.2) L v

def starts (q : ι' → Corner → V) (n : ι' → V) (j : ι') (i : ι') (b : Corner) :=
  vertical (n j) (q i b)

def report {A B : Type} {Z : Growth.Patch A B} (d : Diagram Z)
    (q : A → Corner → V) (n : A → V) (l : List A) :=
  let x := starts q n Z.root
  file l x (write q n d (x Z.root))

theorem report_time
    (a : Computes s (fun x => FiniteDrawing.Binary.pack (c x) (ls x)))
    (p : Address.Parents s c (fun x => (P x).toRooted))
    (d : Computes (Computes.extend s c)
      (fun y => FiniteDrawing.Binary.pack (c y.1) (climb (P y.1).toRooted y.2)))
    (root : Computes s (fun x => c x (P x).root))
    (t : Table s c q n) (e : Match D q) :
    Computes s (fun x => Integer.code (Integer.ofMesh (report (D x) (q x) (n x) (ls x)))) := by
  have v := path_time (D:=D) (n:=n) (q:=q) d (block_time p t e)
  obtain ⟨m,u⟩ := root_time (r:=fun x => (P x).root) root t
  let f := fun x => starts (q x) (n x) (P x).root
  let z := fun x => f x (P x).root
  have r : TripleRead s z := fun i => vertical_time u (m i)
  have y : TripleRead (Computes.extend s c) (fun y => f y.1 y.2) :=
    fun i => vertical_time (u.weaken c) (t.corners i)
  have g := flat_time (q:=q) (n:=n) (D:=D) v r
  let l := fun x => write (q x) (n x) (D x) (z x)
  have w : Computes s (fun x => PairedInteger.mesh (report (D x) (q x) (n x) (ls x))) :=
    packed (A:=ι) (c:=c) (l:=ls) PairedInteger.rows (fun x i => triple (f x i) (l x i)) a
      (triple_time y g)
  apply (PairedInteger.clear_mesh (m:=fun x => report (D x) (q x) (n x) (ls x)) w).change
  intro x
  exact (Integer.code_ofMesh _).symm

theorem root_name {k : ℕ} (I : SingleCut.Instance k) :
    Serial.code (repairedNet I).root = [false,false,false,false,true,false,false] := by
  simp only [root_label,center,Output.tag,Clear.Order.Layout.spine,Clear.Order.Layout.encode,ite_true]
  rfl

#print axioms report_time
end TriangleTree.Book.Jacket.Repaired.Transfer
end
