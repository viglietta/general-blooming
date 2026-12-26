import IntegerTriangleFileSemantic
import IntegerTriangleFileArithmetic
import GridTimeList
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

theorem packed {A : X → Type} {B : Type} {l : ∀ x, List (A x)} {c : ∀ x, A x → Word}
    (g : B → Word) (f : ∀ x, A x → B)
    (a : Computes s (fun x => FiniteDrawing.Binary.pack (c x) (l x)))
    (b : Computes (Computes.extend s c) (fun y => g (f y.1 y.2))) :
    Computes s (fun x => FiniteDrawing.Binary.pack g ((l x).map (f x))) := by
  apply (Computes.many (c:=c) (l:=l) (fun x i => pairWords (g (f x i)) []) a
    (b.pair (Computes.const _ []))).change
  intro x
  exact PairedInteger.pack_rows (l x) (f x) g

variable {ι α : X → Type} {P : ∀ x, Growth.Patch (ι x) (α x)} {D : ∀ x, Diagram (P x)}
    {c : ∀ x, ι x → Word} {q : ∀ x, ι x → Corner → V} {n : ∀ x, ι x → V}
    {p : ∀ x, List (ι x)}

structure Table (s : X → Word) (c : ∀ x, ι x → Word)
    (q : ∀ x, ι x → Corner → V) (n : ∀ x, ι x → V) : Prop where
  corners : TripleRead (Computes.extend s c) (fun y => q y.1 y.2)
  normal : VecQ (Computes.extend s c) (fun y => n y.1 y.2)

def Match (D : ∀ x, Diagram (P x)) (q : ∀ x, ι x → Corner → V) :=
  ∀ x i, (D x).tests i = grid (q x) i (Diagram.base (P x).toRooted i)

theorem block_time (p : Address.Parents s c (fun x => (P x).toRooted))
    (t : Table s c q n) (e : Match D q) :
    Computes (Computes.extend s c) (fun y => matrixCode (block (D y.1) (q y.1) (n y.1) y.2)) := by
  let parent := fun y : Sigma ι => (⟨y.1,Diagram.base (P y.1).toRooted y.2⟩ : Sigma ι)
  have d : Computes (Computes.extend s c)
      (fun y => Computes.extend s c (parent y)) := by
    apply ((Computes.outer s c).pair (p.root.choose (Computes.inner s c) p.above)).change
    rintro ⟨x,i⟩
    by_cases h : i = (P x).root
    · simp [parent,Diagram.base,Computes.extend,h]
    simp [parent,Diagram.base,Computes.extend,h]
  have u : TripleRead (Computes.extend s c) (fun y => q y.1 (Diagram.base (P y.1).toRooted y.2)) :=
    fun j => (t.corners j).lift parent d
  have v : VecQ (Computes.extend s c) (fun y => n y.1 (Diagram.base (P y.1).toRooted y.2)) :=
    t.normal.lift parent d
  have b : BitsRead (Computes.extend s c) (fun y => (D y.1).tests y.2) := by
    intro z
    apply (equal_vec (t.corners z.1) (u z.2)).change
    intro x
    dsimp only
    rw [e x.1 x.2]
    rfl
  exact transitions b (sorted b (fun m => (Reader.order m).2) u v)
    (sorted b (fun m => (Reader.order m).1) t.corners t.normal)

theorem path_time
    (p : Computes (Computes.extend s c)
      (fun y => FiniteDrawing.Binary.pack (c y.1) (climb (P y.1).toRooted y.2)))
    (t : Computes (Computes.extend s c)
      (fun y => matrixCode (block (D y.1) (q y.1) (n y.1) y.2))) :
    Computes (Computes.extend s c)
      (fun y => FiniteDrawing.Binary.pack matrixCode (path (D y.1) (q y.1) (n y.1) y.2)) := by
  let z := fun y : Sigma ι => c y.1
  let j := fun y : Sigma (fun y : Sigma ι => ι y.1) => (⟨y.1.1,y.2⟩ : Sigma ι)
  have u := ((Computes.outer s c).weaken z).pair (Computes.inner (Computes.extend s c) z)
  exact packed (A:=fun y : Sigma ι => ι y.1) (c:=z) (l:=fun y => climb (P y.1).toRooted y.2)
    matrixCode (fun y => block (D y.1) (q y.1) (n y.1)) p (t.lift j u)

theorem root_time {r : ∀ x, ι x} (a : Computes s (fun x => c x (r x))) (t : Table s c q n) :
    TripleRead s (fun x => q x (r x)) ∧ VecQ s (fun x => n x (r x)) := by
  let j := fun x => (⟨x,r x⟩ : Sigma ι)
  have v := (Computes.source s).pair a
  exact ⟨fun z => (t.corners z).lift j v, t.normal.lift j v⟩

#print axioms block_time
end TriangleTree.Book.Jacket.Repaired.Transfer
end
