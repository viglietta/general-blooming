import SolverProductApply
import SolverFanShadow
import SolverBookOutputWriter
import SolverBookGlide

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

def basis (i : Fin 4) : V :=
  ⟨if i=0 then 1 else 0,if i=1 then 1 else 0,if i=2 then 1 else 0⟩

def entry (p : V) (i : Fin 4) := if i=0 then p.x else if i=1 then p.y else p.z

def table (F : Placement) (i : Fin 4) := point (F.f (coords (basis i)))

def matrix (F : Placement) : Mat := fun i j =>
  if j=3 then entry (table F 3) i else entry (table F j) i - entry (table F 3) i

def combine (h : Fin 4 → Point) (p : V) := mix3
    (mix3 (h 3) (h 0) (2*p.x))
    (mix3 (mix3 (h 3) (h 1) (4*p.y)) (mix3 (h 3) (h 2) (4*p.z)) (1/2)) (1/2)

theorem reconstruct (p : V) : combine (fun i => coords (basis i)) p = coords p := by
  ext <;> simp [combine,mix3,coords,basis] <;> ring

theorem affine_basis (F : Placement) (p : V) :
    F.f (coords p) = combine (fun i => F.f (coords (basis i))) p := by
  conv => lhs; rw [← reconstruct p]
  simp only [combine,F.affine]

theorem matrix_action (F : Placement) (p : V) : act (matrix F) p = point (F.f (coords p)) := by
  rw [affine_basis]
  ext <;> simp [act,coord,matrix,entry,table,point,combine,mix3] <;> ring

theorem read_basis (s : Ω → Word) (i : Fin 4) : VectorData s (fun _ => basis i) := by
  fin_cases i
  · exact ⟨Scalar.one _,Scalar.zero _,Scalar.zero _⟩
  · exact ⟨Scalar.zero _,Scalar.one _,Scalar.zero _⟩
  · exact ⟨Scalar.zero _,Scalar.zero _,Scalar.one _⟩
  exact ⟨Scalar.zero _,Scalar.zero _,Scalar.zero _⟩

theorem read_entry (w : VectorData s p) (i : Fin 4) :
    Scalar s (fun x => entry (p x) i) := by
  fin_cases i
  · exact w.fst
  · exact w.snd
  · exact w.thd
  exact w.thd

theorem read_matrix {F : Ω → Placement}
    (h : ∀ j, VectorData s (fun x => table (F x) j)) (i j : Fin 4) :
    Scalar s (fun x => matrix (F x) i j) := by
  by_cases e : j = 3
  · simp only [matrix,ite_eq_left e]
    exact read_entry (h 3) i
  simp only [matrix,ite_eq_right e]
  exact (read_entry (h j) i).sub (read_entry (h 3) i)

structure AxisData (s : Ω → Word) (a b : Ω → V) (u : Ω → Spin) : Prop where
  direction : VectorData s a
  origin : VectorData s b
  first : Scalar s (fun x => (u x).1)
  second : Scalar s (fun x => (u x).2)
  valid : ∀ x, Spin.valid (a x) (u x)

theorem AxisData.step {a b : Ω → V} {u : Ω → Spin} (h : AxisData s a b u) (i j : Fin 4) :
    Scalar s (fun x => matrix (rotation (a x) (b x) (u x) (h.valid x)) i j) := by
  apply read_matrix
  intro k
  exact h.origin.plus (h.direction.rotate ((read_basis s k).minus h.origin) h.first h.second)

theorem folded {α : Type} (d o : α → V) (z : α → Spin)
    (v : ∀ i, Spin.valid (d i) (z i)) (l : List α) (p : V) :
    l.reverse.foldl (fun q i => act (matrix (rotation (d i) (o i) (z i) (v i))) q) p =
      orbit d o z l p := by
  unfold orbit
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons,List.foldl_append,ih,List.foldl_cons,List.foldl_nil,
      matrix_action,List.foldr_cons]
    rfl

structure Paths (s : Ω → Word) (c : ∀ x, J x → Word) (l : ∀ x, List (J x))
    (d o : ∀ x, J x → V) (z : ∀ x, J x → Spin) : Prop where
  order : Computes s (fun x => encodeList ((l x).reverse.map (c x)))
  axis : AxisData (Computes.extend s c) (fun y => d y.1 y.2)
    (fun y => o y.1 y.2) (fun y => z y.1 y.2)

namespace Paths
variable (h : Paths s c l d o z)

theorem valid (x : Ω) (i : J x) (h : Paths s c l d o z) : Spin.valid (d x i) (z x i) :=
  h.axis.valid ⟨x,i⟩

def pose (h : Paths s c l d o z) (x : Ω) :=
  chain Clear.unaltered (d x) (o x) (z x) (fun i => h.valid x i) (l x)

include h

theorem apply_point (m : VectorData s p) :
    VectorData s (fun x => point ((h.pose x).f (coords (p x)))) := by
  let f := fun x i => matrix (rotation (d x i) (o x i) (z x i) (h.valid x i))
  have k := matrix_run (l:=fun x => (l x).reverse) (c:=c) f h.order h.axis.step m
  have e : (fun x => (l x).reverse.foldl (fun q i => act (f x i) q) (p x)) =
      (fun x => point ((h.pose x).f (coords (p x)))) := by
    funext x
    unfold f pose
    rw [folded,chain_eq]
    rfl
  rw [← e]
  exact k

theorem apply_face {b : Ω → Face} (m : PageData s b) :
    PageData s (fun x => transport (h.pose x) (b x)) :=
  ⟨h.apply_point m.apex,h.apply_point m.lo,h.apply_point m.hi⟩

#print axioms apply_point
#print axioms apply_face
end Paths
end TriangleTree.Book.Development
