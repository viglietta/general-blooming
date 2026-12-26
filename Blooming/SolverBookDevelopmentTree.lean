import SolverBookDevelopmentJoint
import SolverTreePins

noncomputable section
namespace TriangleTree.Book.Development
open Growth (Rooted Patch)
open FreeNet (Spin turnAt)
open SaddleKin (point coords V)
open SaddleShell (Placement Point)
open Blade.Joint (chain chain_eq shadow shadow_eq rotation chain_cont ContinuousAtPoints)
open Crossing (transport)
open scoped Classical
set_option maxHeartbeats 195000
set_option synthInstance.maxSize 512
variable {ι α : Type} {T : Rooted ι} {P : Patch ι α} {i j : ι}

def climb (T : Rooted ι) (i : ι) : List ι :=
  if i = T.root then [] else i :: climb T (T.parent i)
termination_by T.rank i
decreasing_by exact T.drops i (by assumption)

def descend (T : Rooted ι) (i : ι) := (climb T i).reverse

theorem at_root (T : Rooted ι) : descend T T.root = [] := by
  rw [descend,climb,ite_eq_left rfl,List.reverse_nil]

theorem at_child (h : i ≠ T.root) :
    descend T i = descend T (T.parent i) ++ [i] := by
  rw [descend,climb,ite_eq_right h,List.reverse_cons]
  rfl

theorem depth (T : Rooted ι) (i : ι) : (descend T i).length ≤ T.rank i := by
  by_cases h : i = T.root
  · rw [h,at_root,List.length_nil]
    exact Nat.zero_le _
  rw [at_child h,List.length_append,List.length_singleton]
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (depth T (T.parent i)) (T.drops i h))
termination_by T.rank i
decreasing_by exact T.drops i h

structure Linkage (T : Rooted ι) where
  upper : ι → Face
  lower : ι → Face
  joints : ∀ j, Joint (upper j) (lower j)

namespace Linkage
variable (L : Linkage T)

def d (i : ι) := axis (L.upper i)
def o (i : ι) := origin (L.upper i)

def goal (i : ι) := flatten (L.upper i) (L.lower i)

theorem finish (i : ι) : FreeNet.Spin.valid (L.d i) (L.goal i) :=
  (L.joints i).valid

def placed (z : ι → Spin) (v : ∀ i, FreeNet.Spin.valid (L.d i) (z i)) (i : ι) :=
  chain Clear.unaltered L.d L.o z v (descend T i)

variable {z : ι → Spin} (v : ∀ i, FreeNet.Spin.valid (L.d i) (z i))

theorem root : L.placed z v T.root = Clear.unaltered := by
  rw [placed,at_root]
  rfl

theorem parent (h : i ≠ T.root) : L.placed z v i =
    shadow (L.placed z v (T.parent i)) (L.d i) (L.o i) (z i) (v i) := by
  rw [placed,at_child h,chain,List.foldl_append]
  rfl

theorem keep (h : i ≠ T.root) {p : Point}
    (k : p = (L.upper i).lo ∨ p = (L.upper i).hi) :
    (L.placed z v i).f p = (L.placed z v (T.parent i)).f p := by
  rw [L.parent v h]
  have u (t : ℝ) := Blade.Joint.spin_fixed (L.d i) (L.o i) (z i) t
  have a : ∃ t : ℝ, coords (SaddleKin.add (L.o i) (SaddleKin.sm t (L.d i))) = p := by
    rcases k with rfl|rfl
    · refine ⟨1,?_⟩
      ext <;> simp [o,d,origin,axis,Spine.edge,SaddleKin.add,SaddleKin.sm,point,coords]
    refine ⟨0,?_⟩
    ext <;> simp [o,origin,SaddleKin.add,SaddleKin.sm,point,coords]
  obtain ⟨t,e⟩ := a
  rw [← e,shadow_eq,u]
  rfl

theorem opened {U : Type} [TopologicalSpace U] (b : ι → U → Spin)
    (c : ∀ i, Continuous (b i)) (w : ∀ i x, FreeNet.Spin.valid (L.d i) (b i x)) (i : ι) :
    ContinuousAtPoints (fun x => L.placed (fun j => b j x) (fun j => w j x) i) :=
  chain_cont (P:=fun _ => Clear.unaltered) (fun _ => continuous_const) L.d L.o c w (descend T i)

theorem begin_at (a : ∀ j, z j = 0) (i : ι) (p : Point) : (L.placed z v i).f p = p := by
  by_cases h : i = T.root
  · rw [h,L.root v]
    rfl
  rw [L.parent v h]
  change (L.placed z v (T.parent i)).f (coords (turnAt (L.d i) (z i) (L.o i) (point p))) = _
  rw [begin_at a (T.parent i) _,a i]
  ext <;> simp [turnAt,SaddleKin.transform,SaddleKin.sm,SaddleKin.add,SaddleKin.sub,point,coords]
termination_by T.rank i
decreasing_by exact T.drops i h

end Linkage

structure Pins (P : Patch ι α) (L : Linkage P.toRooted) (p : α → Point) : Prop where
  edge : ∀ i, i ≠ P.root → ∀ x ∈ P.corners i ∩ P.corners (P.parent i),
    p x = (L.upper i).lo ∨ p x = (L.upper i).hi

namespace Pins
variable {L : Linkage P.toRooted} {p : α → Point} {z : ι → Spin}
    (h : Pins P L p) (v : ∀ i, FreeNet.Spin.valid (L.d i) (z i))

include h in
theorem agree {x : α} (a : x ∈ P.corners i) (b : x ∈ P.corners j) :
    (L.placed z v i).f (p x) = (L.placed z v j).f (p x) := by
  have one {u w : ι} (g : P.pin x u w) :
      (L.placed z v u).f (p x) = (L.placed z v w).f (p x) := by
    rcases g with ⟨(⟨e,rfl⟩|⟨e,rfl⟩),c,d⟩
    · exact L.keep v e (h.edge _ e x ⟨c,d⟩)
    exact (L.keep v e (h.edge _ e x ⟨d,c⟩)).symm
  have g := P.linked i j a b
  clear a b
  induction g with
  | refl => rfl
  | tail _ k ih => exact ih.trans (one k)
end Pins

#print axioms Pins.agree
#print axioms Linkage.begin_at
end TriangleTree.Book.Development
