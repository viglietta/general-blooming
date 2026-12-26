import SolverFanJointShared
import SolverFanJointExtract
import SolverBookRodrigues

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleShell (Point Placement)
open SaddleKin (V coords)
open Crossing (transport)
open FreeNet (Spin turnAt)

inductive Itinerary {J T : Type} (P Q : J → T) : T → List J → T → Prop
  | done {A} : Itinerary P Q A [] A
  | next {j l A} : Itinerary P Q (Q j) l A → Itinerary P Q (P j) (j::l) A

theorem Itinerary.map {J T T' : Type} {P Q : J → T} {A B : T} {l : List J}
    (h : Itinerary P Q A l B) (f : T → T') : Itinerary (f ∘ P) (f ∘ Q) (f A) l (f B) := by
  induction h with
  | done => exact .done
  | next _ ih => exact .next ih

variable {ι α : Type} {a b : ι → Face}

structure Entry (a : ι → Face) where
  label : ι
  model : Face
  start : Placement
  home : transport start model = a label

def Shared (b : ι → Face) (e f : Entry a) (p : Point) : Prop :=
  ∃ c d : Corner, c.get e.model = p ∧ d.get f.model = p ∧
    c.get (b e.label) = d.get (b f.label)

structure Bound (b : ι → Face) (e f : Entry a) (d o : V) (z : Spin) : Prop where
  along : ∃ t u : ℝ, t ≠ u ∧ Shared b e f (line d o t) ∧ Shared b e f (line d o u)
  origin : ∀ q : V, f.start.f (coords q) = e.start.f (coords (turnAt d z o q))

def Ends (x y : Face) (p : Point) : Prop :=
  ∃ c d : Corner, c.get x = p ∧ d.get y = p

def Segment (x y : Face) (d o : V) : Prop :=
  ∃ t u : ℝ, t ≠ u ∧ Ends x y (line d o t) ∧ Ends x y (line d o u)

section
variable {e f : Entry a} {P : Placement} {d o : V}

theorem Ends.shared {p : Point} (k : Ends e.model f.model p)
    (x : b e.label = transport P e.model) (y : b f.label = transport P f.model) :
    Shared b e f p := by
  obtain ⟨c,d,h,l⟩ := k
  exact ⟨c,d,h,l,by rw [x,y,Corner.placed,Corner.placed,h,l]⟩

theorem Segment.bound {z : Spin} (k : Segment e.model f.model d o)
    (x : b e.label = transport P e.model) (y : b f.label = transport P f.model)
    (u : ∀ q, f.start.f (coords q) = e.start.f (coords (turnAt d z o q))) :
    Bound b e f d o z := by
  obtain ⟨s,t,v,h,l⟩ := k
  exact ⟨⟨s,t,v,h.shared x y,l.shared x y⟩,u⟩

theorem Segment.still (k : Segment e.model f.model d o)
    (x : b e.label = transport P e.model) (y : b f.label = transport P f.model)
    (u : f.start = e.start) : Bound b e f d o (0,0) := by
  apply k.bound x y
  intro q
  have r : turnAt d (0,0) o q = q := by
    ext <;> simp only [turnAt,SaddleKin.transform,SaddleKin.add,SaddleKin.sub,SaddleKin.sm] <;> ring
  rw [u,r]

theorem Segment.roll {r v : ℝ} (k : Segment e.model f.model d o)
    (x : b e.label = transport P e.model) (y : b f.label = transport P f.model)
    (u : f.start = Book.Attach.compose e.start (Book.Attach.rollPlace d o (r^27*v/2))) :
    Bound b e f d o (FreeNet.Spin.dial d (r^27/2) v) := by
  apply k.bound x y
  intro q
  rw [u,show r^27*v/2 = r^27/2*v by ring]
  rfl

end

theorem spin_fixed (d o : V) (z : Spin) (u : ℝ) :
    coords (turnAt d z o (SaddleKin.add o (SaddleKin.sm u d))) = line d o u := by
  unfold line
  apply congrArg coords
  ext <;> simp only [turnAt,SaddleKin.transform,SaddleKin.cross,SaddleKin.add,
    SaddleKin.sub,SaddleKin.sm] <;> ring

namespace Corners
variable {D : FiniteDrawing.Data α} {r : SaddleShell.ContactPolicy}
    {j : ι → α} (h : Corners D j a b) (M : FiniteDrawing.Motion D r)

def frame (e : Entry a) := (h.placement M e.label e.home).choose

theorem cont (e : Entry a) : ContinuousAtPoints (h.frame M e) :=
  (h.placement M e.label e.home).choose_spec.1

theorem origin (e : Entry a) : h.frame M e zero = e.start :=
  (h.placement M e.label e.home).choose_spec.2.1

theorem located (e : Entry a) (x : Time) :
    World M j a x e.label = transport (h.frame M e x) e.model :=
  ((h.placement M e.label e.home).choose_spec.2.2 x).symm

theorem seam {e f : Entry a} {p : Point} (u : Shared b e f p)
    (initial : e.start.f p = f.start.f p) (x : Time) :
    (h.frame M e x).f p = (h.frame M f x).f p := by
  obtain ⟨c,d,v,w,z⟩ := u
  have init : c.get (a e.label) = d.get (a f.label) := by
    rw [← e.home,← f.home,Corner.placed,Corner.placed,v,w,initial]
  have g := h.shared M c d init z x
  rw [h.located M e,h.located M f,Corner.placed,Corner.placed,v,w] at g
  exact g

#print axioms seam
end Corners
end TriangleTree.Blade.Joint
