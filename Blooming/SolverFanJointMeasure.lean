import SolverFanJointRebase

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleShell (Point Placement sqDist)
open Book.Spine (size metric)
open Crossing (transport)

variable {ι U : Type} [TopologicalSpace U] {m : ℕ}
    {f : Fin (m+1) → Face} {D : Chain m}

theorem reverse_length (x y : Point) : sqDist x y = sqDist y x := by
  unfold sqDist
  ring

theorem SameLengths.size_eq {a b : Face} (h : SameLengths a b) : size a = size b := by
  rw [metric,metric,reverse_length a.lo,reverse_length a.apex,
    reverse_length b.lo,reverse_length b.apex,h.base,h.hi,h.lo]

theorem SameLengths.trans {a b c : Face} (h : SameLengths a b) (k : SameLengths b c) :
    SameLengths a c := ⟨h.hi.trans k.hi,h.base.trans k.base,h.lo.trans k.lo⟩

theorem SameLengths.symm {a b : Face} (h : SameLengths a b) : SameLengths b a :=
  ⟨h.hi.symm,h.base.symm,h.lo.symm⟩

structure Linked (f : Fin (m+1) → Face) : Prop where
  apex : ∀ j : Fin m, (f j.succ).apex = (f j.castSucc).apex
  spoke : ∀ j : Fin m, (f j.succ).lo = (f j.castSucc).hi

theorem Linked.root (h : Linked f) (i : Fin (m+1)) :
    (f i).apex = (f 0).apex := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih => exact (h.apex j).trans ih

def Linked.chain (h : Linked f) (D : Chain m) (d : ∀ i, SameLengths (f i) (D.face i)) :
    Chain m where
  face := f
  fixed := h.root
  joined := h.spoke
  proper i := by rw [(d i).size_eq]; exact D.proper i

theorem isometric {C D : Chain m} (d : ∀ i, SameLengths (C.face i) (D.face i)) :
    Isometric C.pose D.pose :=
  C.isometric D (fun i => (d i).hi) (fun i => (d i).base) (d 0).lo

theorem Linked.isometric (h : Linked f) (D : Chain m) (d : ∀ i, SameLengths (f i) (D.face i)) :
    Isometric (h.chain D d).pose D.pose :=
  Joint.isometric (C := h.chain D d) (D := D) d

theorem moving_chain {C : U → Chain m}
    (h : ∀ i, Book.Spine.Moving fun x => (C x).face i) :
    Moving fun x => (C x).pose :=
  Chain.moving C (fun i => (h i).apex) (fun i => (h i).lo) (fun i => (h i).hi)

theorem measured {C : U → Chain m} {F : U → ι → Face} {addr : Fin (m+1) → ι}
    (face : ∀ x i, (C x).face i = F x (addr i))
    (h : ∀ j, Book.Spine.Moving fun x => F x j) : Moving fun x => (C x).pose := by
  apply moving_chain
  intro i
  simp_rw [face]
  exact h _

#print axioms Linked.isometric
#print axioms measured
end TriangleTree.Blade.Joint
