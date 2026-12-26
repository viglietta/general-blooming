import SolverFanJointWorld

noncomputable section
namespace TriangleTree.Blade.Joint
open FiniteDrawing
open SaddleShell (Point Placement ContactPolicy)
open Crossing (transport)
variable {ι α : Type} {D : Data α} {r : ContactPolicy}
    {j : ι → α} {a b : ι → Face}

inductive Corner
  | apex | lo | hi

def Corner.get (c : Corner) (f : Face) : Point :=
  match c with
  | .apex => f.apex
  | .lo => f.lo
  | .hi => f.hi

theorem Corner.placed (c : Corner) (P : Placement) (f : Face) :
    c.get (transport P f) = P.f (c.get f) := by cases c <;> rfl

theorem Corner.sent (c : Corner) (M : Motion D r) (x : Time) (i : ι) :
    c.get (World M j a x i) = M.send (j i) (c.get (a i)) x := by cases c <;> rfl

namespace Corners
variable (h : Corners D j a b) (M : Motion D r)
include h

theorem present (c : Corner) (i : ι) : (c.get (a i),c.get (b i)) ∈ D (j i) := by
  cases c
  · exact h.apex i
  · exact h.lo i
  exact h.hi i

theorem shared {i k : ι} (c d : Corner)
    (init : c.get (a i) = d.get (a k)) (stop : c.get (b i) = d.get (b k))
    (x : Time) : c.get (World M j a x i) = d.get (World M j a x k) := by
  have u : M.send (j i) (c.get (a i)) 4 = c.get (b i) := M.finish _ _ (h.present c i)
  have v : M.send (j k) (d.get (a k)) 4 = d.get (b k) := M.finish _ _ (h.present d k)
  have p := in_polygon (h.present c i)
  rw [Corner.sent,Corner.sent,init]
  rw [init] at p u
  exact M.retains _ _ _ p (in_polygon (h.present d k)) (u.trans (stop.trans v.symm)) _ x.property

theorem linked {m : ℕ} (addr : Fin (m+1) → ι)
    (A : Linked fun l => a (addr l)) (B : Linked fun l => b (addr l)) (x : Time) :
    Linked fun l => World M j a x (addr l) := by
  constructor
  · exact fun i => h.shared M (i := addr i.succ) (k := addr i.castSucc)
      .apex .apex (A.apex i) (B.apex i) x
  exact fun i => h.shared M (i := addr i.succ) (k := addr i.castSucc)
    .lo .hi (A.spoke i) (B.spoke i) x

theorem placement (i : ι) {L : Placement} {g : Face} (p : transport L g = a i) :
    ∃ E : Time → Placement, ContinuousAtPoints E ∧ E zero = L ∧
      ∀ x, transport (E x) g = World M j a x i :=
  Joint.lift (h.moving M i) (fun x => (h.lengths M x i).trans (same_lengths p))
    (p.trans (h.start M i).symm)

#print axioms placement
#print axioms linked
end Corners
end TriangleTree.Blade.Joint
