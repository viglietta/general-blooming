import SolverWingLayer
import SolverWingAxis
import SolverFanJointPage

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Balance.Zigzag Book.Attach
namespace Strip
variable {n : ℕ} {X : Type} [DecidableEq X] (e : X ≃ Fin n)

open Blade.Joint (Entry Corner Segment)
open SaddleKin (V Side coords)
open SaddleShell (Placement)
variable {ι : Type} {r : ℝ} {a b : ι → Face} {C : Balance.Chain n} {d : Side}

structure Sheet (b : ι → Face) (C : Balance.Chain n) (d : Side) (r : ℝ)
    (g : Fin n → Entry a) where
  start : Placement
  stop : Placement
  folded : ∀ i, (g i).start = start
  flat : ∀ i, b (g i).label = transport stop (g i).model
  corner : ∀ i p, carries i p → ∃ c : Corner, c.get (g i).model = coords (vertex C d r p)

namespace Sheet
variable {g : Fin n → Entry a} (s : Sheet b C d r g)
include s

theorem diagonal_ends (h : 0 < r) (j : Cut n) :
    Segment (g (before j)).model (g (after j)).model
      (supportAxis C d r j).d (supportAxis C d r j).o := by
  obtain ⟨x,y,ne,l,t⟩ := chord C d h j
  obtain ⟨⟨al,bl⟩,at',bt⟩ := diagonal j
  obtain ⟨u,e⟩ := s.corner _ _ al
  obtain ⟨v,f⟩ := s.corner _ _ bl
  obtain ⟨w,k⟩ := s.corner _ _ at'
  obtain ⟨z,m⟩ := s.corner _ _ bt
  exact ⟨x,y,ne,⟨u,v,e.trans l,f.trans l⟩,⟨w,z,k.trans t,m.trans t⟩⟩

theorem bound (h : 0 < r) (j : Cut n) :
    Blade.Joint.Bound b (g (before j)) (g (after j))
      (supportAxis C d r j).d (supportAxis C d r j).o (0,0) :=
  (s.diagonal_ends h j).still (s.flat _) (s.flat _)
    ((s.folded _).trans (s.folded _).symm)

theorem mount {i : Fin n} {f : Entry a} {u o : V} {v : ℝ}
    (endpoints : ∃ x y : ℝ, x ≠ y ∧
      coords (vertex C d r i.val) = Blade.Joint.line u o x ∧
      coords (vertex C d r (i.val+1)) = Blade.Joint.line u o y)
    (low : ∃ c : Corner, c.get f.model = coords (vertex C d r i.val))
    (high : ∃ c : Corner, c.get f.model = coords (vertex C d r (i.val+1)))
    (last : ∀ q, q = coords (vertex C d r i.val) ∨ q = coords (vertex C d r (i.val+1)) →
      ∀ c : Corner, c.get f.model = q → c.get (b f.label) = s.stop.f q)
    (init : f.start = compose s.start (rollPlace u o (r^27*v/2))) :
    Blade.Joint.Bound b (g (station i)) f u o (FreeNet.Spin.dial u (r^27/2) v) := by
  obtain ⟨x,y,ne,l,t⟩ := endpoints
  obtain ⟨j,w⟩ := low
  obtain ⟨k,z⟩ := high
  obtain ⟨p,m⟩ := s.corner _ _ (attachment i).1
  obtain ⟨q,h⟩ := s.corner _ _ (attachment i).2
  refine ⟨⟨x,y,ne,⟨p,j,m.trans l,w.trans l,?_⟩,⟨q,k,h.trans t,z.trans t,?_⟩⟩,?_⟩
  · rw [s.flat,Corner.placed,m]
    exact (last _ (.inl rfl) j w).symm
  · rw [s.flat,Corner.placed,h]
    exact (last _ (.inr rfl) k z).symm
  intro x
  rw [init,s.folded,show r^27*v/2 = r^27/2*v by ring]
  rfl

def plan (s : Sheet b C d r g) (h : 0 < r) (p : 0 < n)
    (f : X → Entry a) (u o : X → V) (v : X → ℝ)
    (mounts : ∀ i, Blade.Joint.Bound b (g (station (e i))) (f i)
      (u i) (o i) (FreeNet.Spin.dial (u i) (r^27/2) (v i))) :
    PagePlan b C d r e u o (g (root p)) v where
  parent := g ∘ before
  child := g ∘ after
  edge i := g (station (e i))
  blade := f
  joint := s.bound h
  path := itinerary e g
  mount := mounts

#print axioms mount
#print axioms plan
end Sheet
end Strip
end TriangleTree.Crossing
