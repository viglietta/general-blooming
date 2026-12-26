import SolverFanJointEntry
import SolverWingPageSystem

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleKin (V coords)
open FreeNet (Spin)
open Crossing (Pin Route)
variable {ι α : Type} {a b : ι → Face} {D : FiniteDrawing.Data α}
    {r : SaddleShell.ContactPolicy} {j : ι → α}
    (h : Corners D j a b) (M : FiniteDrawing.Motion D r)

theorem Corners.pin {e f : Entry a} {d o : V} {z : Spin} (k : Bound b e f d o z) :
    Pin (h.frame M e) (h.frame M f) d o zero z := by
  refine ⟨h.cont M e,h.cont M f,?_,?_⟩
  · obtain ⟨t,u,ne,p,q⟩ := k.along
    have init (s : ℝ) : e.start.f (line d o s) = f.start.f (line d o s) := by
      have R := k.origin (SaddleKin.add o (SaddleKin.sm s d))
      rw [spin_fixed] at R
      exact R.symm
    exact ⟨t,u,ne,h.seam M p (init t),h.seam M q (init u)⟩
  intro y
  rw [h.origin,h.origin]
  exact k.origin y

theorem Corners.route {J : Type} {P Q : J → Entry a} {A B : Entry a} {l : List J}
    (k : Itinerary P Q A l B) :
    Route (h.frame M ∘ P) (h.frame M ∘ Q) (h.frame M A) l (h.frame M B) := by
  induction k with
  | done => exact .done
  | next _ ih => exact .next ih

end TriangleTree.Blade.Joint

namespace TriangleTree.Crossing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing Book.Attach Balance.Zigzag
open Blade.Joint (Corners Entry Itinerary)
open SaddleKin (V)
open scoped Classical
set_option synthInstance.maxSize 512

variable {ι α : Type} {a b : ι → Face} {D : FiniteDrawing.Data α}
    {rule : SaddleShell.ContactPolicy} {j : ι → α}
    {n : ℕ} {C : Balance.Chain n} {d : SaddleKin.Side} {r : ℝ}
    {X : Type} [DecidableEq X] {e : X ≃ Fin n}
    {axis origin : X → V} {A : Entry a} {input : X → ℝ}

structure PagePlan (b : ι → Face) (C : Balance.Chain n) (d : SaddleKin.Side) (r : ℝ)
    (e : X ≃ Fin n) (axis origin : X → V) (A : Entry a) (input : X → ℝ) where
  parent : Cut n → Entry a
  child : Cut n → Entry a
  edge : X → Entry a
  blade : X → Entry a
  joint : ∀ j, Blade.Joint.Bound b (parent j) (child j)
    (supportAxis C d r j).d (supportAxis C d r j).o (0,0)
  path : ∀ i, Itinerary parent child A (incoming e i) (edge i)
  mount : ∀ i, Blade.Joint.Bound b (edge i) (blade i) (axis i) (origin i)
    (Spin.dial (axis i) (r^27/2) (input i))

def PagePlan.read (B : PagePlan b C d r e axis origin A input)
    (h : Corners D j a b) (M : FiniteDrawing.Motion D rule) :
    PageSystem C d r e axis origin (h.frame M A) Blade.Joint.zero input where
  parent := h.frame M ∘ B.parent
  child := h.frame M ∘ B.child
  edge := h.frame M ∘ B.edge
  blade := h.frame M ∘ B.blade
  joint q := h.pin M (B.joint q)
  path i := h.route M (B.path i)
  mount i := h.pin M (B.mount i)

#print axioms PagePlan.read
end TriangleTree.Crossing
