import SolverFanPlanPin
import SolverWingItinerary

noncomputable section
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

variable {J : Type} {W cost : ℝ} {P : Blade.Joint.Plan a b J W cost}

structure ShadowPage (P : Blade.Joint.Plan a b J W cost)
    (C : Balance.Chain n) (d : SaddleKin.Side) (r : ℝ)
    (e : X ≃ Fin n) (axis origin : X → V) (A : Entry a) (input : X → ℝ) where
  parent : Cut n → List J
  child : Cut n → List J
  edge : X → List J
  blade : X → List J
  joint : ∀ j, P.Joins A (parent j) (child j)
    (supportAxis C d r j).d (supportAxis C d r j).o (0,0)
  path : ∀ i, Itinerary parent child [] (incoming e i) (edge i)
  mount : ∀ i, P.Joins A (edge i) (blade i) (axis i) (origin i)
    (Spin.dial (axis i) (r^27/2) (input i))

namespace ShadowPage

def along (positions : Fin n → List J) (head : ∀ p, positions (Strip.root p) = [])
    (blade : X → List J)
    (joint : ∀ j, P.Joins A (positions (Strip.before j)) (positions (Strip.after j))
      (supportAxis C d r j).d (supportAxis C d r j).o (0,0))
    (mount : ∀ i, P.Joins A (positions (Strip.station (e i))) (blade i) (axis i) (origin i)
      (Spin.dial (axis i) (r^27/2) (input i))) :
    ShadowPage P C d r e axis origin A input where
  parent := positions ∘ Strip.before
  child := positions ∘ Strip.after
  edge i := positions (Strip.station (e i))
  blade := blade
  joint := joint
  path i := by
    have k := Strip.itinerary e positions i
    rw [head] at k
    exact k
  mount := mount

def read (B : ShadowPage P C d r e axis origin A input)
    (h : Corners D j a b) (M : FiniteDrawing.Motion D rule) :
    PageSystem C d r e axis origin (h.frame M A) Blade.Joint.zero input where
  parent := P.pose h M A ∘ B.parent
  child := P.pose h M A ∘ B.child
  edge := P.pose h M A ∘ B.edge
  blade := P.pose h M A ∘ B.blade
  joint q := P.pin h M (B.joint q)
  path i := P.route h M A (B.path i)
  mount i := P.pin h M (B.mount i)

#print axioms read
end ShadowPage
end TriangleTree.Crossing
