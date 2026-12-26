import SolverFanPlanPin
import SolverFanPlanDisplay

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleKin (V coords)
open SaddleShell (Point Placement)
open FreeNet (Spin turnAt)
open Error (Close allowance slope)
set_option maxHeartbeats 340000

variable {ι α : Type} {a b : ι → Face} {D : FiniteDrawing.Data α}
    {rule : SaddleShell.ContactPolicy} {j : ι → α}
    {e f : Entry a} {d o : V} {z : Spin} {W cost : ℝ}

variable {J : Type}
open Crossing (transport)
namespace Plan
variable {P : Plan a b J W cost} (h : Corners D j a b) (M : FiniteDrawing.Motion D rule)
    {δ : ℝ} {u : P.Display δ} {m : ℕ} {root : Entry a}
    {base : List J} {C : Chain m} {i : Fin (m+1) → ι}

structure Fan (u : P.Display δ) (root : Entry a) (base : List J)
    (C : Chain m) (i : Fin (m+1) → ι) where
  path : Fin (m+1) → List J
  root_path : path 0 = base
  seen : ∀ k, u.item (i k) = some ⟨root,path k,C.face k⟩
  beginAt : ∀ k, P.initial root (path k) = P.initial root base
  apex : ∀ k : Fin m, P.Keeps (path k.castSucc) (path k.succ) (C.face k.succ).apex
  spoke : ∀ k : Fin m, P.Keeps (path k.castSucc) (path k.succ) (C.face k.succ).lo

namespace Fan
variable (F : Fan u root base C i)

theorem placed (x : Time) (k : Fin (m+1)) :
    u.screen h M x (i k) = transport (P.pose h M root (F.path k) x) (C.face k) :=
  u.show_at h M (F.seen k) x

include F in
theorem first (x : Time) :
    u.screen h M x (i 0) = transport (P.pose h M root base x) (C.face 0) := by
  rw [F.placed h M,F.root_path]

include F in
theorem initial (k : Fin (m+1)) :
    u.screen h M zero (i k) = transport (P.pose h M root base zero) (C.face k) := by
  rw [F.placed h M,P.begins,P.begins,F.beginAt]

include F in
theorem same (x : Time) (k : Fin (m+1)) :
    SameLengths (u.screen h M x (i k)) (C.face k) :=
  same_lengths (F.placed h M x k).symm

include F in
theorem linked (x : Time) : Linked fun k => u.screen h M x (i k) := by
  constructor
  · intro k
    rw [F.placed h M,F.placed h M]
    exact (P.keep h M (F.apex k) root x).trans
      (congrArg _ ((C.fixed k.succ).trans (C.fixed k.castSucc).symm))
  intro k
  rw [F.placed h M,F.placed h M]
  exact (P.keep h M (F.spoke k) root x).trans (congrArg _ (C.joined k))

#print axioms linked
end Fan
end Plan
end TriangleTree.Blade.Joint
