import SolverWingStability
import SolverFanTolerance
import SolverFanJointRebase
import SolverFanJointShared

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open SaddleShell (Point Placement)
open Blade (unplace)
open Blade.Joint (inverse rebase Corner)
open Blade.Joint.Error (Close)
variable {δ : ℝ} {a b : Face}

def Faithful (δ : ℝ) (a b : Face) := ∀ c : Corner, Close (c.get b - c.get a) δ

theorem reverse_bound (E : Placement) {p q : Point} (h : Close (q-p) δ) :
    NearPoint δ (E.f p) (E.f q) := by
  have eq : Book.Spine.sq (E.f p-E.f q) = Book.Spine.sq (p-q) :=
    (Book.Spine.square _ _).trans ((E.rigid p q).trans (Book.Spine.square _ _).symm)
  have u := h.neg
  rw [neg_sub] at u
  have v : Close (E.f p-E.f q) δ := ⟨h.nonneg,eq.le.trans u.bound⟩
  exact v.coords

theorem Faithful.rebased (h : Faithful δ a b) (P : Placement) :
    NearFace δ (unplace P a) (unplace P b) :=
  ⟨reverse_bound (inverse P) (h .apex),reverse_bound (inverse P) (h .lo),
    reverse_bound (inverse P) (h .hi)⟩

theorem Faithful.transport {P Q : Placement} {κ ε : ℝ}
    (hv : Faithful κ a b) (err : ∀ c : Corner, Close (Q.f (c.get a)-P.f (c.get a)) ε)
    (budget : κ+ε ≤ δ) :
    Faithful δ (Crossing.transport P a) (Crossing.transport Q b) := by
  intro c
  rw [Corner.placed,Corner.placed]
  have eq : Book.Spine.sq (Q.f (c.get b)-Q.f (c.get a)) = Book.Spine.sq (c.get b-c.get a) :=
    (Book.Spine.square _ _).trans ((Q.rigid _ _).trans (Book.Spine.square _ _).symm)
  have u : Close (Q.f (c.get b)-Q.f (c.get a)) κ := ⟨(hv c).nonneg,eq.le.trans (hv c).bound⟩
  have l := u.add (err c)
  rw [sub_add_sub_cancel] at l
  exact l.widen budget

#print axioms Faithful.rebased
#print axioms Faithful.transport
end TriangleTree.Crossing
