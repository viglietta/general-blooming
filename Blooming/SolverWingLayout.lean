import SolverWingTrimmed
import SolverSampleLayoutFaces
import SolverWingItinerary

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Blade.Joint (Entry Corner)
open Blade.Joint.Error (Close)
open SaddleShell (Point Placement)
open SaddleKin (coords V Side)
open Book.Attach Balance.Zigzag
open Book.Clear.Order.Layout
namespace Strip
variable {ι : Type} {a b : ι → Face} {r : ℝ} {n : ℕ}
    {C : Balance.Chain n} {d : Side} {u : ℕ → Point}
    {F : Tile d n → Entry a}
structure PageFace (b : ι → Face) (u : ℕ → Point)
    (F : Tile d n → Entry a) where
  initial : Placement
  final : Placement
  model : ∀ x, (F x).model = face u x
  start : ∀ x, (F x).start = initial
  stop : ∀ x, b (F x).label = transport final (F x).model

namespace PageFace

def atLevel (F : Tile d n → Entry a) (i : Fin n) := F (Book.Clear.Order.Layout.level d i)
def atBar (F : Tile d n → Entry a) (i : Fin n) := F (.bar i)

theorem initial_level (h : 0 < n) : atLevel F (root h) = F (Book.Clear.Order.Layout.spine d n) := by
  simp [atLevel,Book.Clear.Order.Layout.level, root]

def trimmed (U : PageFace b u F)
    (near : ∀ k ≤ n, Close (u (rep d n k) - corners C d r k) (r^100)) :
    Trimmed b C d r (atLevel F) (atBar F) where
  v k := u (rep d n k)
  startAt := U.initial
  stopAt := U.final
  near := near
  levelStart _ := U.start _
  levelEnd _ := U.stop _
  barStart _ := U.start _
  barEnd _ := U.stop _
  levelHas i k e := by
    rw [atLevel,U.model]
    exact Book.Clear.Order.Layout.carries u e d
  barHas i k e := by
    rw [atBar,U.model]
    rcases e with rfl|rfl
    · refine ⟨.lo,?_⟩
      rw [rep,ite_eq_left i.isLt]
      rfl
    exact ⟨.apex,rfl⟩

#print axioms trimmed
end PageFace
end Strip
end TriangleTree.Crossing
