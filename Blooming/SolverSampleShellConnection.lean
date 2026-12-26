import SolverSampleShellMember

noncomputable section
namespace TriangleTree.Book.Jacket.Grid
open SaddleShell
open SaddleKin (V coords)
open FreeNet.Distributed.Twelve
open FanSample Attach FanSample.Junction
open scoped Classical
set_option maxHeartbeats 360000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

namespace Mount
variable {n m i N : ℕ} {r q : ℝ} {P : V}
  {E F : Type} [Fintype E] [Fintype F] (G : Incidence E n) (S : Space r n)
  (d : SaddleKin.Side) (h : i < n)

def atEnd {l : ℕ} (k : Fin (l+1)) (f : Bool) := if f then k+1 else k

theorem involutive (b f : Bool) : xor b (xor b f) = f := by
  cases b <;> cases f <;> decide

variable {Y : Fin (m+3) → V} (u : Ready G S d i Y) (Z : Placement)
    {l : ℕ} {U : Fin (l+1) → Point} {a c : V} (D : Base r a c)
    (w : Clear.Order.strict d U) (p : 2 ≤ l) (k : Fin (l+1))
    (z : ∀ j, Front.depth r (SaddleKin.point (U j)) = 0)

def Stitched (b : Bool) (U : Fin (l+1) → Point) (k : Fin (l+1)) (Y : Fin (m+3) → V) :=
  ∀ f, U (atEnd k (xor (!b) f)) = coords (Y (atEnd 0 f))

variable (a' : Stitched (above d) U k Y)

include z a' in
theorem level_at (f : Bool) : Front.depth r (Y (atEnd 0 f)) = 0 := by
  have e := z (atEnd k (xor (!(above d)) f))
  rw [a' f] at e
  exact e

include z a' in
theorem fixed_tip (q : ℝ) (f : Bool) :
    (D.support (D.board p w) Z (above d)).pin k (xor (!(above d)) f) =
    (fitted G S d h u Z q).pin 0 f := by
  let e := xor (!(above d)) f
  change (D.support (D.board p w) Z (above d)).vertex (atEnd k e) =
    (fitted G S d h u Z q).vertex (atEnd 0 f)
  exact (D.board_at p w Z _ (z _)).trans ((congrArg Z.f (a' f)).trans
    (fixed_at G S d h u Z q _ (level_at d k z a' f)).symm)

include u z a' in
theorem first_zero (f : Bool) :
    firstAt D (good G S d h) (above d) (D.board p w) (atEnd k f) = 0 := by
  have e := a' (xor (!(above d)) f)
  rw [involutive] at e
  unfold firstAt Basis.view
  rw [D.place p w _ (z _),e]
  exact base_zero G S d h (stays G S d h (u.fits _) (level_at d k z a' _))

include z a' in
theorem joined (T : Space r N) (A : Incidence F N)
    (st : ∀ j, U j ∈ deck G S T d A) (s : 2*|q| ≤ r^10) :
    (D.support (D.board p w) Z (above d)).Register
      (fitted G S d h u Z q) k 0 (above d) (!(above d)) (Front.inclination d (barAt G S d h) q) := by
  refine hinge D (good G S d h) Z (above d)
    (first_zero G S d h u D w p k z a' false)
    (first_zero G S d h u D w p k z a' true) ?_
    (on_hinge G S d h u (level_at d k z a' false) (level_at d k z a' true))
    s (fixed_tip G S d h u Z D w p k z a' q)
  unfold firstAt Basis.view
  rw [D.place p w _ (z _)]
  exact inside_at G S d h (P:=SaddleKin.point (U (k-1))) T A (st _)

#print axioms joined
end Mount
end TriangleTree.Book.Jacket.Grid
