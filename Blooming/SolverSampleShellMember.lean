import SolverSampleShellHand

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

structure Ready (i : ℕ) (Y : Fin (m+3) → V) : Prop where
  order : cyclic d Y
  fits : ∀ j, source G S d (i:=i) (Y j)

variable {Y : Fin (m+3) → V} (u : Ready G S d i Y) (Z : Placement) (q : ℝ)

def shape : Polygon (m+2) :=
  Polygon.transformed (by omega) (blade_order u.order) (gauge G S d h)

def fitted := leaf (good G S d h) Z (above d) (shape G S d h u) q

theorem fitted_at (j : Fin (m+3)) :
    (fitted G S d h u Z q).vertex j =
      Z.f (coords (Junction.image G S d i q (Y j))) := by
  apply congrArg Z.f
  have e := (good G S d h).place_read q (yzOn d (Y j))
  exact (insert_flat _ (above d) ((gauge G S d h).f (yzOn d (Y j)))).trans
    (e.trans (congrArg coords (roll G S d h (u.fits j) q)))

theorem on_hinge (x : Front.depth r (Y 0) = 0) (y : Front.depth r (Y (0+1)) = 0) :
    Aligned (shape G S d h u) 0 true := by
  refine ⟨panel_zero G S d h (u.fits 0) x,panel_zero G S d h (u.fits (0+1)) y,?_⟩
  rw [show sign true = -1 from rfl,neg_one_mul,neg_nonneg]
  exact flat_side G S d h (u.fits _)

theorem fixed_at (j : Fin (m+3)) (x : Front.depth r (Y j) = 0) :
    (fitted G S d h u Z q).vertex j = Z.f (coords (Y j)) := by
  rw [fitted_at,Junction.fixed G S d (stays G S d h (u.fits j) x)]

theorem inside_at (T : Space r N) (A : Incidence F N)
    (v : coords P ∈ deck G S T d A) :
    0 ≤ ((good G S d h).sectionFrame.basis (coords P)).1 := by
  obtain ⟨a,e⟩ := Junction.inside G S T d h A v
  rw [countAt,baseline r] at e
  exact (good G S d h).nonnegative a e

#print axioms fitted_at
#print axioms fixed_at
#print axioms inside_at
end Mount
end TriangleTree.Book.Jacket.Grid
