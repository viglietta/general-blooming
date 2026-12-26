import SolverSampleShellAround
import SolverSampleShellBasis
import SolverSampleClipStrict

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Grid
open SaddleKin (V coords)
open Clear.Order FanSample
open FreeNet.Distributed.Twelve.Front (depth)
variable {n : ℕ} {d : SaddleKin.Side} {u : Fin (n+1) → Point}

def above : SaddleKin.Side → Bool
  | .left => true
  | .right => false

def xyOn (q : Point) : XY := (q.1,q.2.1)

theorem support_order (w : strict d u) :
    Polygon.Ordered (above d) (xyOn ∘ u) := by
  intro i j k x y
  have h := w i j k x y
  cases d <;> simp only [Clear.Order.turn,Deck.det,SaddleKin.Side.base,Attach.projected,
    SaddleKin.cross,SaddleKin.point,SaddleKin.sub,
    Function.comp_apply,xyOn,above,sign,Bool.false_eq_true,ite_false,ite_true,turn2]
    at h ⊢ <;> linarith only [h]

def yzOn (d : SaddleKin.Side) (q : V) : XY := (d.Y q,q.z)

theorem blade_order {v : Fin (n+1) → V} (w : cyclic d v) :
    Polygon.Ordered (!(above d)) (yzOn d ∘ v) := by
  intro i j k x y
  have h := w i j k x y
  cases d <;> simp only [area,SaddleKin.Side.base,Function.comp_apply,above,
    sign,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,yzOn,turn2]
    at h ⊢ <;> linarith only [h]

namespace Base
variable {r : ℝ} {a c : V} (G : Base r a c)
    (h : 2 ≤ n) (w : strict d u) (Z : Placement)

def board := Polygon.transformed h (support_order w) G.slice.chart

theorem place (i : Fin (n+1)) (v : depth r (SaddleKin.point (u i)) = 0) :
    (insert G.slice.place b).f (Basis.flat ((G.board h w).p i)) = u i :=
  (inserted G.slice b (xyOn (u i))).trans (G.space v)

theorem board_at (i : Fin (n+1)) (v : depth r (SaddleKin.point (u i)) = 0) :
    (G.support (G.board h w) Z b).vertex i = Z.f (u i) :=
  congrArg Z.f (G.place h w (b:=b) i v)

theorem read (i : Fin (n+1)) (v : depth r (SaddleKin.point (u i)) = 0) :
    ((G.board h w).p i).1 = (G.frame.basis (u i)).1 :=
  congrArg (fun X => (G.frame.basis X).1) (G.space v)

theorem facing {i : Fin (n+1)}
    (z : ∀ j, depth r (SaddleKin.point (u j)) = 0)
    (x : ∀ j, Attach.projected a c (SaddleKin.point (u j)) ≤ 0)
    (p : Attach.projected a c (SaddleKin.point (u i)) = 0)
    (q : Attach.projected a c (SaddleKin.point (u (i+1))) = 0) :
    Aligned (G.board h w) i false := by
  have e (j) := (G.read h w j (z j)).trans (G.axis (z j))
  refine ⟨by rw [e,p]; ring,by rw [e,q]; ring,?_⟩
  rw [e,show sign false = 1 from rfl,one_mul]
  have l := G.back.positive
  exact mul_nonneg (by positivity) (neg_nonneg.mpr (x _))

#print axioms board_at
#print axioms facing
end Base
end Grid
end TriangleTree.Book.Jacket
