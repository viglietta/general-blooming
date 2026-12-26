import SolverSmallNear

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

namespace SweepTest
open SaddleShell (Point)
variable {J ι : Type}

structure Half where
  a : ℝ
  b : ℝ
  c : ℝ

def Half.read (w : Half) (x y : ℝ) := w.a + w.b*x + w.c*y

structure Window where
  scale : ℝ
  left : Half
  right : Half
  keep : Half

def Window.allows (w : Window) (x y : ℝ) :=
  x^2 + w.scale*y^2 = y+y ∧ 0 ≤ w.left.read x y ∧ 0 ≤ w.right.read x y ∧ 0 < w.keep.read x y

structure Stroke (J : Type) where
  interval : Window
  base : J → Point
  first : J → Point
  second : J → Point

def Stroke.atPair (s : Stroke J) (x y : ℝ) (i : J) :=
  s.base i + x • s.first i + y • s.second i

def collide (s t : Stroke J) (r : ℝ) :=
  ∃ x y u v, s.interval.allows x y ∧ t.interval.allows u v ∧
    Near (s.atPair x y) (t.atPair u v) r

def swept (s : Stroke J) := {p : Point |
  ∃ x y, s.interval.allows x y ∧ p ∈ region (s.atPair x y)}

theorem collide_iff (s t : Stroke J) (r : ℝ) :
    collide s t r ↔ ∃ p ∈ swept s, ∃ q ∈ swept t, dist p q < r := by
  constructor
  · rintro ⟨x,y,u,v,h,k,p,a,q,b,c⟩
    exact ⟨p,⟨x,y,h,a⟩,q,⟨u,v,k,b⟩,c⟩
  rintro ⟨p,⟨x,y,h,a⟩,q,⟨u,v,k,b⟩,c⟩
  exact ⟨x,y,u,v,h,k,p,a,q,b,c⟩

#print axioms collide_iff

end SweepTest
end TriangleTree.SmallTest
