import SolverSmallArcData

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

namespace SweepTest
open SaddleShell (Point)
variable {J ι : Type}

abbrev Header := Option (Axis × Axis)
abbrev Slots (J : Type) := Header ⊕ Axis × J × Axis

def Half.encode (h : Half) : Axis → ℝ
  | none => h.a
  | some false => h.b
  | some true => h.c

def Window.encode (w : Window) : Header → ℝ
  | none => w.scale
  | some (none,k) => w.left.encode k
  | some (some false,k) => w.right.encode k
  | some (some true,k) => w.keep.encode k

def Stroke.encode (s : Stroke J) : Slots J → ℝ
  | .inl j => s.interval.encode j
  | .inr (none,i,k) => coord (s.base i) k
  | .inr (some false,i,k) => coord (s.first i) k
  | .inr (some true,i,k) => coord (s.second i) k

def Half.parse (v : Axis → ℝ) : Half := ⟨v none,v (some false),v (some true)⟩

def Window.parse (v : Header → ℝ) : Window :=
  ⟨v none,Half.parse (fun k => v (some (none,k))),
    Half.parse (fun k => v (some (some false,k))),
    Half.parse (fun k => v (some (some true,k)))⟩

def triple (v : Axis → ℝ) : Point := (v none, v (some false),v (some true))

def Stroke.parse (v : Slots J → ℝ) : Stroke J :=
  ⟨Window.parse (v ∘ Sum.inl),fun i => triple (fun k => v (.inr (none,i,k))),
    fun i => triple (fun k => v (.inr (some false,i,k))),
    fun i => triple (fun k => v (.inr (some true,i,k)))⟩

theorem Stroke.restore (s : Stroke J) : Stroke.parse s.encode = s := rfl

theorem coords (v : Axis → ℝ) (a : Axis) : coord (triple v) a = v a := by
  rcases a with _|(_|_) <;> rfl

theorem coeff (s : Stroke J) (x y : ℝ) (i : J) (a : Axis) :
    coord (s.atPair x y i) a =
      coord (s.base i) a + x * coord (s.first i) a + y * coord (s.second i) a := by
  rcases a with _|(_|_) <;> rfl

#print axioms Stroke.restore

end SweepTest
end TriangleTree.SmallTest
