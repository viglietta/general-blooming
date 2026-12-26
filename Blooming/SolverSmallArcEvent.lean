import SolverSmallArcTest

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

namespace SweepTest
open SaddleShell (Point)
variable {J ι : Type}

variable [Fintype J]

abbrev Inputs (J : Type) := Bool × Slots J
abbrev Tests (J : Type) := Option (Inputs J)
abbrev Four := Bool × Bool

def unpack (w : Tests J → ℝ) (b : Bool) := Stroke.parse (fun j => w (some (b,j)))

def localTest (w : Tests J → ℝ) := collide (unpack w false) (unpack w true) (w none)

def read (v : (Tests J ⊕ Four) → ℝ) (b : Bool) (i : Slots J) :=
  v (.inl (some (b,i)))

def angle (v : (Tests J ⊕ Four) → ℝ) (b c : Bool) := v (.inr (b,c))

def material (v : (Tests J ⊕ Four) → ℝ) (b : Bool) :=
  (Stroke.parse (read v b)).atPair (angle v b false) (angle v b true)

def admissible (v : (Tests J ⊕ Four) → ℝ) (b : Bool) :=
  (Stroke.parse (read v b)).interval.allows (angle v b false) (angle v b true)

def event (v : (Tests J ⊕ Four) → ℝ) := admissible v false ∧ admissible v true ∧
  Near (material v false) (material v true) (v (.inl none))

theorem event_test : Test (event (J:=J)) := by
  have e (b : Bool) (i : Slots J) : Poly (fun v => read v b i) := Poly.arg _
  have g (b c : Bool) : Poly (fun v : Tests J ⊕ Four → ℝ => angle v b c) := Poly.arg _
  have m (b : Bool) (i : J) : VectorPoly (fun v => material v b i) :=
    pose_test (z:=fun v => read v b) (e b) (g b false) (g b true) i
  have u (b : Bool) : Test (fun v : Tests J ⊕ Four → ℝ => admissible v b) :=
    window_test (z:=fun v => read v b) (e b) (g b false) (g b true)
  exact (u false).both ((u true).both (near_test
    (p:=fun v => material v false) (q:=fun v => material v true)
    (m false) (m true) (Poly.arg (ι:=Tests J ⊕ Four) (.inl none))))

theorem local_test : Test (localTest (J:=J)) := by
  apply (event_test (J:=J)).project_witness.change
  intro v
  constructor
  · rintro ⟨y,a,b,c⟩
    exact ⟨_,_,_,_,a,b,c⟩
  rintro ⟨x,y,u,w,a,b,c⟩
  exact ⟨fun z => if z.1 then (if z.2 then w else u) else (if z.2 then y else x),a,b,c⟩

#print axioms local_test

end SweepTest
end TriangleTree.SmallTest
