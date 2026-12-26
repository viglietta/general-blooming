import SolverSmallDistance
import SolverFanBallMass

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open SaddleShell (Point)
open TriangleTree.Deform (place total)
variable {ι J : Type} [Fintype J]

def Good (u : J → ℝ) := (∀ j, 0 ≤ u j) ∧ total u = 1
def region (p : J → Point) := convexHull ℝ (Set.range p)
def Near (p q : J → Point) (t : ℝ) :=
  ∃ x ∈ region p, ∃ y ∈ region q, dist x y < t

theorem placed (p : J → Point) (x : Point) :
    x ∈ region p ↔ ∃ u, Good u ∧ place p u = x := by
  unfold region
  rw [← Set.image_univ]
  constructor
  · intro e
    obtain ⟨u,a,w,h,_⟩ := Deform.of_hull
      (show (Set.univ : Set J) ∈ ({Set.univ} : Set (Set J)) from rfl) e
    exact ⟨u,⟨a.pos,w⟩,h⟩
  rintro ⟨u,⟨a,b⟩,rfl⟩
  exact Deform.hull_of_mass a (fun _ k => (k trivial).elim) b

def closeWeights (p q : J → Point) (t : ℝ) (w : Bool × J → ℝ) :=
  Good (fun j => w (false,j)) ∧ Good (fun j => w (true,j)) ∧
  dist (place p (fun j => w (false,j))) (place q (fun j => w (true,j))) < t

theorem near_iff (p q : J → Point) (t : ℝ) :
    Near p q t ↔ ∃ w, closeWeights p q t w := by
  constructor
  · rintro ⟨x,a,y,b,c⟩
    obtain ⟨u,i,rfl⟩ := (placed _ _).mp a
    obtain ⟨v,j,rfl⟩ := (placed _ _).mp b
    exact ⟨fun k => if k.1 then v k.2 else u k.2,i,j,c⟩
  rintro ⟨w,a,b,c⟩
  exact ⟨_,(placed _ _).mpr ⟨_,a,rfl⟩,_,(placed _ _).mpr ⟨_,b,rfl⟩,c⟩

theorem good_test {u : (ι → ℝ) → J → ℝ} (w : ∀ i, Poly (fun z => u z i)) :
    Test (fun z => Good (u z)) :=
  (Test.all_of (P:=fun i z => 0 ≤ u z i) (fun i => Test.ge (w i))).both
    (Test.equal (Poly.sum (F:=fun i z => u z i) w univ) Poly.one)

#print axioms near_iff
#print axioms good_test

end TriangleTree.SmallTest
