import SolverSmallNear
import SolverSmallFamily

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open SaddleShell (Point)
open TriangleTree.Deform (place total)
variable {ι J : Type}

abbrev Param (J : Type) := Bool × J × Axis

def readPoint (w : Option (Param J) → ℝ) (b : Bool) (j : J) : Point :=
  (w (some (b,j,none)), w (some (b,j,some false)), w (some (b,j,some true)))

theorem read_poly (b : Bool) (j : J) :
    VectorPoly (fun w => readPoint w b j) := by
  rintro (_|(_|_)) <;> exact Poly.arg _

def twoHulls (w : Option (Param J) → ℝ) :=
  Near (readPoint w false) (readPoint w true) (w none)

theorem two_test [Fintype J] : Test (twoHulls (J:=J)) :=
  near_test (p:=fun w => readPoint w false) (q:=fun w => readPoint w true)
    (fun j => read_poly _ j) (fun j => read_poly _ j) (Poly.arg none)

def pairData (p q : J → Point) (i : Param J) :=
  coord (if i.1 then q i.2.1 else p i.2.1) i.2.2

theorem pair_correct (p q : J → Point) (t : ℝ) :
    twoHulls (insertScale (pairData p q) t) ↔ Near p q t := Iff.rfl

def ClearAt (p q : J → Point) (t : ℝ) :=
  ∀ x ∈ region p, ∀ y ∈ region q, t ≤ dist x y

theorem far {p q : J → Point} {t : ℝ} :
    ¬Near p q t ↔ ClearAt p q t := by
  simp [Near,ClearAt]

open Filter Topology
theorem clear_at {p q : J → Point} {b : ℝ} (e :
    (∀ᶠ u in 𝓝[>] (0:ℝ), twoHulls (insertScale (pairData p q) u)) ↔
      twoHulls (insertScale (pairData p q) b)) (h : ∃ d > 0, ClearAt p q d) :
    ClearAt p q b := by
  obtain ⟨d,pd,g⟩ := h
  apply far.mp
  intro r
  have a : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo 0 d := Ioo_mem_nhdsGT pd
  have v := (e.mpr ((pair_correct p q b).mpr r)).and a
  obtain ⟨t,k,l⟩ := v.exists
  obtain ⟨x,a,y,c,u⟩ := (pair_correct p q t).mp k
  exact (g x a y c).not_gt (u.trans l.2)

#print axioms two_test
#print axioms clear_at

end TriangleTree.SmallTest
