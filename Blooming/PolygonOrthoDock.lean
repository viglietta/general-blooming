import PolygonOrthoSection

noncomputable section
namespace SaddlePolygon.Ortho
open Boundary FreeNet SaddleKin
open SaddleShell (bridgeCoordinates)
variable {E V : Type} [Fintype E] [Fintype V]

def rootSide (s : (basePoly E V).Vertex → ℝ) (l : Root.Label E V) :=
  (basePoly E V).namedSide (baseStart none) s (baseIndex l)

theorem dock_read (p : Point) :
    ((base E V).chart.f p).1 = (-17*Root.T E V/10 - (p.1+p.2))/Real.sqrt 2 := by
  have h := congrArg Prod.fst (base_read (E:=E) (V:=V) p)
  exact h.symm.trans (dock_dist _ _ _ (coords (Root.lift E V p)))

theorem dock_zero (p : Point) (h : p ∈ Root.piece (E:=E) (V:=V) none) :
    ((base E V).chart.f p).1 = 0 := by
  rw [dock_read,h.1,sub_self,zero_div]

theorem dock_slack (s : (basePoly E V).Vertex → ℝ) (p : Point) :
    (rootSide s none).slack p.1 p.2 0 = -p.1 := by
  unfold rootSide Boundary.Outline.namedSide baseIndex
  rw [Equiv.apply_symm_apply]
  apply Iso.reflected.normal
  · rw [Root.first_val]
    exact neg_eq_zero.mpr (dock_zero _ (Root.tip_mem _ _))
  · rw [Root.second_val]
    exact neg_eq_zero.mpr (dock_zero _ (Root.tip_mem _ _))
  · intro z hz
    change 0 ≤ -((base E V).chart.f z).1
    rw [dock_read]
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((spare_exposed E V).1 _ hz)) (Real.sqrt_nonneg _))

theorem dock_side (s : (basePoly E V).Vertex → ℝ) :
    (rootSide s none).a = 1 ∧ (rootSide s none).b = 0 ∧ (rootSide s none).h = 0 := by
  have h := dock_slack s (0,0)
  have a := dock_slack s (1,0)
  have b := dock_slack s (0,1)
  simp only [SaddleShell.Side.slack] at h a b
  exact ⟨by linarith,by linarith,by linarith⟩

theorem docking (s : (basePoly E V).Vertex → ℝ) (p : Pt) :
    (landing E V).basis ((base E V).place.f p) = bridgeCoordinates (rootSide s none) p := by
  obtain ⟨a,b,h⟩ := dock_side s
  change (landing E V).basis ((landing E V).basis.symm (swap p)) = _
  rw [Homeomorph.apply_symm_apply]
  simp [bridgeCoordinates,SaddleShell.excess,a,b,h,swap]

theorem bridge_foot (s : (basePoly E V).Vertex → ℝ) {x y : ℝ}
    (h : (rootSide s none).slack x y 0 = 0) :
    let Q := (base E V).place.f (x,y,0)
    Q.1+Q.2.1 = -17*(1/(rho E V)^40)/10 := by
  intro Q
  have e : ((landing E V).basis Q).1 = 0 := by
    rw [show Q = _ from rfl,docking s]
    simp only [bridgeCoordinates,SaddleShell.excess]
    unfold SaddleShell.Side.slack at h
    linarith
  unfold landing at e
  rw [dock_dist] at e
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right (by positivity))).symm

#print axioms SaddlePolygon.Ortho.docking
#print axioms SaddlePolygon.Ortho.bridge_foot
end SaddlePolygon.Ortho
