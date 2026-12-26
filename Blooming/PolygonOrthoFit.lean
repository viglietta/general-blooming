import PolygonOrthoOrder

noncomputable section
namespace SaddlePolygon.Ortho
open Boundary FreeNet SaddleKin
open SaddleShell (Corners cell)

variable {E V : Type} [Fintype E] [Fintype V]

theorem base_decode (l : Root.Label E V) :
    (basePoly E V).labels (baseStart none) (baseIndex l) =
      (base E V).chart.vert (Root.poly E V) (Root.first l) := by
  rw [baseIndex,Equiv.apply_symm_apply]
  simp [baseStart,Chart.start,order]

theorem separate (l k : Root.Label E V) : baseIndex l + 1 ≠ baseIndex k := by
  intro e
  have h := congrArg ((basePoly E V).labels (baseStart none)) e
  rw [Outline.labels_next,base_decode,base_decode,Chart.forward _ _ (order E V)] at h
  have t := (base E V).chart.faithful (Root.poly E V) h
  apply Root.nonadjacent l k
  apply ((Root.poly E V).labels (Root.first none)).injective
  rw [Outline.labels_next,Root.decode,Root.decode,t]

def reverseCorners {I : Type*} {L : I → SaddleShell.Side} {μ : ℝ} (C : Corners L μ) : Corners L μ :=
  ⟨C.right,C.left,C.r,C.l,fun i => (C.distinct i).symm⟩

theorem edge_reverse {I : Type*} {L : I → SaddleShell.Side} {μ : ℝ} (C : Corners L μ)
    (i : I) (u p : ℝ) : (reverseCorners C).edge i u p = C.edge i (1-u) p := by
  simp [reverseCorners,Corners.edge,add_comm]

variable (G : Network E V) (j₀ : V) (i : Pin E V) (P : Outline (onLeaf G j₀ i))

def leafSides (s : (bladePoly G j₀ i P).Vertex → ℝ) :=
  (bladePoly G j₀ i P).namedSide (leafStart G j₀ i P) s

def leafCorners {μ : ℝ} (m : (bladePoly G j₀ i P).Margin μ)
    (s : (bladePoly G j₀ i P).Vertex → ℝ) :=
  reverseCorners ((bladePoly G j₀ i P).namedCorners (leafStart G j₀ i P) m s)

theorem common_front {μ : ℝ} (m : (bladePoly G j₀ i P).Margin μ)
    (r : (basePoly E V).Margin μ) (s : (bladePoly G j₀ i P).Vertex → ℝ)
    (t : (basePoly E V).Vertex → ℝ) (x : Pin E V → ℝ) (u : ℝ) :
    (setAngle i (incl x i)).f ((leafCorners G j₀ i P m s).edge 0 u 0) =
      (base E V).place.f (((basePoly E V).namedCorners (baseStart none) r t).edge
        (baseIndex (some i)) u 0) := by
  rw [leafCorners,edge_reverse]
  simpa only [base_param,reverse_leaf G j₀ i P] using match_front G j₀ i P m r s t x u

theorem fitted_front (s : (bladePoly G j₀ i P).Vertex → ℝ) (a : E → Bool) :
    (setAngle i (incl (advance (G.start a)) i)).f '' {v : Pt |
      v ∈ cell (leafSides G j₀ i P s) ∧ v.2.2 = 0} =
        front G j₀ ((rig E V).angles (G.start a)) i := by
  rw [← start_angles]
  exact leaf_set G j₀ i P s _

#print axioms SaddlePolygon.Ortho.separate
#print axioms SaddlePolygon.Ortho.common_front
#print axioms SaddlePolygon.Ortho.fitted_front

end SaddlePolygon.Ortho
