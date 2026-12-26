import PolygonRootSpace

noncomputable section
namespace SaddlePolygon.Root
open FreeNet Boundary
variable {E V : Type} [Fintype E] [Fintype V]

def leafLine (i : Pin E V) : Line := match i with
  | .inl l => lineL (rho E V) (ix i) ((rig E V).A l)
  | .inr k => lineR (rho E V) (ix i) ((rig E V).B k)

def leafParam (i : Pin E V) (u : ℝ) := match side i with
  | .left => 1-u
  | .right => u

theorem pin_height (i : Pin E V) (x : ℝ) : (leafLine i).atX x = (pin i x).z := by
  cases i with
  | inl l =>
    let r := rho E V
    let m := (ix (V:=V) (.inl l) : ℝ)
    let a := (rig E V).A l
    let z := SaddleKin.intercept m (2*r^20*m) (1/r^3) (r^10)
    change r^10*(a-1)*x+(1/r^3+r^10*z) = 1/r^3+r^10*(z+a*x-x)
    ring
  | inr k =>
    let r := rho E V
    let m := (ix (E:=E) (.inr k) : ℝ)
    let a := (rig E V).B k
    let z := SaddleKin.intercept m (2*r^20*m) (-(1/r^3)) (r^10)
    change r^10*(1-a)*x+(1/r^3-r^10*z) = 1/r^3+r^10*(x-(z+a*x))
    ring

theorem along_eq (i : Pin E V) (u : ℝ) : center i+1/2-leafParam i u = along i u := by
  cases i <;> simp only [leafParam,along,side] <;> ring

theorem segment_affine (c : ℝ) (g : Line) (u : ℝ) :
    let x := ends c g true
    let y := ends c g false
    ((1-u)*x.1+u*y.1,(1-u)*x.2+u*y.2,(0:ℝ)) =
      (c+1/2-u,g.atX (c+1/2-u),0) := by
  simp only [ends,Line.graph,Line.atX,Bool.false_eq_true,ite_false,ite_true]
  exact Prod.ext (by ring) (Prod.ext (by ring) rfl)

variable (G : Network E V) (j₀ : V) (i : Pin E V)
variable (P : Outline (onLeaf G j₀ i))

theorem leaf_ends :
    ∃ j : P.Vertex, j.val = ends (center i) (leafLine i) true ∧
      (P.next j).val = ends (center i) (leafLine i) false := by
  cases i with
  | inl l => exact left_edge (rig E V) G j₀ l P
  | inr k => exact right_edge (rig E V) G j₀ k P

def blade := (leaf_ends G j₀ i P).choose

theorem blade_front {μ : ℝ} (m : P.Margin μ) (shift : P.Vertex → ℝ) (u : ℝ) :
    (P.namedCorners (blade G j₀ i P) m shift).edge 0 (leafParam i u) 0 =
      (along i u,(pin i (along i u)).z,0) := by
  have h := (leaf_ends G j₀ i P).choose_spec
  unfold blade
  rw [P.namedEdge,P.labels_next,P.labels_zero,h.1,h.2,segment_affine,along_eq,pin_height]

theorem match_front {μ : ℝ} (r : (poly E V).Margin μ) (m : P.Margin μ)
    (s : (poly E V).Vertex → ℝ) (t : P.Vertex → ℝ) (u : ℝ) (b : Angles E V) :
    let A := ((poly E V).namedCorners (first none) r s).edge (label (some i)) u 0
    let B := (P.namedCorners (blade G j₀ i P) m t).edge 0 (leafParam i u) 0
    moved b i B.1 B.2.1 = lift E V (A.1,A.2.1) := by
  rw [front,blade_front]
  exact joined b i u

#print axioms SaddlePolygon.Root.blade_front
#print axioms SaddlePolygon.Root.match_front

end SaddlePolygon.Root
