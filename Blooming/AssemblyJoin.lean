import Assembly
noncomputable section
namespace SaddlePolygon.Ortho.Assembly
open FreeNet Boundary Offsets SaddleShell.EndShift
variable {E V : Type} [Fintype E] [Fintype V]
variable {G : Network E V} {j₀ : V} {a : E → Bool} {μ : ℝ} {A : Outlines G j₀}
variable (s : Scale G j₀ A μ) (ha : G.legal a)

theorem fixed (i : Pin E V) (u : ℝ) :
    (wing s ha i).mark 0 u 0 = (body s ha).mark (baseIndex (some i)) u 0 := by
  have e := leafModel_mark (sockets E V) G j₀ i (A i) (s.blade i)
    (bladeShift G j₀ i (A i) μ (startAngle G a))
    (leafBound (s.blade i) s.root (limits (j₀ := j₀) ha i))
    (T μ) ((compatible s (limits (j₀ := j₀) ha)).sizes i) a
    s.root (baseShift μ (startAngle G a)) u
  refine e.trans ?_
  change _ = (base E V).place.f (SaddleShell.placed (T μ)
    ((baseC (baseShift μ (startAngle G a)) s).edge (baseIndex (some i)) u 0))
  simp [baseC,SaddleShell.placed,SaddleShell.Corners.edge]

theorem join (i : Pin E V) :
    Connection (body s ha) (wing s ha i) (baseIndex (some i)) 0
      (startAngle G a i) (axisFrame i).basis where
  base := rootBasis i (baseShift μ (startAngle G a))
  blade := leafBasis G j₀ i (A i) (bladeShift G j₀ i (A i) μ (startAngle G a))
    (startAngle G a i)
  align := fixed s ha i
  root := (compatible s (limits (j₀ := j₀) ha)).root i
  leaf := (compatible s (limits (j₀ := j₀) ha)).leaf i
  l := (compatible s (limits (j₀ := j₀) ha)).l i
  r := (compatible s (limits (j₀ := j₀) ha)).r i

theorem dock (p : Pt) :
    (landing E V).basis ((body s ha).E.f p) = SaddleShell.bridgeCoordinates ((body s ha).K 0) p := by
  have h := docking (baseShift μ (startAngle G a)) p
  unfold rootSide at h
  rw [spare_zero] at h
  exact h

def pattern : Pattern G j₀ a where
  H := sockets E V
  μ := μ
  far := s.far
  panel := choosePanel s ha
  root i := baseIndex (some i)
  blade _ := 0
  rootRef := body_ref s ha
  leafRef := wing_ref s ha
  joins := join s ha
  frontEq i := leafModel_front (sockets E V) G j₀ i (A i) (s.blade i)
    (bladeShift G j₀ i (A i) μ (startAngle G a))
    (leafBound (s.blade i) s.root (limits (j₀ := j₀) ha i))
    (T μ) ((compatible s (limits (j₀ := j₀) ha)).sizes i) a
  bridge := 0
  bridgeBasis := dock s ha
  offset := (compatible s (limits (j₀ := j₀) ha)).offset
  others j _ := (compatible s (limits (j₀ := j₀) ha)).others j
  positive := (compatible s (limits (j₀ := j₀) ha)).positive

#print axioms pattern
end SaddlePolygon.Ortho.Assembly
