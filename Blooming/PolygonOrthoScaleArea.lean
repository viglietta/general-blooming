import PolygonOrthoScale
import PolygonBoundaryGrid

noncomputable section
namespace SaddlePolygon.Ortho
open Boundary FreeNet

def GraphMetric (C : Chart) (h : Point → ℝ) :=
  ∀ p q, d2 (C.f p) (C.f q) = d2 p q + (h p-h q)^2

theorem area {C : Chart} {h : Point → ℝ} (metric : GraphMetric C h) : 1 ≤ |C.det| := by
  let u := h (1,0) - h (0,0)
  let v := h (0,1) - h (0,0)
  have x : C.x.1^2+C.x.2^2 = 1+u^2 := (metric (1,0) (0,0)).trans (by norm_num [u,d2])
  have y : C.y.1^2+C.y.2^2 = 1+v^2 := (metric (0,1) (0,0)).trans (by norm_num [v,d2])
  have e : (C.x.1-C.y.1)^2+(C.x.2-C.y.2)^2 = 2+(u-v)^2 := by
    simp only [Chart.x,Chart.y,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right]
    exact (metric (1,0) (0,1)).trans (by norm_num [d2,u,v])
  have z : C.x.1*C.y.1+C.x.2*C.y.2 = u*v := by linarith
  have hd : C.det^2 = 1+u^2+v^2 := by
    unfold Chart.det
    rw [show (C.x.1*C.y.2 - C.x.2*C.y.1)^2 =
      (C.x.1^2+C.x.2^2)*(C.y.1^2+C.y.2^2)-(C.x.1*C.y.1 + C.x.2*C.y.2)^2 by ring,
      x,y,z]
    ring
  nlinarith only [hd,sq_nonneg u,sq_nonneg v,sq_abs C.det,abs_nonneg C.det]

variable {E V : Type} [Fintype E] [Fintype V]

def heightBase (E V : Type) [Fintype E] [Fintype V] (p : Point) := (Root.lift E V p).z

def heightLeaf (i : Pin E V) (p : Point) :=
  (side i).X (original i p.1 p.2)

theorem graph_base (E V : Type) [Fintype E] [Fintype V] :
    GraphMetric (base E V).chart (heightBase E V) := (base E V).metric

theorem graph_leaf (i : Pin E V) : GraphMetric (leaf i).chart (heightLeaf i) := by
  intro p q
  unfold d2
  rw [Slice.metric]
  have h := SaddleKin.isometry ((side i).Dvec (sc E V) (ix i))
    ((axisFrame i).origin) (original i p.1 p.2) (original i q.1 q.2) (flat i)
  change SaddleShell.sqDist
    (SaddleKin.coords (moved (asSpin flat) i p.1 p.2))
    (SaddleKin.coords (moved (asSpin flat) i q.1 q.2)) = _
  rw [placement,placement]
  have e (a b : SaddleKin.V) : SaddleShell.sqDist (SaddleKin.coords a) (SaddleKin.coords b) =
      SaddleKin.sq (SaddleKin.sub a b) := by
    simp only [SaddleShell.sqDist,SaddleKin.coords,SaddleKin.sq,SaddleKin.sub,
      SaddleKin.dot,pow_two]
  rw [e]
  refine h.trans ?_
  cases i <;> simp only [SaddleKin.sq,SaddleKin.sub,SaddleKin.dot,heightLeaf,side,
    SaddleKin.Side.X,original,Layout.ptL,Layout.ptR] <;> ring

variable {K : Set Point}

theorem to_grid {C : Chart} {h : Point → ℝ} (metric : GraphMetric C h)
    (P : Outline K) {D : ℝ} (pos : 0 < D) (grid : ∀ i : P.Vertex, GridPoint D i.val)
    (a b c : (C.convert P).Vertex) (u : 0 < turn a.val b.val c.val) :
    1 ≤ D^2*turn a.val b.val c.val := by
  obtain ⟨i,rfl⟩ := C.onto P a
  obtain ⟨j,rfl⟩ := C.onto P b
  obtain ⟨k,rfl⟩ := C.onto P c
  change 0 < turn (C.f i.val) (C.f j.val) (C.f k.val) at u
  change 1 ≤ D^2*turn (C.f i.val) (C.f j.val) (C.f k.val)
  rw [C.scale] at u ⊢
  have v : 1 ≤ D^2*|turn i.val j.val k.val| := by
    rcases lt_trichotomy (turn i.val j.val k.val) 0 with lt|e|gt
    · rw [abs_of_neg lt,← Boundary.flip]
      exact grid_turn (grid i) (grid k) (grid j) (by rw [Boundary.flip]; linarith) pos
    · simp [e] at u
    · rw [abs_of_pos gt]
      exact grid_turn (grid i) (grid j) (grid k) gt pos
  rw [← abs_of_pos u,abs_mul]
  exact v.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (abs_nonneg _) (area metric)) (sq_nonneg D))

#print axioms SaddlePolygon.Ortho.graph_leaf
#print axioms SaddlePolygon.Ortho.to_grid
end SaddlePolygon.Ortho
