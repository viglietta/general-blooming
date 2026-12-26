import PolygonOrthoMetric

noncomputable section
namespace SaddlePolygon.Ortho
open FreeNet SaddleKin Real

theorem cross_gap (d : Side) (K M I A t : ℝ) (p : SaddleKin.V) (h : Q M K p = 0) :
    dot (cross (qDir K) (d.axis K A)) (sub p (d.hinge M K I A t)) =
      (1+2*K^2)*(line I A (d.Y p)-d.X p) := by
  have e : p.z = M+K*(p.x-p.y) := (sub_eq_zero.mp h).symm
  cases d <;> simp only [Side.axis,Side.hinge,Side.X,Side.Y,qDir,dot,cross,sub,
    leftD,rightD,leftH,rightH,line,e] <;> ring

theorem scaled_cross (q d p : SaddleKin.V) :
    dot (cross (normalized q) (normalized d)) p =
      (1/√(sq q)) * (1/√(sq d)) * dot (cross q d) p := by
  simp only [normalized,sm,cross,dot]
  ring

variable {E V : Type} [Fintype E] [Fintype V]

def factor (i : Pin E V) :=
  (1/√(sq (qDir ((rho E V)^10)))) * (1/√(sq ((side i).Dvec (sc E V) (ix i)))) *
    (1+2*((rho E V)^10)^2)

theorem factor_pos (i : Pin E V) : 0 < factor i := by
  have hd := zero_lt_one.trans_le ((side i).norm_axis (sc E V) (range i).1 (range i).2).1
  have hq := q_pos ((rho E V)^10)
  unfold factor
  positivity

theorem axis_gap (i : Pin E V) (p : SaddleKin.V)
    (h : Q (1/(rho E V)^3) ((rho E V)^10) p = 0) :
    ((axisFrame i).basis (coords p)).1 =
      factor i * (Root.F i ((side i).Y p)-(side i).X p) := by
  let d := (side i).Dvec (sc E V) (ix i)
  let k := (rho E V)^10
  change dot (cross (normalized (qDir k)) (normalized d))
    (sub p ((side i).centerPt (sc E V) (ix i) (Root.center i))) = _
  rw [scaled_cross]
  unfold d Side.Dvec Side.centerPt
  rw [cross_gap _ _ _ _ _ _ _ h]
  unfold Root.F Chain.F factor
  rw [← mul_assoc]
  rfl

theorem base_gap (i : Pin E V) (p : Point) :
    ((axisFrame i).basis (coords (Root.lift E V p))).1 =
      factor i * (Root.F i (xy (side i) p).2-(xy (side i) p).1) := by
  rw [axis_gap i _ (by simp [Root.lift,Q])]
  cases side i <;> rfl

theorem root_positive (i : Pin E V) {p : Point} (h : p ∈ root E V) :
    0 ≤ ((axisFrame i).basis (coords (Root.lift E V p))).1 := by
  rw [base_gap]
  exact mul_nonneg (factor_pos i).le (sub_nonneg.mpr ((root_exposed i).1 p h))

theorem axis_zero (i : Pin E V) (u : ℝ) :
    ((axisFrame i).basis (coords (Root.lift E V (Root.point (some i) u)))).1 = 0 := by
  rw [Root.attachment,Root.pin,axis_gap i _ ((side i).hinge_q (sc E V) _ _)]
  have h := (side i).hinge_gap (sc E V) (ix i) (Root.along i u)
  unfold Root.F
  rw [h.1,h.2,sub_self,mul_zero]

theorem flat_negative {G : Network E V} {j₀ : V} {i : Pin E V} {p : Point}
    (h : p ∈ onLeaf G j₀ i) : ((leaf i).chart.f p).1 ≤ 0 := by
  change ((axisFrame i).basis (coords (moved (asSpin flat) i p.1 p.2))).1 ≤ _
  rw [axis_gap i _ (level i p)]
  apply mul_nonpos_of_nonneg_of_nonpos (factor_pos i).le
  rw [placement]
  have hh := plane_root (side i) (sc E V) (range i).1 (range i).2 (as_panel h)
  rcases hh with e|⟨t,_,e⟩
  · exact sub_nonpos.mpr e.le
  · have g := (side i).hinge_gap (sc E V) (ix i) t
    unfold Root.F flat
    rw [e,g.1,g.2,sub_self]

theorem seam_zero (i : Pin E V) (u : ℝ) : ((leaf i).chart.f (seam i u)).1 = 0 := by
  change ((axisFrame i).basis (coords (moved (asSpin flat) i (Root.along i u)
    (Root.pin i (Root.along i u)).z))).1 = _
  rw [Root.joined]
  exact axis_zero _ _

#print axioms SaddlePolygon.Ortho.root_positive
#print axioms SaddlePolygon.Ortho.flat_negative
#print axioms SaddlePolygon.Ortho.seam_zero

end SaddlePolygon.Ortho
