import PolygonOrthoDock

noncomputable section
namespace SaddlePolygon.Ortho
open Boundary FreeNet SaddleKin Real
variable {E V : Type} [Fintype E] [Fintype V]

def stretch (K : ℝ) := 1/√2 * (1/√(sq (qDir K))) * (1+2*K^2)

theorem stretch_pos (K : ℝ) : 0 < stretch K := by
  have h := q_pos K
  unfold stretch
  positivity

theorem z_value (K T M x y : ℝ) :
    dot (cross frontN (upN K)) (sub ⟨x,y,M+K*(x-y)⟩ (acrossOrigin T M)) =
      stretch K * (x-y) := by
  rw [frontN,upN,scaled_cross,across_length]
  simp only [dot,sub,acrossOrigin,across,qDir,cross,stretch]
  ring

theorem dock_z (p : Point) :
    ((base E V).chart.f p).2 = stretch ((rho E V)^10) * (p.1-p.2) :=
  z_value _ (Root.T E V) (1/(rho E V)^3) _ _

theorem order (E V : Type) [Fintype E] [Fintype V] :
    0 < (base E V).chart.det := by
  have eq : (base E V).chart.det = 2 * stretch ((rho E V)^10)/√2 := by
    simp only [Chart.det,Chart.x,Chart.y,Chart.o,Prod.fst_sub,Prod.snd_sub,dock_read,dock_z]
    ring
  rw [eq]
  exact div_pos (mul_pos (by norm_num) (stretch_pos _)) (by positivity)

@[simp] theorem base_param (u : ℝ) : (base E V).chart.param u = u := by
  simp [Chart.param,order]

def span (i : Pin E V) := √(sq ((side i).Dvec (sc E V) (ix i)))

theorem span_pos (i : Pin E V) : 0 < span i :=
  sqrt_pos.mpr (zero_lt_one.trans_le ((side i).norm_axis (sc E V) (range i).1 (range i).2).1)

theorem pin_delta (d : Side) (K M I A c u : ℝ) :
    sub (d.hinge M K I A (match d with
      | .left => c+(u-1/2)
      | .right => c-(u-1/2))) (d.hinge M K I A c) = sm (1/2-u) (d.axis K A) := by
  cases d <;> ext <;> simp only [Side.hinge,leftH,rightH,Side.axis,leftD,rightD,
    line,sm,sub] <;> ring

theorem pin_z (i : Pin E V) (u : ℝ) :
    ((axisFrame i).basis (coords (Root.pin i (Root.along i u)))).2.2 = (1/2-u)*span i := by
  let D := (side i).Dvec (sc E V) (ix i)
  have eq : sub (Root.pin i (Root.along i u)) (axisFrame i).origin = sm (1/2-u) D :=
    pin_delta (side i) _ _ _ _ (Root.center i) u
  change dot (normalized D) (sub (Root.pin i (Root.along i u)) (axisFrame i).origin) =
    (1/2-u)*span i
  have pos : 0 < sq D := zero_lt_one.trans_le ((side i).norm_axis (sc E V) (range i).1 (range i).2).1
  rw [eq,Frame.scalar,normalized,Frame.flip,Frame.scalar]
  change (1/2-u)*(1/√(sq D)*sq D) = (1/2-u)*√(sq D)
  congr 1
  field_simp
  rw [Real.sq_sqrt pos.le]

theorem seam_read (i : Pin E V) (u : ℝ) :
    (leaf i).chart.f (seam i u) = (0,(1/2-u)*span i) := by
  refine Prod.ext (seam_zero _ _) ?_
  change ((axisFrame i).basis (coords (moved (asSpin flat) i (Root.along i u)
    (Root.pin i (Root.along i u)).z))).2.2 = _
  rw [Root.joined,Root.attachment,pin_z]

theorem increasing {K : Set Point} (P : Outline K) (i : P.Vertex)
    (h : (P.side 0 i).a = 1) : i.val.2 < (P.next i).val.2 := by
  change ((P.next i).val.2-i.val.2)/P.len i = 1 at h
  have e := (div_eq_iff (P.len_pos i).ne').mp h
  linarith only [e,P.len_pos i]

variable (G : Network E V) (j₀ : V) (i : Pin E V) (P : Outline (onLeaf G j₀ i))

include P in
theorem reverse_leaf (u : ℝ) : leafParam i u = 1-u := by
  have choices : (∀ t, leafParam i t = 1-t) ∨ (∀ t, leafParam i t = t) := by
    unfold leafParam Chart.param Root.leafParam
    cases side i <;> by_cases e : 0 < (leaf i).chart.det <;> simp [e]
  rcases choices with h|h
  · exact h u
  have eq (p : Point) :
      ((bladePoly G j₀ i P).side 0 (leafStart G j₀ i P)).slack p.1 p.2 0 = -p.1 := by
    simpa only [Outline.namedSide,Outline.labels_zero] using blade_slack G j₀ i P 0 p
  have inc := increasing (bladePoly G j₀ i P) (leafStart G j₀ i P) (by
    have a := eq (0,0)
    have b := eq (1,0)
    simp only [SaddleShell.Side.slack] at a b
    linarith)
  have a := congrArg Prod.snd (leaf_segment G j₀ i P 0)
  have b := congrArg Prod.snd (leaf_segment G j₀ i P 1)
  rw [seam_read,h] at a b
  simp only [mix] at a b
  exfalso
  linarith only [inc,a,b,span_pos i]

#print axioms SaddlePolygon.Ortho.order
#print axioms SaddlePolygon.Ortho.reverse_leaf
end SaddlePolygon.Ortho
