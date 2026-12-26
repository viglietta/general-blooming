import SolverSampleShellAround
import SolverSampleShellSigned
import SolverSampleLayoutGap
import SolverFanPreimage

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Grid
open SaddleKin (V dot sm sub coords)
open Attach Attach.Backbone
open Clear.Order.Layout.Axis (depth cut)
open TriangleTree.Blade (source source_spec)
open SaddlePolygon.Ortho (Iso d2 mix)
variable {r : ℝ} {a c : V}

def turn (e : ℝ) : Iso where
  f x := (x.2 - e,x.1)
  affine x y u := by simp only [mix,Prod.mk.injEq]; exact ⟨by ring,trivial⟩
  metric x y := by simp only [d2]; ring

theorem normal_at {n : ℕ} (A : Polygon n) (i : Fin (n+1))
    {e : ℝ} (u : (A.p i).2 = e) (v : (A.p (i+1)).2 = e)
    (w : e ≤ (A.p (i-1)).2) (P : Point) :
    line (A.normal i 0) P = e - P.2.1 := by
  have p := A.signed i (turn e) (sub_eq_zero.mpr u) (sub_eq_zero.mpr v)
    (sub_nonneg.mpr w) (P.1,P.2.1)
  simp only [Side.slack,turn] at p
  unfold line excess
  linarith only [p]

namespace Base
variable (G : Base r a c)

theorem length (h : Backbone r a c) : 2 ≤ span a c := by
  obtain ⟨x,y,_⟩ := reach_large h.toSmall
  have k : 2 ≤ a.x-c.x := by
    rw [show 6/r = 6*(1/r) by ring] at y
    linarith only [x,y,h.bx,abs_le.mp h.ax]
  have p := Real.sq_sqrt (SaddleKin.sq_nn (sub c a))
  change span a c ^ 2 = _ at p
  simp only [SaddleKin.sq,dot,sub] at p
  by_contra! l
  have q := mul_pos (sub_pos.mpr l) (show 0 < 2 + span a c by linarith only [h.positive])
  linarith only [p,q,pow_le_pow_left₀ (by norm_num) k 2,
    sq_nonneg (c.y-a.y),sq_nonneg (c.z-a.z)]

theorem scaled (h : Backbone r a c) :
    r^200 ≤ cut r a c / 2 / span a c := by
  rw [le_div_iff₀ h.positive,cut]
  have e : depth a c c = span a c ^ 2 := by
    rw [span,Real.sq_sqrt (SaddleKin.sq_nn _)]
    simp only [depth,SaddleKin.sq,dot,sub]
    ring
  rw [e]
  have z := (pow_pos h.pos 200).le
  generalize r^200 = t at z ⊢
  linarith only [mul_nonneg z (mul_nonneg h.positive.le (sub_nonneg.mpr (length h)))]

theorem coordinate (P : Point) :
    (G.frame.basis P).2.2 = depth a c (SaddleKin.point P) / span a c := by
  change dot (direction a c) (sub (SaddleKin.point P) a) = _
  simp only [depth,direction,sm,dot,sub,div_eq_mul_inv]
  ring

theorem measured {n : ℕ} (A : Polygon n) (P : Point) :
    (source (G.right A).E P).2.1 = depth a c (SaddleKin.point P) / span a c := by
  have e := G.right_read A (source (G.right A).E P)
  rw [source_spec] at e
  exact (congrArg (fun Q : Point => Q.2.2) e.symm).trans (G.coordinate P)

#print axioms scaled
#print axioms measured
#print axioms normal_at
end Base
end Grid
end TriangleTree.Book.Jacket
