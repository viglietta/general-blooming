import StripLinkFinal
import DividerPhaseInside

noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge.Graph
open SaddleShell SaddleShell.ActualFaces SaddleMount GuardChord
open Travel
open scoped Classical
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512

abbrev XY := SaddlePolygon.Point

structure Line where
  c : ℝ
  u : ℝ
  v : ℝ

def Line.eval (L : Line) (x : XY) := L.c + L.u*x.1 + L.v*x.2
def Line.map (L : Line) (x : XY) : Point := (L.eval x,x)

theorem Line.aff (L : Line) : AffineBlade L.map := by
  intro p q r a
  ext <;> simp [Line.map,Line.eval] <;> ring

theorem Line.linear (L : Line) (x y : XY) (a : ℝ) :
    L.eval (x + a • (y-x)) = L.eval x + a*(L.eval y-L.eval x) := by
  simp [Line.eval]
  ring

def covers (C : Set Point) (x : XY) := ∃ w, (w,x) ∈ C

theorem line {C : Set Point} (flat : PlanarFace C) {z : XY} {s : ℝ} (hs : 0 < s)
    (disk : ∀ x ∈ Metric.ball z s, covers C x) :
    ∃ L : Line, ∀ p ∈ C, L.map p.2 = p := by
  obtain ⟨p,q,d,h⟩ := flat
  let a := sqDist (0:Point) p - sqDist (0:Point) q
  let b := 2*(q.1-p.1)
  let c := 2*(q.2.1-p.2.1)
  let e := 2*(q.2.2-p.2.2)
  have eq (x : Point) (m : x ∈ C) : a+b*x.1+c*x.2.1+e*x.2.2 = 0 := by
    have t := h x m
    simp only [a,b,c,e,sqDist,Prod.fst_zero,Prod.snd_zero] at t ⊢
    linear_combination t
  have bn : b ≠ 0 := by
    intro w
    have f (x : XY) (m : x ∈ Metric.ball z s) : a+c*x.1+e*x.2 = 0 := by
      obtain ⟨k,m⟩ := disk x m
      simpa only [w,zero_mul,add_zero] using eq _ m
    have g := f z (Metric.mem_ball_self hs)
    have i := f (z.1+s/2,z.2) (by
      rw [Metric.mem_ball,dist_eq_norm]
      simp [Prod.norm_def,Real.norm_eq_abs,abs_of_pos hs,hs])
    have j := f (z.1,z.2+s/2) (by
      rw [Metric.mem_ball,dist_eq_norm]
      simp [Prod.norm_def,Real.norm_eq_abs,abs_of_pos hs,hs])
    dsimp only at i j
    have cs : c*s = 0 := by linarith
    have es : e*s = 0 := by linarith
    have cc := (mul_eq_zero.mp cs).resolve_right hs.ne'
    have ee := (mul_eq_zero.mp es).resolve_right hs.ne'
    apply d
    unfold b at w
    unfold c at cc
    unfold e at ee
    ext <;> linarith
  refine ⟨⟨-a/b,-c/b,-e/b⟩,fun x hx => Prod.ext ?_ rfl⟩
  simp only [Line.map,Line.eval]
  field_simp
  linarith only [eq x hx]

end FreeNet.Distributed.Twelve.Hinge.Graph
end
