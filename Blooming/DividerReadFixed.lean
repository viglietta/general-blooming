import WholeFrame

noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge
open SaddleKin SaddleShell Real
open scoped Classical
set_option maxHeartbeats 700000

abbrev X : Point := (1,0,0)
abbrev Y : Point := (0,1,0)
abbrev Z (w : ℝ) : Point := (0,0,w)
def Rigid (f : Point → Point) := ∀ p q, sqDist (f p) (f q) = sqDist p q

structure Fixed (f : Point → Point) : Prop where
  rigid : Rigid f
  axis : ∀ z, f (Z z) = Z z

variable {f : Point → Point}

theorem pinned {a b : ℝ} (ne : a ≠ b) (h : Rigid f) (ha : f (Z a) = Z a)
    (hb : f (Z b) = Z b) : Fixed f := by
  refine ⟨h,fun z => ?_⟩
  have u := h (Z z) (Z a)
  have v := h (Z z) (Z b)
  rw [ha] at u
  rw [hb] at v
  generalize f (Z z) = P at *
  simp only [sqDist,sub_zero] at u v
  have e : P.2.2 = z := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linarith only [u,v]
  rw [e] at u
  exact Prod.ext (by change P.1 = 0; nlinarith [sq_nonneg P.2.1])
    (Prod.ext (by change P.2.1 = 0; nlinarith [sq_nonneg P.1]) e)

namespace Fixed
variable (h : Fixed f)
include h

theorem norm (p : Point) :
    (f p).2.2 = p.2.2 ∧ (f p).1^2+(f p).2.1^2 = p.1^2+p.2.1^2 := by
  have a := h.rigid p (Z 0)
  have b := h.rigid p (Z 1)
  rw [h.axis] at a b
  simp only [sqDist,sub_zero] at a b
  have e : (f p).2.2 = p.2.2 := by linarith
  exact ⟨e,by rw [e] at a; linarith only [a]⟩

theorem dot2 (p q : Point) :
    (f p).1*(f q).1+(f p).2.1*(f q).2.1 = p.1*q.1+p.2.1*q.2.1 := by
  have a := h.rigid p q
  unfold sqDist at a
  rw [(h.norm p).1,(h.norm q).1] at a
  linarith only [a,(h.norm p).2,(h.norm q).2]

def det (f : Point → Point) := (f X).1*(f Y).2.1 - (f X).2.1*(f Y).1

theorem length : (f X).1^2+(f X).2.1^2 = 1 := by simpa [X] using (h.norm X).2

theorem orth : (f X).1*(f Y).1+(f X).2.1*(f Y).2.1 = 0 := by
  simpa [X,Y] using h.dot2 X Y

theorem unit_det : det f ^ 2 = 1 := by
  have v : (f Y).1^2+(f Y).2.1^2 = 1 := by simpa [Y] using (h.norm Y).2
  rw [show det f ^ 2 = ((f X).1^2+(f X).2.1^2)*((f Y).1^2+(f Y).2.1^2) -
    ((f X).1*(f Y).1+(f X).2.1*(f Y).2.1)^2 by unfold det; ring,h.length,v,h.orth]
  norm_num

theorem turned (pos : det f = 1) :
    (f Y).1 = -(f X).2.1 ∧ (f Y).2.1 = (f X).1 := by
  unfold det at pos
  constructor
  · linear_combination (f X).1*h.orth - (f X).2.1*pos - (f Y).1*h.length
  · linear_combination (f X).2.1*h.orth + (f X).1*pos - (f Y).2.1*h.length

theorem formula (pos : det f = 1) (p : Point) :
    f p = ((f X).1*p.1 - (f X).2.1*p.2.1,(f X).2.1*p.1+(f X).1*p.2.1,p.2.2) := by
  have u := h.dot2 p X
  have v := h.dot2 p Y
  rw [(h.turned pos).1,(h.turned pos).2] at v
  simp only [X,mul_one,mul_zero,add_zero,zero_add] at u v
  refine Prod.ext ?_ (Prod.ext ?_ (h.norm p).1)
  · dsimp only
    linear_combination (f X).1*u - (f X).2.1*v - (f p).1*h.length
  · dsimp only
    linear_combination (f X).2.1*u + (f X).1*v - (f p).2.1*h.length

theorem spin {d : V} (hd : 0 < sq d) (pos : det f = 1) :
    Spin.valid d (extract d 0 (f X)) ∧ ∀ p, circleMap d (extract d 0 (f X)) p = f p := by
  have m : planeMove (fun r z => f (r,0,z)) := by
    refine ⟨h.axis,fun r z u v => ?_⟩
    rw [h.rigid]
    simp [sqDist]
  refine ⟨(m.extracted hd 0).1,fun p => ?_⟩
  have a := components hd 0 (f X)
  simp only [cos_zero,sin_zero,mul_one,mul_zero,sub_zero,add_zero] at a
  rw [h.formula pos p,circleMap,a.1,a.2]

end Fixed

open Fixed in
theorem positive {U : Type} [TopologicalSpace U] [PreconnectedSpace U]
    (g : U → Point → Point) (fix : ∀ t, Fixed (g t)) (c : ∀ p, Continuous fun t => g t p)
    {s : U} (start : det (g s) = 1) (t : U) : det (g t) = 1 := by
  have cont : Continuous (fun t => det (g t)) := by unfold det; fun_prop
  by_contra no
  have low : det (g t) < 0 := by
    rcases sq_eq_one_iff.mp (fix t).unit_det with h|h
    · contradiction
    linarith
  obtain ⟨u,h⟩ := intermediate_value_univ t s cont
    (show 0 ∈ Set.Icc (det (g t)) (det (g s)) from ⟨low.le,by rw [start]; norm_num⟩)
  change det (g u) = 0 at h
  have e := (fix u).unit_det
  rw [h] at e
  norm_num at e

#print axioms Fixed.spin
#print axioms positive
end FreeNet.Distributed.Twelve.Hinge
