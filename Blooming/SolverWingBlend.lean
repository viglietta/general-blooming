import SolverWingBasis

noncomputable section
namespace TriangleTree
open SaddleKin
set_option maxHeartbeats 450000

namespace Scale

def chord (s t : ℝ) (x y : V) := SaddleKin.add (sm s x) (sm t y)
def mean (w f g : ℝ) := (1-w)*f + w*g

def twice (a : ℝ) := 2*a + 2*a
def rest (H : ℝ) := twice (ch H) + H*(2*10000) + H*(2*10000)

structure Ribbon (r H F : ℝ) (v : V) : Prop where
  transverse : Bound r 27 (twice (cq H)) v.x
  longitudinal : Bound r 54 (twice (cv H)) v.y
  height : Bound r 46 (rest H) (v.z+F)

structure Blend (r H s t w : ℝ) : Prop where
  left : |s| ≤ 2
  right : |t| ≤ 2
  first : Bound r 2 H (s-(1-w))
  last : Bound r 2 H (t-w)

variable {r H s t w f g : ℝ} {x y : V}

theorem Blend.combine (a : Blend r H s t w)
    {j : ℕ} {k X Y : ℝ} (u : Bound r j k X) (v : Bound r j k Y) :
    Bound r j (twice k) (s*X + t*Y) := by
  simpa only [Nat.zero_add,twice] using
    ((Bound.const r a.left).mul u).add ((Bound.const r a.right).mul v)

theorem Blend.interpolate (a : Blend r H s t w) (p : 0 ≤ r) (q : r ≤ 1)
    (u : Deflection r H f x) (v : Deflection r H g y)
    (b : Bound r 44 (2*10000) f) (c : Bound r 44 (2*10000) g) :
    Ribbon r H (mean w f g) (chord s t x y) := by
  refine ⟨a.combine u.transverse v.transverse,a.combine u.longitudinal v.longitudinal,?_⟩
  have h := (((a.combine u.height v.height).weaken (j:=46) (by decide) p q).sub
    (a.first.mul b)).sub (a.last.mul c)
  rw [show s*(x.z+f) + t*(y.z+g) - (s-(1-w))*f - (t-w)*g =
    (chord s t x y).z + mean w f g by simp only [chord,SaddleKin.add,sm,mean]; ring] at h
  exact h

theorem mean_bounds {d : ℝ} (a : 0 ≤ w) (b : w ≤ 1) (u : 0 ≤ f) (v : 0 ≤ g)
    (h : f ≤ d) (k : g ≤ d) : 0 ≤ mean w f g ∧ mean w f g ≤ d := by
  have c := sub_nonneg.mpr b
  refine ⟨add_nonneg (mul_nonneg c u) (mul_nonneg a v),?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left h c)
    (mul_le_mul_of_nonneg_left k a)).trans_eq (by ring)

#print axioms Blend.interpolate
end Scale
end TriangleTree
