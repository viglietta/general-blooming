import SolverWingPrecision

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open SaddleShell (Point)

def NearPoint (δ : ℝ) (p q : Point) : Prop :=
  |p.1-q.1| ≤ δ ∧ |p.2.1-q.2.1| ≤ δ ∧ |p.2.2-q.2.2| ≤ δ

structure NearFace (δ : ℝ) (a b : Face) : Prop where
  tip : NearPoint δ a.apex b.apex
  low : NearPoint δ a.lo b.lo
  high : NearPoint δ a.hi b.hi

variable {δ : ℝ} {a b : Face} {w : Weights}

namespace NearFace

theorem component {p q t u v z : ℝ}
    (h : w.middle) (k : |w.a| ≤ 1) (i : |p-u| ≤ δ) (j : |q-v| ≤ δ) (l : |t-z| ≤ δ) :
    |(w.a*p+w.b*q+(1-w.a-w.b)*t) - (w.a*u+w.b*v+(1-w.a-w.b)*z)| ≤ 3*δ := by
  have v₀ : 0 ≤ 1-w.a-w.b := by linarith only [h.2]
  have d : 0 ≤ δ := le_trans (abs_nonneg _) i
  rw [show w.a*p+w.b*q+(1-w.a-w.b)*t - (w.a*u+w.b*v+(1-w.a-w.b)*z) =
    w.a*(p-u)+w.b*(q-v)+(1-w.a-w.b)*(t-z) by ring]
  refine (abs_add_le _ _).trans (le_trans (add_le_add (abs_add_le _ _) (le_refl _)) ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos h.1,abs_of_nonneg v₀]
  linarith only [mul_le_mul k i (abs_nonneg _) zero_le_one,
    mul_le_mul_of_nonneg_left j h.1.le,mul_le_mul_of_nonneg_left l v₀,
    mul_le_mul_of_nonneg_right (abs_le.mp k).1 d]

theorem evaluation (e : NearFace δ a b) (h : w.middle) (k : |w.a| ≤ 1) :
    NearPoint (3*δ) (a.atPoint w) (b.atPoint w) :=
  ⟨component h k e.tip.1 e.low.1 e.high.1,
    component h k e.tip.2.1 e.low.2.1 e.high.2.1,
    component h k e.tip.2.2 e.low.2.2 e.high.2.2⟩

end NearFace

private theorem enlarge {p q t u : ℝ}
    (h : |p-q| ≤ 3*δ) (g : |p+1/12*(t-p)-(q+1/12*(u-q))| ≤ 3*δ) :
    |t-u| ≤ 69*δ := by
  rw [abs_le] at h g ⊢
  constructor <;> linarith only [h,g]

def Sample.Tiny (s : Sample) := ∀ x : Vec, (∀ i, |x i| ≤ 1/12) → |(s.weights x).a| ≤ 1

theorem Sample.stable {s : Sample} (c : s.Clear) (t : s.Tiny) (e : NearFace δ a b)
    (x : Vec) (u : ∀ i, |x i| ≤ 1) : NearPoint (69*δ) (s.point x a) (s.point x b) := by
  have hz : ∀ i, |(0:Vec) i| ≤ 1/12 := by intro i; norm_num
  have hs : ∀ i, |((1/12:ℝ) • x) i| ≤ 1/12 := by
    intro i
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/12)]
    exact mul_le_of_le_one_right (by norm_num) (u i)
  have p := e.evaluation (s.inside _ c hz) (t _ hz)
  have q : NearPoint (3*δ) (s.point ((1/12:ℝ) • x) a) (s.point ((1/12:ℝ) • x) b) :=
    e.evaluation (s.inside _ c hs) (t _ hs)
  have mix (f : Face) : s.point ((1/12:ℝ) • x) f =
      s.point 0 f + (1/12:ℝ) • (s.point x f - s.point 0 f) := by
    simpa only [zero_add] using s.mix 0 x (1/12) f
  rw [mix,mix] at q
  exact ⟨enlarge p.1 q.1,enlarge p.2.1 q.2.1,enlarge p.2.2 q.2.2⟩

#print axioms Sample.stable
end TriangleTree.Crossing
