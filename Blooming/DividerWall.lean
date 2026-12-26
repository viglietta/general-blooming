import DistributedBraces
import GuardChord

noncomputable section
namespace FreeNet.Distributed.Divider
open SupportGuard SaddleMount SaddlePolygon
open SaddleMount.GuardChord

variable {D R r s c : ℝ} {T : ℕ → ℝ} {m : ℕ}

def movingError (p : Sample) (m : ℕ) (t s c : ℝ) :=
  -(t/4) - (delta s c p.first p.second + (∑ n ∈ Finset.range m, p.prior n) + p.bias)
def fixedError (p : Sample) (m : ℕ) (t : ℝ) :=
  t/4 + (∑ n ∈ Finset.range m, p.reference n) + p.refBias

theorem margin {p : Sample} (S : Scales D T) (g : p.Good D R T m)
    (circle : s^2+c^2 = 1) (hc : 0 ≤ c) (hs : |s| = T m) (scale : T m * R ≤ 1/200)
    (large : s*p.ideal ≤ -(T m/2)) (bounded : |p.ideal| ≤ D)
    (tiny : 2*D*T m ≤ r^44) :
    Crossing r (T m/40) (movingError p m (T m) s c) ∧
      Crossing r (T m/40) (fixedError p m (T m)) := by
  have err := own_error circle hc hs.le g.lever g.radial scale
  have lo := S.accumulate g.prior
  have hi := S.accumulate g.reference
  have scale' : T m ≤ D*T m := by
    simpa using mul_le_mul_of_nonneg_right S.lever (S.pos m).le
  have bd : |s*p.ideal| ≤ D*T m := by
    rw [abs_mul,hs,mul_comm]
    exact mul_le_mul_of_nonneg_right bounded (S.pos m).le
  have sm : T m ≤ r^44 := by linarith only [scale',S.pos m,tiny]
  unfold movingError fixedError
  constructor
  · refine .guard (T m) (S.pos m) sm rfl ?_ ?_
    · linarith only [abs_le.mp err,abs_le.mp lo,abs_le.mp g.bias,large,S.pos m]
    · linarith only [abs_le.mp err,abs_le.mp lo,abs_le.mp g.bias,abs_le.mp bd,tiny,S.pos m,scale']
  · refine .guard (T m) (S.pos m) sm rfl ?_ ?_ <;>
      linarith only [abs_le.mp hi,abs_le.mp g.refBias,S.pos m,sm]

theorem choose_end {p : Bool → Sample} (S : Scales D T) (g : ∀ b, (p b).Good D R T m)
    (circle : s^2+c^2 = 1) (hc : 0 ≤ c) (hs : |s| = T m) (scale : T m * R ≤ 1/200)
    (l : (p false).ideal ≤ -(1/2)) (h : 1/2 ≤ (p true).ideal)
    (bounded : ∀ b, |(p b).ideal| ≤ D) (tiny : 2*D*T m ≤ r^44) :
    ∃ b, Crossing r (T m/40) (movingError (p b) m (T m) s c) ∧
      Crossing r (T m/40) (fixedError (p b) m (T m)) := by
  rcases le_total 0 s with a|a
  · refine ⟨false,margin S (g false) circle hc hs scale ?_ (bounded false) tiny⟩
    rw [abs_of_nonneg a] at hs
    linarith only [mul_le_mul_of_nonneg_left l a,hs]
  · refine ⟨true,margin S (g true) circle hc hs scale ?_ (bounded true) tiny⟩
    rw [abs_of_nonpos a] at hs
    linarith only [mul_le_mul_of_nonpos_left h a,hs]

structure FullTest (r offset e : ℝ) (G : Set Point) (x z : ℝ) where
  s : ℝ
  I : ℝ
  A : ℝ
  j : ℝ
  h : ℝ
  m : ℝ
  u : ℝ
  i : ℝ
  t : ℝ
  Y : ℝ
  hs : s*s=1
  hI : |I| ≤ 2/r
  hA : |A| ≤ 2*r^39
  hj : 1 ≤ j
  hj' : j ≤ 1/r
  hh : |h| ≤ 2*r^18
  hm : |m| ≤ 2*r^19
  hu : 1 ≤ u
  hu' : u ≤ 501/500
  hi₀ : |i| ≤ 1/2
  ht : |t| ≤ 4
  hY : |Y| ≤ 1
  hx : x = j + r^24*t + r^28*Y
  he : s*z - (h + m*(x-j)) = e
  lo : (chord h m j offset).graph s (GuardChord.left r j (-4)) ∈ G
  hi' : (chord h m j offset).graph s (GuardChord.right r j 4) ∈ G
  atHinge : attachment r s I A (-reach r*u+i) ∈ G

theorem FullTest.inside {e o x z : ℝ} {G : Set Point} (P : FullTest r o e G x z)
    (hr : Pair.Small r) (good : Crossing r o e) : (x,z) ∈ interior (convexHull ℝ G) := by
  apply in_blade P.lo P.hi' P.atHinge
  exact (cap_removed hr P.hs P.hI P.hA P.hj P.hj' P.hh P.hm P.hu P.hu' P.hi₀
    le_rfl le_rfl (abs_le.mp P.ht).1 (abs_le.mp P.ht).2 P.hY P.hx (P.he.symm ▸ good)).2

#print axioms choose_end
#print axioms FullTest.inside
end FreeNet.Distributed.Divider
