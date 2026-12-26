import KinematicBounds

noncomputable section
namespace SaddleKin

inductive Side | left | right

namespace Side

variable {n T M E K L δ : ℝ} (d : Side) (s : Scale n T M E K L δ)

def base (M : ℝ) := match d with
  | left => M
  | right => -M

def X : V → ℝ := match d with
  | left => V.x
  | right => V.y

def Y : V → ℝ := match d with
  | left => V.y
  | right => V.x

def axis (K A : ℝ) : V := match d with
  | left => leftD K A
  | right => rightD K A

def rate (a K A : ℝ) : ℝ := match d with
  | left => slope a K A
  | right => -slope a K A

def factor (a K A : ℝ) : ℝ → ℝ := match d with
  | left => fL a K A
  | right => fR a K A

def hinge (M K I A : ℝ) : ℝ → V := match d with
  | left => leftH M K I A
  | right => rightH M K I A

def plane (i a K A : ℝ) : V → Prop := match d with
  | left => leftPlane i a K A
  | right => rightPlane i a K A

include s in
theorem base_bound : |d.base M| ≤ M := by
  have h : 0 ≤ M := by linarith [s.deep, s.big]
  cases d <;> simp [base,abs_of_nonneg h]

def mount : Chain n T := chain s (d.base M) (d.base_bound s)
def Dvec (i : ℕ) := d.axis K ((d.mount s).A i)
def centerPt (i : ℕ) (t : ℝ) := d.hinge M K ((d.mount s).I i) ((d.mount s).A i) t
def rotate (i : ℕ) := turn (d.Dvec s i) (d.centerPt s i (center n T i))
def tiltRate (i : ℕ) := d.rate (L*i) K ((d.mount s).A i)
def gapFactor (i : ℕ) := d.factor (L*i) K ((d.mount s).A i)
def flat (i : ℕ) := firstFlat (d.Dvec s i) (d.tiltRate s i)

def Core (i : ℕ) (p : V) :=
  d.plane i (L*i) K ((d.mount s).A i) p ∧ |d.Y p| ≤ n ∧ |Q M K p - M| ≤ 2*E

def Panel (i : ℕ) (p : V) :=
  ∃ (c t : ℝ) (u : V), 0 ≤ c ∧ c ≤ 1 ∧ |t-center n T i| ≤ 1/2 ∧
    d.Core s i u ∧ p = add (sm (1-c) (d.centerPt s i t)) (sm c u)

variable {i : ℕ} {p : V} (hi : 1 ≤ i) (hin : (i:ℝ) ≤ n)

theorem pinned (i : ℕ) (r t : ℝ) :
    d.rotate s i r (d.centerPt s i t) = d.centerPt s i t := by
  cases d
  · exact left_fixed _ _ _ _ _ _ _
  · exact right_fixed _ _ _ _ _ _ _

theorem hinge_q (i : ℕ) (t : ℝ) : Q M K (d.centerPt s i t) = 0 := by
  cases d <;> simp [Q, centerPt, hinge, leftH, rightH]

theorem hinge_gap (i : ℕ) (t : ℝ) :
    d.X (d.centerPt s i t) = (d.mount s).F i t ∧ d.Y (d.centerPt s i t) = t := by
  cases d <;> exact ⟨rfl,rfl⟩

theorem mix (p u : V) (c : ℝ) :
    d.X (add (sm (1-c) p) (sm c u)) = (1-c)*d.X p + c*d.X u ∧
    d.Y (add (sm (1-c) p) (sm c u)) = (1-c)*d.Y p + c*d.Y u := by
  cases d <;> exact ⟨rfl,rfl⟩

include hi hin

theorem plate : Plate K (L*i) ((d.mount s).A i) :=
  mounted_plate s (d.base_bound s) hi hin

theorem norm_axis : 1 ≤ sq (d.Dvec s i) ∧ sq (d.Dvec s i) ≤ 1+K := by
  have a := (d.plate s hi hin).axes
  cases d
  · exact a.1
  · exact a.2

theorem rate_bound : |d.tiltRate s i| ≤ 2*K := by
  have a := (d.plate s hi hin).cBound
  cases d
  · exact a
  · unfold tiltRate rate
    simpa only [abs_neg] using a

theorem error (r : ℝ) : |d.gapFactor s i r - U (d.Dvec s i) r| ≤ 20*K := by
  have a := (d.plate s hi hin).factors r
  cases d
  · exact a.1
  · exact a.2

theorem flat_bound : 1/2 ≤ d.gapFactor s i (d.flat s i) := by
  have a := (d.plate s hi hin).flatLarge
  cases d
  · exact a.1
  · exact a.2

theorem core_move (hp : d.Core s i p) (r : ℝ) :
    |d.Y (d.rotate s i r p)| ≤ 2*n ∧
    d.X (d.rotate s i r p) - (d.mount s).F i (d.Y (d.rotate s i r p)) =
      Q M K p * d.gapFactor s i r ∧
    Q M K (d.rotate s i r p) = Q M K p * ratio (d.Dvec s i) (d.tiltRate s i) r := by
  have g := d.plate s hi hin
  have h := g.dpos.ne'
  have hu := (motion_bounds (d.norm_axis s hi hin).1 r).1
  have hb := B_bound (d.norm_axis s hi hin).1 r
  have hn : |-alpha (L*i) K ((d.mount s).A i)| ≤ K := by
    rw [abs_neg,abs_of_nonneg g.tilt.1]
    exact g.tilt.2
  rcases hp with ⟨h₀,h₁,h₂⟩
  cases d
  · refine ⟨?_,gap_left h h₀ M (center n T i) r,height_left h h₀ M (center n T i) r⟩
    unfold rotate Dvec centerPt
    change |(turn (leftD K _) (leftH M K (intercept i (L*i) M K) _ _) r p).y| ≤ _
    rw [left_turn h h₀]
    exact core_shift s g h₂ hu hb hn g.transverse.1 h₁
  · refine ⟨?_,gap_right h h₀ M (center n T i) r,height_right h h₀ M (center n T i) r⟩
    unfold rotate Dvec centerPt
    change |(turn (rightD K _) (rightH M K (intercept i (L*i) (-M) K) _ _) r p).x| ≤ _
    rw [right_turn h h₀]
    exact core_shift s g h₂ hu hb hn g.transverse.2 h₁

theorem panel_move (hp : d.Panel s i p) (r : ℝ) :
    Projected n M E (center n T i) (d.Y (d.rotate s i r p)) (Q M K p) ∧
    d.X (d.rotate s i r p) - (d.mount s).F i (d.Y (d.rotate s i r p)) =
      Q M K p * d.gapFactor s i r ∧
    Q M K (d.rotate s i r p) = Q M K p * ratio (d.Dvec s i) (d.tiltRate s i) r := by
  obtain ⟨c,t,u,hc,hc',ht,hu,rfl⟩ := hp
  have mv := interpolate_turn _ _ u _ _ c (d.pinned s i r t)
  have ⟨e,f,g⟩ := d.core_move s hi hin hu r
  have ⟨x,y⟩ := d.mix (d.centerPt s i t) (d.rotate s i r u) c
  have ⟨hx,hy⟩ := d.hinge_gap s i t
  rw [hx] at x
  rw [hy] at y
  unfold rotate at *
  rw [mv, interpolate_Q u _ c (d.hinge_q s i t), x, y,
    interpolate_Q _ _ c (d.hinge_q s i t), g]
  refine ⟨⟨c,t,_,_,hc,hc',ht,e,hu.2.2,rfl,rfl⟩,?_,by ring⟩
  unfold Chain.F line at *
  linarith [congrArg (c * ·) f]

end Side
end SaddleKin
