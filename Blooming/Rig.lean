import WholeAngles
import KinematicRelease

namespace FreeNet
noncomputable section
open SaddleKin
variable {E V : Type} [Fintype E] [Fintype V]

def rho (E V : Type) [Fintype E] [Fintype V] := (paper E V).r
theorem tiny (E V : Type) [Fintype E] [Fintype V] :
    SaddleMount.Pair.Small (rho E V) := (paper E V).small

def side : Pin E V → Side
  | .inl _ => .left
  | .inr _ => .right
def ix : Pin E V → ℕ
  | .inl l => num l
  | .inr k => num k

theorem range (i : Pin E V) : 1 ≤ ix i ∧ (ix i : ℝ) ≤ 1 / rho E V := by
  rcases i with l|k
  · exact ⟨(num_range l).1, ((paper E V).rows l).2.trans (by
      change (paper E V).imax ≤ 1 / (paper E V).r
      linarith [(paper E V).im])⟩
  · exact ⟨(num_range k).1, ((paper E V).cols k).2.trans (by
      change (paper E V).jmax ≤ 1 / (paper E V).r
      linarith [(paper E V).jm])⟩

abbrev sc (E V : Type) [Fintype E] [Fintype V] := Bridge.scale (tiny E V)

def rig (E V : Type) [Fintype E] [Fintype V] : Layout E V :=
  { paper E V with
    A := fun l => (Side.left.mount (sc E V)).A (num l)
    B := fun k => (Side.right.mount (sc E V)).A (num k)
    ha := fun l => Bridge.slopes_ok (tiny E V) .left (num_range l).1
      (range (V := V) (.inl l)).2
    hb := fun k => Bridge.slopes_ok (tiny E V) .right (num_range k).1
      (range (E := E) (.inr k)).2 }

def flat (i : Pin E V) := (side i).flat (sc E V) (ix i)

def asSpin (x : Pin E V → ℝ) : Angles E V :=
  fun i => (U ((rig E V).dir i) (x i),B ((rig E V).dir i) (x i))

def advance (a : State E V) (i : Pin E V) : ℝ :=
  chart (1/(rho E V)^3) ((rho E V)^24) (signal a i)

theorem start_angles (a : State E V) :
    asSpin (advance a) = (rig E V).angles a := by
  funext i
  have t : advance a i = (rig E V).q * signal a i := by
    rw [advance,Bridge.chart_eq (tiny E V)]
    change (rho E V)^27 * _ / 2 = (rho E V)^27 / 2 * _
    ring
  unfold asSpin
  rw [t]
  rfl

theorem spin_cont : Continuous (asSpin (E := E) (V := V)) := by
  apply continuous_pi
  intro i
  unfold asSpin U B
  fun_prop (disch := intro t; exact (chart_pos _ _).ne')

def original (i : Pin E V) (y z : ℝ) := match i with
  | .inl l => (rig E V).ptL l y z
  | .inr k => (rig E V).ptR k y z

def moved (b : Angles E V) (i : Pin E V) (y z : ℝ) := match i with
  | .inl l => (rig E V).rotL b l y z
  | .inr k => (rig E V).rotR b k y z

theorem placement (x : Pin E V → ℝ) (i : Pin E V) (y z : ℝ) :
    moved (asSpin x) i y z =
      (side i).rotate (sc E V) (ix i) (x i) (original i y z) := by
  have h := ((side i).plate (sc E V) (range i).1 (range i).2).dpos.ne'
  let r := rho E V
  let K := r^10
  let M := 1/r^3
  let t := center (1/r) (1/r^40) (ix i)
  cases i with
  | inl l =>
    have hp : leftPlane (num l) (2*r^20*num l) K ((rig E V).A l)
        ((rig E V).ptL l y z) := rfl
    exact (left_turn h hp M 0 (x (.inl l))).trans (left_turn h hp M t _).symm
  | inr k =>
    have hp : rightPlane (num k) (2*r^20*num k) K ((rig E V).B k)
        ((rig E V).ptR k y z) := rfl
    exact (right_turn h hp M 0 (x (.inr k))).trans (right_turn h hp M t _).symm

end
end FreeNet
