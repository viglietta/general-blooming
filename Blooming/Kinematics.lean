import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

noncomputable section

namespace SaddleKin

@[ext] structure V where
  x : ℝ
  y : ℝ
  z : ℝ

def add (p q : V) : V := ⟨p.x + q.x, p.y + q.y, p.z + q.z⟩
def sub (p q : V) : V := ⟨p.x - q.x, p.y - q.y, p.z - q.z⟩
def sm (a : ℝ) (p : V) : V := ⟨a*p.x, a*p.y, a*p.z⟩
def dot (p q : V) := p.x*q.x + p.y*q.y + p.z*q.z
def sq (p : V) := dot p p
def cross (d p : V) : V :=
  ⟨d.y*p.z - d.z*p.y, d.z*p.x - d.x*p.z, d.x*p.y - d.y*p.x⟩

theorem sq_nn (p : V) : 0 ≤ sq p := by
  unfold sq dot
  nlinarith [sq_nonneg p.x, sq_nonneg p.y, sq_nonneg p.z]

def U (d : V) (r : ℝ) := 2*r / (1 + sq d*r^2)
def B (d : V) (r : ℝ) := 2*r^2 / (1 + sq d*r^2)

theorem chart_pos (d : V) (r : ℝ) : 0 < 1 + sq d*r^2 :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nn d) (sq_nonneg r))

theorem circle (d : V) (r : ℝ) : U d r ^ 2 + sq d * B d r ^ 2 = 2 * B d r := by
  unfold U B
  have := (chart_pos d r).ne'
  field_simp

def transform (d : V) (u b : ℝ) (w : V) : V :=
  add w (add (sm u (cross d w)) (sm b (cross d (cross d w))))

def turn (d h : V) (r : ℝ) (p : V) :=
  add h (transform d (U d r) (B d r) (sub p h))

theorem turn_origin (d h p : V) : turn d h 0 p = p := by
  ext <;> simp [turn, transform, add, sub, sm, U, B]

theorem pins (d h : V) (r t : ℝ) : turn d h r (add h (sm t d)) = add h (sm t d) := by
  ext <;> simp only [turn, transform, add, sub, sm, cross] <;> ring

private theorem norm_expansion (d w : V) (u b : ℝ) :
    sq (transform d u b w) = sq w + (u^2 + sq d*b^2 - 2*b) * sq (cross d w) := by
  simp only [sq, dot, transform, add, sm, cross]
  ring

private theorem differences (d h p q : V) (r : ℝ) :
    sub (turn d h r p) (turn d h r q) = transform d (U d r) (B d r) (sub p q) := by
  ext <;> simp only [sub, turn, transform, add, sm, cross] <;> ring

theorem isometry (d h p q : V) (r : ℝ) :
    sq (sub (turn d h r p) (turn d h r q)) = sq (sub p q) := by
  rw [differences, norm_expansion, circle, sub_self, zero_mul, add_zero]

theorem continuous_turn (d h p : V) (f : V → ℝ)
    (hf : f = V.x ∨ f = V.y ∨ f = V.z) : Continuous fun r => f (turn d h r p) := by
  have hd : ∀ r : ℝ, 1 + sq d * r^2 ≠ 0 := fun r => (chart_pos d r).ne'
  rcases hf with rfl | rfl | rfl <;>
    simp only [turn, transform, add, sm, U, B] <;> fun_prop (disch := apply hd)

def Q (M K : ℝ) (p : V) := M + K*(p.x - p.y) - p.z
def D (a K : ℝ) := 1 - a*K
def alpha (a K A : ℝ) := D a K * A + a*K
def intercept (i a M K : ℝ) := (i + a*M) / D a K
def line (I A y : ℝ) := I + A*y

def leftH (M K I A t : ℝ) : V :=
  ⟨line I A t, t, M + K*(line I A t - t)⟩
def rightH (M K I A t : ℝ) : V :=
  ⟨t, line I A t, M + K*(t - line I A t)⟩

def leftD (K A : ℝ) : V := ⟨-A, -1, K*(1-A)⟩
def rightD (K A : ℝ) : V := ⟨1, A, K*(1-A)⟩
def leftN (a K A : ℝ) : V := ⟨1, -alpha a K A, -a⟩
def rightN (a K A : ℝ) : V := ⟨-alpha a K A, 1, a⟩

def leftPlane (i a K A : ℝ) (p : V) := p.x = i + alpha a K A * p.y + a*p.z
def rightPlane (i a K A : ℝ) (p : V) := p.y = i + alpha a K A * p.x - a*p.z

variable {i a M K A : ℝ} {p : V}

theorem left_ref (h : D a K ≠ 0) :
    leftPlane i a K A p ↔ p.x - line (intercept i a M K) A p.y = -a*Q M K p / D a K := by
  unfold leftPlane line intercept Q alpha
  field_simp
  unfold D
  constructor <;> intro h1 <;> linarith

theorem right_ref (h : D a K ≠ 0) :
    rightPlane i a K A p ↔ p.y - line (intercept i a (-M) K) A p.x = a*Q M K p / D a K := by
  unfold rightPlane line intercept Q alpha
  field_simp
  unfold D
  constructor <;> intro h1 <;> linarith

theorem left_axis (h : D a K ≠ 0) :
    (leftPlane i a K A p ∧ Q M K p = 0) ↔ p = leftH M K (intercept i a M K) A p.y := by
  rw [left_ref (M := M) h]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h2, mul_zero, zero_div] at h1
    unfold Q at h2
    ext <;> simp only [leftH] <;> nlinarith [congrArg (K * ·) h1]
  · intro e
    have ex := congrArg V.x e
    have ez := congrArg V.z e
    simp only [leftH] at ex ez
    simp [Q, ex, ez]

theorem right_axis (h : D a K ≠ 0) :
    (rightPlane i a K A p ∧ Q M K p = 0) ↔ p = rightH M K (intercept i a (-M) K) A p.x := by
  rw [right_ref (M := M) h]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h2, mul_zero, zero_div] at h1
    unfold Q at h2
    ext <;> simp only [rightH] <;> nlinarith [congrArg (K * ·) h1]
  · intro e
    have ey := congrArg V.y e
    have ez := congrArg V.z e
    simp only [rightH] at ey ez
    simp [Q, ey, ez]

theorem left_fixed (M K I A t r w : ℝ) :
    turn (leftD K A) (leftH M K I A t) r (leftH M K I A w) = leftH M K I A w := by
  have e : leftH M K I A w = add (leftH M K I A t) (sm (t-w) (leftD K A)) := by
    ext <;> simp only [leftH, line, leftD, add, sm] <;> ring
  rw [e, pins]

theorem right_fixed (M K I A t r w : ℝ) :
    turn (rightD K A) (rightH M K I A t) r (rightH M K I A w) = rightH M K I A w := by
  have e : rightH M K I A w = add (rightH M K I A t) (sm (w-t) (rightD K A)) := by
    ext <;> simp only [rightH, line, rightD, add, sm] <;> ring
  rw [e, pins]

theorem left_cross (h : D a K ≠ 0) (hp : leftPlane i a K A p) (M t : ℝ) :
    cross (leftD K A) (sub p (leftH M K (intercept i a M K) A t)) =
      sm (Q M K p / D a K) (leftN a K A) := by
  have hx := (left_ref (M := M) h).mp hp
  have hz : p.z = M + K*(p.x-p.y) - Q M K p := by unfold Q; ring
  generalize Q M K p = q at *
  have ex := sub_eq_iff_eq_add.mp hx
  ext <;> simp only [leftD, leftH, leftN, sub, cross, sm, hz, ex, line, alpha] <;>
    field_simp <;> unfold D <;> ring

theorem right_cross (h : D a K ≠ 0) (hp : rightPlane i a K A p) (M t : ℝ) :
    cross (rightD K A) (sub p (rightH M K (intercept i a (-M) K) A t)) =
      sm (Q M K p / D a K) (rightN a K A) := by
  have hy := (right_ref (M := M) h).mp hp
  have hz : p.z = M + K*(p.x-p.y) - Q M K p := by unfold Q; ring
  generalize Q M K p = q at *
  have ey := sub_eq_iff_eq_add.mp hy
  ext <;> simp only [rightD, rightH, rightN, sub, cross, sm, hz, ey, line, alpha] <;>
    field_simp <;> unfold D <;> ring

def displaced (p d N : V) (a b : ℝ) := add p (add (sm a N) (sm b (cross d N)))

theorem turn_eq {d H p N : V} {q : ℝ} (hc : cross d (sub p H) = sm q N) (r : ℝ) :
    turn d H r p = displaced p d N (q * U d r) (q * B d r) := by
  unfold turn transform
  rw [hc]
  ext <;> simp only [add, sub, sm, cross, displaced] <;> ring

theorem left_turn (h : D a K ≠ 0) (hp : leftPlane i a K A p) (M t r : ℝ) :
    turn (leftD K A) (leftH M K (intercept i a M K) A t) r p =
      displaced p (leftD K A) (leftN a K A)
        (Q M K p / D a K * U (leftD K A) r) (Q M K p / D a K * B (leftD K A) r) :=
  turn_eq (left_cross h hp M t) r

theorem right_turn (h : D a K ≠ 0) (hp : rightPlane i a K A p) (M t r : ℝ) :
    turn (rightD K A) (rightH M K (intercept i a (-M) K) A t) r p =
      displaced p (rightD K A) (rightN a K A)
        (Q M K p / D a K * U (rightD K A) r) (Q M K p / D a K * B (rightD K A) r) :=
  turn_eq (right_cross h hp M t) r

end SaddleKin
