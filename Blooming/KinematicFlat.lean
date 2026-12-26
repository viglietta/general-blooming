import Kinematics

noncomputable section
namespace SaddleKin

def C (d : V) (r : ℝ) := 1 - sq d * B d r
def ratio (d : V) (c r : ℝ) := C d r + c*U d r
def slope (a K A : ℝ) := (K*(1+alpha a K A)+a) / D a K
def gain (a K A : ℝ) := (1 + A*alpha a K A) / D a K

def fL (a K A r : ℝ) :=
  -(a / D a K) * C (leftD K A) r + gain a K A * U (leftD K A) r
def fR (a K A r : ℝ) :=
  (a / D a K) * C (rightD K A) r + gain a K A * U (rightD K A) r

private theorem triple (d m w : V) :
    dot m (cross d (cross d w)) = dot m d * dot d w - sq d * dot m w := by
  unfold sq dot cross
  ring

theorem read_turn {d m h : V} {l : ℝ} (p : V) (r : ℝ)
    (hd : dot m d = 0) (hh : dot m h + l = 0) :
    dot m (turn d h r p) + l =
      (dot m p + l)*C d r + dot m (cross d (sub p h))*U d r := by
  have t := triple d m (sub p h)
  rw [hd, zero_mul] at t
  have t1 : dot m (sub p h) = dot m p + l := by
    unfold dot sub at *
    linarith
  rw [t1] at t
  have aux : dot m (turn d h r p) = dot m p + U d r * dot m (cross d (sub p h)) +
      B d r * dot m (cross d (cross d (sub p h))) := by
    simp only [turn, transform, add, sm, dot, sub]
    ring
  rw [aux, t]
  unfold C
  ring

def qDir (K : ℝ) : V := ⟨K, -K, -1⟩
def xDir (A : ℝ) : V := ⟨1, -A, 0⟩
def yDir (A : ℝ) : V := ⟨-A, 1, 0⟩

theorem read_q (M K : ℝ) (p : V) : Q M K p = dot (qDir K) p + M := by
  unfold Q dot qDir
  ring
theorem read_x (I A : ℝ) (p : V) : p.x - line I A p.y = dot (xDir A) p + (-I) := by
  unfold line dot xDir
  ring
theorem read_y (I A : ℝ) (p : V) : p.y - line I A p.x = dot (yDir A) p + (-I) := by
  unfold line dot yDir
  ring

variable {i a M K A : ℝ} {p : V}

theorem height_left (h : D a K ≠ 0) (hp : leftPlane i a K A p) (M t r : ℝ) :
    Q M K (turn (leftD K A) (leftH M K (intercept i a M K) A t) r p) =
      Q M K p * ratio (leftD K A) (slope a K A) r := by
  rw [read_q, read_turn _ _ (by unfold dot qDir leftD; ring)
      (by unfold dot qDir leftH; ring), ← read_q, left_cross h hp]
  simp only [ratio, dot, sm, qDir, leftN, slope, div_eq_mul_inv]
  ring

theorem height_right (h : D a K ≠ 0) (hp : rightPlane i a K A p) (M t r : ℝ) :
    Q M K (turn (rightD K A) (rightH M K (intercept i a (-M) K) A t) r p) =
      Q M K p * ratio (rightD K A) (-slope a K A) r := by
  rw [read_q, read_turn _ _ (by unfold dot qDir rightD; ring)
      (by unfold dot qDir rightH; ring), ← read_q, right_cross h hp]
  simp only [ratio, dot, sm, qDir, rightN, slope, div_eq_mul_inv]
  ring

theorem gap_left (h : D a K ≠ 0) (hp : leftPlane i a K A p) (M t r : ℝ) :
    let I := intercept i a M K
    let w := turn (leftD K A) (leftH M K I A t) r p
    w.x - line I A w.y = Q M K p * fL a K A r := by
  dsimp only
  rw [read_x, read_turn _ _ (by unfold dot xDir leftD; ring)
      (by unfold dot xDir leftH line; ring), ← read_x, (left_ref h).mp hp, left_cross h hp]
  simp only [fL, dot, sm, xDir, leftN, gain, div_eq_mul_inv]
  ring

theorem gap_right (h : D a K ≠ 0) (hp : rightPlane i a K A p) (M t r : ℝ) :
    let I := intercept i a (-M) K
    let w := turn (rightD K A) (rightH M K I A t) r p
    w.y - line I A w.x = Q M K p * fR a K A r := by
  dsimp only
  rw [read_y, read_turn _ _ (by unfold dot yDir rightD; ring)
      (by unfold dot yDir rightH line; ring), ← read_y, (right_ref h).mp hp, right_cross h hp]
  simp only [fR, dot, sm, yDir, rightN, gain, div_eq_mul_inv]
  ring

def firstFlat (d : V) (c : ℝ) := (c + Real.sqrt (c^2 + sq d)) / sq d
def lowerFlat (d : V) (c : ℝ) := (c - Real.sqrt (c^2 + sq d)) / sq d

theorem flat_signs {d : V} (hd : 0 < sq d) (c : ℝ) :
    lowerFlat d c < 0 ∧ 0 < firstFlat d c := by
  have h := Real.sq_sqrt (show 0 ≤ c^2 + sq d by positivity)
  have hl := Real.sqrt_nonneg (c^2 + sq d)
  refine ⟨div_neg_of_neg_of_pos ?_ hd, div_pos ?_ hd⟩ <;> nlinarith

theorem split_ratio {d : V} (hd : 0 < sq d) (c r : ℝ) :
    ratio d c r =
      (r - lowerFlat d c) * (firstFlat d c - r) * sq d / (1 + sq d * r^2) := by
  unfold ratio C U B firstFlat lowerFlat
  have h := Real.sq_sqrt (show 0 ≤ c^2 + sq d by positivity)
  have := (chart_pos d r).ne'
  field_simp
  nlinarith

theorem ends_flat {d : V} (hd : 0 < sq d) (c : ℝ) :
    ratio d c (firstFlat d c) = 0 := by
  rw [split_ratio hd, sub_self, mul_zero, zero_mul, zero_div]

theorem stays_above {d : V} {c r : ℝ} (hd : 0 < sq d)
    (h : lowerFlat d c < r) (h' : r < firstFlat d c) :
    0 < ratio d c r := by
  rw [split_ratio hd]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr h) (sub_pos.mpr h')) hd) (chart_pos d r)

theorem sq_leftD (K A : ℝ) : 0 < sq (leftD K A) := by
  unfold sq dot leftD
  nlinarith [sq_nonneg A, sq_nonneg (K*(1-A))]

theorem sq_rightD (K A : ℝ) : 0 < sq (rightD K A) := by
  unfold sq dot rightD
  nlinarith [sq_nonneg A, sq_nonneg (K*(1-A))]

theorem sum_squares (h : D a K ≠ 0) (A : ℝ) :
    gain a K A + a / D a K * slope a K A = (1 + alpha a K A ^ 2 + a^2) / D a K ^ 2 := by
  unfold gain slope
  field_simp
  unfold alpha D
  ring

theorem gain_positive (h : D a K ≠ 0) (A : ℝ) :
    0 < gain a K A + a / D a K * slope a K A := by
  rw [sum_squares h]
  positivity

theorem flat_left_out (h : D a K ≠ 0) (A : ℝ) :
    0 < fL a K A (firstFlat (leftD K A) (slope a K A)) := by
  have e := ends_flat (sq_leftD K A) (slope a K A)
  unfold ratio at e
  have hu : 0 < U (leftD K A) (firstFlat (leftD K A) (slope a K A)) :=
    div_pos (mul_pos (by norm_num) (flat_signs (sq_leftD K A) _).2) (chart_pos _ _)
  unfold fL
  rw [eq_neg_of_add_eq_zero_left e]
  linarith [mul_pos (gain_positive h A) hu]

theorem flat_right_out (h : D a K ≠ 0) (A : ℝ) :
    0 < fR a K A (firstFlat (rightD K A) (-slope a K A)) := by
  have e := ends_flat (sq_rightD K A) (-slope a K A)
  unfold ratio at e
  have hu : 0 < U (rightD K A) (firstFlat (rightD K A) (-slope a K A)) :=
    div_pos (mul_pos (by norm_num) (flat_signs (sq_rightD K A) _).2) (chart_pos _ _)
  unfold fR
  rw [eq_neg_of_add_eq_zero_left e]
  linarith [mul_pos (gain_positive h A) hu]

end SaddleKin
