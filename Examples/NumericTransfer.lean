import NumericDefs
import NumericCheck
import StripMovingDefs

noncomputable section
namespace SmallLock.Numeric
open SaddleShell

variable {d : ℤ} {o p q u b l v c k r s x y a e : Z}

private theorem coordinates (d : ℤ) (p : Z) :
    scaled d p = (p.1/(d : ℝ), p.2.1/(d : ℝ), p.2.2/(d : ℝ)) := by
  ext <;> simp [scaled, toPt, div_eq_inv_mul]

private theorem cast_lt {m n : ℤ} (h : m < n) : (m : ℝ) < (n : ℝ) := by
  exact_mod_cast h

private theorem hor_scaled (d : ℤ) (p q : Z) :
    stripH (scaled d p) (scaled d q) = (hor p q : ℝ)/(d : ℝ)^2 := by
  simp only [coordinates, stripH, hor]
  push_cast
  ring

private theorem dist_scaled (d : ℤ) (p q : Z) :
    sqDist (scaled d p) (scaled d q) = (dist p q : ℝ)/(d : ℝ)^2 := by
  simp only [coordinates, sqDist, dist, hor]
  push_cast
  ring

private theorem off_scaled (d : ℤ) (o u b : Z) :
    stripOffset (scaled d o) (scaled d u) (scaled d b) =
      (off o u b : ℝ)/(25000000^2*(d : ℝ)^2) := by
  simp only [coordinates, stripOffset, off]
  push_cast
  ring

private theorem dot_scaled (d : ℤ) (x y p : Z) :
    rawU (scaled d x) (scaled d y) (scaled d p) = (dot x y p : ℝ)/(d : ℝ)^2 := by
  simp only [coordinates, rawU, dot]
  push_cast
  ring

private theorem det_scaled (d : ℤ) (x y p : Z) :
    rawV (scaled d x) (scaled d y) (scaled d p) = (det x y p : ℝ)/(d : ℝ)^2 := by
  simp only [coordinates, rawV, det]
  push_cast
  ring

private theorem side_valid (hd : 0 < (d : ℝ)) (h : Side d o r u b l) :
    StripInit (scaled d o) (scaled d r) (scaled d u) (scaled d b) (scaled d l) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := h
  constructor
  · rw [coordinates]
    have g := cast_lt h₁
    push_cast at g
    dsimp only
    field_simp
    linarith only [g]
  · rw [coordinates]
    have g := cast_lt h₂
    push_cast at g
    dsimp only
    field_simp
    linarith only [g]
  · rw [hor_scaled]
    have g := cast_lt h₃
    push_cast at g
    exact (div_lt_iff₀ (sq_pos_of_pos hd)).mpr g
  · rw [dist_scaled]
    have g := cast_lt h₄
    push_cast at g
    field_simp
    linarith only [g]
  · rw [dist_scaled]
    have g := cast_lt h₅
    push_cast at g
    field_simp
    linarith only [g]
  · rw [dist_scaled]
    have g := cast_lt h₆
    push_cast at g
    field_simp
    linarith only [g]
  · rw [dist_scaled]
    have g := cast_lt h₇
    push_cast at g
    field_simp
    linarith only [g]
  · rw [off_scaled]
    have g := cast_lt h₈
    push_cast at g
    field_simp
    linarith only [g]
  · rw [dist_scaled]
    have g := cast_lt h₉
    push_cast at g
    field_simp
    linarith only [g]
  · simp only [dist_scaled]
    have g := cast_lt h₁₀
    push_cast at g
    field_simp
    linarith only [g]

private theorem order_valid (hd : 0 < (d : ℝ)) (h : Ordered r s x y a e) :
    (rawChart (scaled d r) (scaled d s) (scaled d x) (scaled d y)
      (scaled d a) (scaled d e)).Ordered := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  have hp := sq_pos_of_pos hd
  constructor <;> simp only [rawChart, dot_scaled, det_scaled]
  · exact div_lt_div_of_pos_right (cast_lt h₁) hp
  · exact div_lt_div_of_pos_right (cast_lt h₂) hp
  · exact div_lt_div_of_pos_right (cast_lt h₃) hp
  · exact div_lt_div_of_pos_right (cast_lt h₄) hp
  · exact div_lt_div_of_pos_right (cast_lt h₅) hp
  · have g := cast_lt h₆
    push_cast at g
    simp only [← sub_div, div_mul_div_comm]
    exact div_lt_div_of_pos_right g (mul_pos hp hp)
  · have g := cast_lt h₇
    push_cast at g
    simp only [← sub_div, div_mul_div_comm]
    exact div_lt_div_of_pos_right g (mul_pos hp hp)

private theorem base_valid (hd : 0 < (d : ℝ))
    (h : (dist s r + dist o r - dist s o)^2 < 4*dist s r*dist o r) :
    Base.Good (scaled d r) (scaled d s) (scaled d o) := by
  have g := cast_lt h
  push_cast at g
  simp only [Base.Good, dist_scaled]
  field_simp
  linarith only [g]

private theorem gap_valid (hd : 0 < (d : ℝ)) (h : 199^2*d^2 < 100^2*hor r s) :
    (199/100:ℝ)^2 < stripH (scaled d r) (scaled d s) := by
  have g := cast_lt h
  push_cast at g
  rw [hor_scaled]
  field_simp
  linarith only [g]

private theorem height_valid (hd : 0 < (d : ℝ)) (h : r.2.2 = -d) :
    (scaled d r).2.2 = -1 := by
  simp only [coordinates, h, Int.cast_neg]
  field_simp

private theorem mix_valid {n m : ℤ} (hd : 0 < (d : ℝ)) (h : Mix p q r n m) :
    (n : ℝ) / m ∈ Set.Ioo (0:ℝ) 1 ∧
    scaled d r = mix3 (scaled d p) (scaled d q) ((n : ℝ) / m) := by
  obtain ⟨hn,hm,hx,hy,hz⟩ := h
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq := cast_lt hm
  have hpos := hp.trans hq
  refine ⟨⟨div_pos hp hpos,(div_lt_one hpos).mpr hq⟩,?_⟩
  simp only [coordinates, mix3, Prod.mk.injEq]
  have eq (a b c : ℤ) (e : m*c = (m-n)*a + n*b) :
      (c : ℝ) / d = (1-(n : ℝ) / m)*(a / (d:ℝ)) + ((n:ℝ) / m)*(b / (d:ℝ)) := by
    have he := congrArg (fun z : ℤ => (z:ℝ)) e
    push_cast at he
    field_simp
    linarith only [he]
  exact ⟨eq _ _ _ hx, eq _ _ _ hy, eq _ _ _ hz⟩

private theorem hinge_valid (hd : 0 < (d : ℝ)) (h : Mix u b x u.2.2 (u.2.2-b.2.2)) :
    scaled d x = stripX (scaled d u) (scaled d b) := by
  rw [stripX, (mix_valid hd h).2]
  have hp : 0 < (u.2.2:ℝ) - b.2.2 := by exact_mod_cast h.1.trans h.2.1
  congr 1
  simp only [coordinates, Int.cast_sub, ← sub_div]
  field_simp

private theorem tip_valid (hd : 0 < (d : ℝ)) (h : Mix x l a d (-l.2.2))
    (hx : scaled d x = stripX (scaled d u) (scaled d b)) :
    scaled d a = stripA (scaled d u) (scaled d b) (scaled d l) := by
  rw [stripA, ← hx, (mix_valid hd h).2]
  have hp : 0 < -(l.2.2:ℝ) := by exact_mod_cast h.1.trans h.2.1
  congr 1
  simp only [coordinates, Int.cast_neg, ← neg_div]
  field_simp

def Initial (O P Q U B L V C K : Point) : Prop :=
  ∃ i ∈ Set.Ioo (0:ℝ) 1, ∃ j ∈ Set.Ioo (0:ℝ) 1,
    LockInit O (mix3 O P i) (mix3 O Q j) U B L V C K

theorem certificate_valid (hd : 0 < (d : ℝ)) (h : Certificate d o p q u b l v c k r s x y a e) :
    Initial (scaled d o) (scaled d p) (scaled d q) (scaled d u) (scaled d b) (scaled d l)
      (scaled d v) (scaled d c) (scaled d k) := by
  obtain ⟨hr,hs,hx,hy,ha,he,hR,hS,hb,hg,hl,hk,ho⟩ := h
  obtain ⟨hi,ei⟩ := mix_valid hd hr
  obtain ⟨hj,ej⟩ := mix_valid hd hs
  refine ⟨_,hi,_,hj,?_⟩
  rw [← ei, ← ej]
  refine ⟨base_valid hd hb, height_valid hd hR, height_valid hd hS,
    side_valid hd hl, side_valid hd hk, gap_valid hd hg, ?_⟩
  have ex := hinge_valid hd hx
  have ey := hinge_valid hd hy
  rw [← ex, ← ey, ← tip_valid hd ha ex, ← tip_valid hd he ey]
  exact order_valid hd ho

private theorem expand_valid {m : ℤ} (hm : 0 < m) (hd : 0 < d) (p : Z) :
    scaled (m*d) (expand m p) = scaled d p := by
  have h₁ : 0 < (m : ℝ) := by exact_mod_cast hm
  have h₂ : 0 < (d : ℝ) := by exact_mod_cast hd
  simp only [coordinates, expand, Int.cast_mul, Prod.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> field_simp

theorem test_valid (h : Test d o p q u b l v c k) :
    0 < d ∧ Initial (scaled d o) (scaled d p) (scaled d q) (scaled d u) (scaled d b)
      (scaled d l) (scaled d v) (scaled d c) (scaled d k) := by
  obtain ⟨hd,hm,hc⟩ := h
  have hp : 0 < ((multiplier o p q u b l v c k * d : ℤ) : ℝ) := by
    exact_mod_cast mul_pos hm hd
  exact ⟨hd, by simpa only [expand_valid hm hd] using certificate_valid hp hc⟩

end SmallLock.Numeric

