import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace FreeNet.Distributed.DividerSpine

def pitch (i : ℕ) : ℝ := 1 / (1000 * 16^i)
def center (i : ℕ) : ℝ := 1 + 16/15 * (pitch 0 - pitch i)
def mid (i : ℕ) : ℝ := center i + pitch i / 2

theorem pitch_pos (i : ℕ) : 0 < pitch i := by unfold pitch; positivity

theorem pitch_step (i : ℕ) : pitch (i+1) = pitch i / 16 := by
  unfold pitch
  rw [pow_succ]
  ring

theorem pitch_anti : Antitone pitch := by
  apply antitone_nat_of_succ_le
  intro n
  rw [pitch_step]
  linarith [pitch_pos n]

theorem pitch_bound (i : ℕ) : pitch i ≤ 1/1000 := by
  simpa [pitch] using pitch_anti (Nat.zero_le i)

@[simp] theorem center_zero : center 0 = 1 := by simp [center]

theorem center_step (i : ℕ) : center (i+1) = center i + pitch i := by
  unfold center
  rw [pitch_step]
  ring

theorem center_strict : StrictMono center := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [center_step]
  exact lt_add_of_pos_right _ (pitch_pos _)

theorem center_bounds (i : ℕ) : 1 ≤ center i ∧ center i < 1002/1000 := by
  refine ⟨by simpa using center_strict.monotone (Nat.zero_le i),?_⟩
  unfold center
  linarith [pitch_bound 0,pitch_pos i]

theorem mid_bounds (i : ℕ) : 1 < mid i ∧ mid i < 1002/1000 := by
  unfold mid
  have h := center_bounds (i+1)
  rw [center_step] at h
  constructor <;> linarith [center_bounds i,pitch_pos i]

theorem mid_strict : StrictMono mid := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold mid
  rw [center_step]
  linarith [pitch_pos i,pitch_pos (i+1)]

def step (I : ℕ → ℝ) (i : ℕ) := (I (i+1) - I i) / mid i

def slope (I : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => slope I i + step I i

structure Chain where
  n : ℕ
  w : ℝ
  I : ℕ → ℝ
  width : 0 < w
  small : 100*w < pitch n
  first : 0 < I 0 ∧ I 0 < 2
  regular : ∀ i < n, 99/100 < step I i ∧ step I i < 101/100

namespace Chain
variable (C : Chain) {i j : ℕ}

def lo (i : ℕ) := center i - C.w/2
def hi (i : ℕ) := center i + C.w/2
def last := C.hi C.n

def rail (i : ℕ) (u : ℝ) := C.I i - slope C.I i * u

def join (i : ℕ) (u : ℝ) :=
  C.rail i u + step C.I i / 2 * (C.hi i - u)

def adjust (i : ℕ) := (1/2 + step C.I i * (pitch i - C.w) / 4) / mid i

def cut (i : ℕ) (u : ℝ) :=
  C.I (i+1) + 1/2 - (slope C.I (i+1) + C.adjust i) * u

theorem narrow (hi : i ≤ C.n) : 100*C.w < pitch i :=
  C.small.trans_le (pitch_anti hi)

theorem short : C.w < 1/100000 := by linarith [C.small,pitch_bound C.n]

theorem lo_lt_hi (i : ℕ) : C.lo i < C.hi i := by
  unfold lo hi; linarith [C.width]

theorem hi_lt_mid (h : i ≤ C.n) : C.hi i < mid i := by
  unfold hi mid; linarith [C.narrow h,C.width]

theorem mid_lt_lo (h : i ≤ C.n) : mid i < C.lo (i+1) := by
  unfold mid lo; rw [center_step]; linarith [C.narrow h,C.width]

theorem hi_lt_lo (h : i < j) (hj : j ≤ C.n) : C.hi i < C.lo j := by
  have z := le_trans h hj
  have b := C.mid_lt_lo (Nat.le_of_succ_le z)
  apply (C.hi_lt_mid (Nat.le_of_succ_le z)).trans
  unfold lo at *
  exact b.trans_le (sub_le_sub_right (center_strict.monotone h) _)

theorem last_hi (h : i ≤ C.n) : C.hi i ≤ C.last :=
  add_le_add_left (center_strict.monotone h) _

theorem mid_lt_last (h : i < C.n) : mid i < C.last :=
  (C.mid_lt_lo h.le).trans ((C.lo_lt_hi _).trans_le (C.last_hi h))

theorem last_tail (i : ℕ) : C.last < center (i+1) + pitch i / 10 := by
  unfold last hi center
  rw [pitch_step]
  linarith [C.small,pitch_pos C.n,pitch_pos i]

theorem last_bounds : 1 < C.last ∧ C.last < 1003/1000 := by
  unfold last hi
  constructor <;> linarith [center_bounds C.n,C.short,C.width]

theorem adjust_spec (i : ℕ) :
    C.adjust i * mid i = 1/2 + step C.I i * (pitch i-C.w) / 4 :=
  div_mul_cancel₀ _ (by linarith [(mid_bounds i).1])

theorem adjust_bounds (h : i < C.n) : 49/100 < C.adjust i ∧ C.adjust i < 51/100 := by
  have p := (C.regular i h)
  have z : 0 < pitch i - C.w := by linarith [C.narrow h.le,C.width]
  have e := C.adjust_spec i
  constructor
  · apply lt_of_mul_lt_mul_right _ (by linarith [(mid_bounds i).1] : 0 ≤ mid i)
    rw [e]
    linarith [(mid_bounds i).2,mul_pos (show 0 < step C.I i by linarith) z]
  · apply lt_of_mul_lt_mul_right _ (by linarith [(mid_bounds i).1] : 0 ≤ mid i)
    rw [e]
    linarith [mul_lt_mul_of_pos_right p.2 z,pitch_bound i,C.width,(mid_bounds i).1]

theorem rail_step (i : ℕ) (u : ℝ) :
    C.rail (i+1) u - C.rail i u = step C.I i * (mid i-u) := by
  have h : step C.I i * mid i = C.I (i+1)-C.I i :=
    div_mul_cancel₀ _ (by linarith [(mid_bounds i).1])
  unfold rail
  rw [slope]
  linarith only [h]

theorem join_old (i : ℕ) : C.join i (C.hi i) = C.rail i (C.hi i) := by simp [join]

theorem join_step (i : ℕ) (u : ℝ) :
    C.join i u - C.rail (i+1) u = step C.I i / 2 * (u - C.lo (i+1)) := by
  have h := C.rail_step i u
  unfold join hi lo
  unfold mid at h
  rw [center_step]
  linarith only [h]

theorem join_new (i : ℕ) : C.join i (C.lo (i+1)) = C.rail (i+1) (C.lo (i+1)) := by
  simpa [sub_eq_zero] using C.join_step i (C.lo (i+1))

theorem cut_rail (i : ℕ) (u : ℝ) :
    C.rail (i+1) u - C.cut i u =
      step C.I i * (pitch i - C.w) / 4 + C.adjust i * (u-mid i) := by
  unfold cut rail
  linarith only [C.adjust_spec i]

theorem join_cut (i : ℕ) (u : ℝ) :
    C.join i u - C.cut i u = (step C.I i / 2 + C.adjust i)*(u-mid i) := by
  have a := C.join_step i u
  have b := C.cut_rail i u
  unfold lo at a
  rw [center_step] at a
  unfold mid at *
  linarith only [a,b]

theorem cut_mid (i : ℕ) : C.cut i (mid i) = C.join i (mid i) := by
  symm
  simpa [sub_eq_zero] using C.join_cut i (mid i)

theorem cut_midpoint (i : ℕ) :
    2*C.cut i (mid i) = C.rail i (C.hi i) + C.rail (i+1) (C.lo (i+1)) := by
  rw [cut_mid,← join_old,← join_new]
  unfold join rail hi lo mid
  rw [center_step]
  ring

end Chain
end FreeNet.Distributed.DividerSpine
