import DividerNumber
import DividerSpineBounds

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleMount SaddleMount.GuardChord SaddlePolygon
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}

open DividerSpine

def interceptAt (r s : ℝ) (m : ℕ) :=
  SaddleKin.intercept ((m:ℝ)+1) (2*r^20*((m:ℝ)+1)) (s*(1/r^3)) (r^10)

structure Space (r : ℝ) (N : ℕ) : Prop extends Pair.Small r where
  room : (N:ℝ) ≤ 1/(1000*r)
  tight : 100*r^40 < pitch N

theorem space_exists (N : ℕ) {ε : ℝ} (h : 0 < ε) : ∃ r, 0 < r ∧ r < ε ∧ Space r N := by
  let k := min (1/1000000:ℝ) (min (1/(1000*((N:ℝ)+1))) (pitch N/100))
  have pk := pitch_pos N
  have hk : 0 < k := by unfold k; positivity
  let r := min ε k / 2
  have pr : 0 < r := by unfold r; positivity
  have l : r < k := (half_lt_self (lt_min h hk)).trans_le (min_le_right _ _)
  have u := lt_min_iff.mp l
  have v := lt_min_iff.mp u.2
  have S : Pair.Small r := ⟨pr,u.1.le⟩
  refine ⟨r,pr,(half_lt_self (lt_min h hk)).trans_le (min_le_left _ _),S,?_,?_⟩
  · apply (le_div_iff₀ (by positivity : (0:ℝ)<1000*r)).mpr
    have e := (lt_div_iff₀ (by positivity : 0 < (1000:ℝ)*(N+1))).mp v.1
    linarith
  · linarith only [v.2,S.mono (i:=40) (j:=1) (by decide)]

namespace Space
variable {N : ℕ} (S : Space r N)
include S

theorem fits : (N:ℝ) ≤ 1/r := S.room.trans (one_div_le_one_div_of_le S.pos (by linarith [S.pos]))

theorem aim {s : ℝ} (sign : s*s = 1) {m : ℕ} (hm : m < N) :
    |interceptAt r s m - ((m:ℝ)+1)| ≤ 1/1000 := by
  let i : ℝ := (m:ℝ)+1
  have hr := S.pos
  have hi : |i| ≤ 1/r := by
    rw [abs_of_pos (by unfold i; positivity)]
    exact (show i ≤ N by unfold i; exact_mod_cast (show m+1 ≤ N by omega)).trans S.fits
  have hs : |s| ≤ 1 := by nlinarith [sq_abs s,abs_nonneg s]
  have t := tangent_bound S.toSmall hi
  have a := Pair.abs_prod t (abs_of_pos (pow_pos hr 10)).le
  rw [show 2*r^19*r^10 = 2*r^29 by ring] at a
  have b := Pair.abs_prod a hi
  rw [show 2*r^29*(1/r) = 2*r^28 by field_simp] at b
  have q := Pair.abs_prod hs (abs_of_pos (by positivity : 0 < 1/r^3)).le
  have c := Pair.abs_prod t q
  rw [show 2*r^19*(1*(1/r^3)) = 2*r^16 by field_simp] at c
  have den : 0 < 1 - 2*r^20*i*r^10 := by linarith only [abs_le.mp a,S.drop 29 0]
  change |(i + 2*r^20*i*(s*(1/r^3))) / (1-2*r^20*i*r^10) - i| ≤ 1/1000
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ den,div_le_iff₀ den]
  constructor <;> linarith only [abs_le.mp a,abs_le.mp b,abs_le.mp c,
    S.drop 29 0,S.drop 28 0,S.drop 16 0]

def chain (S : Space r N) (hN : 0 < N) {s : ℝ} (sign : s*s = 1) : Chain where
  n := N-1
  w := r^40
  I := interceptAt r s
  width := pow_pos S.pos _
  small := S.tight.trans_le (pitch_anti (by omega))
  first := by
    have := abs_le.mp (S.aim sign hN)
    push_cast at this
    constructor <;> linarith
  regular := by
    intro j hj
    have a := abs_le.mp (S.aim sign (show j < N by omega))
    have b := abs_le.mp (S.aim sign (show j+1 < N by omega))
    rw [Nat.cast_add,Nat.cast_one] at b
    have m := mid_bounds j
    have p : 0 < mid j := by linarith only [m]
    unfold step
    rw [lt_div_iff₀ p,div_lt_iff₀ p]
    constructor <;> linarith only [a,b,m]

def rail (S : Space r N) {s : ℝ} (sign : s*s = 1) (j : ℕ) (a : 1 ≤ j) (b : j ≤ N) :
    Rail r where
  i := j
  s := s
  I := interceptAt r s (j-1)
  A := slope (interceptAt r s) (j-1) / GuardChord.reach r
  u := center (j-1)
  sign := sign
  row := by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact (Nat.cast_le.mpr b).trans S.fits
  intercept := by
    have e : ((j-1:ℕ):ℝ)+1 = (j:ℝ) := by exact_mod_cast Nat.sub_add_cancel a
    have h : |(j:ℝ)| ≤ 1/r := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact (Nat.cast_le.mpr b).trans S.fits
    unfold interceptAt
    rw [e]
    exact intercept_bound S.toSmall sign h (tangent_bound S.toSmall h)
  slope := by
    let C := S.chain (show 0 < N by omega) sign
    have z := C.slope_bound (i:=j-1) (show j-1 ≤ N-1 by omega)
    apply GuardChord.slope_bound S.toSmall
    change |slope C.I (j-1)| ≤ 2/r
    rw [abs_of_nonneg z.1,show (2:ℝ)/r = 2*(1/r) by ring]
    exact z.2.trans (mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr (by omega : j-1 ≤ N)).trans S.fits) (by norm_num))
  lo := (center_bounds _).1
  hi := by linarith only [(center_bounds (j-1)).2]

end Space
#print axioms space_exists
#print axioms Space.chain
#print axioms Space.rail
end FreeNet.Distributed.Twelve
