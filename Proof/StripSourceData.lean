import StripSourceScale
import DividerLine

noncomputable section
namespace SaddleMount.Strip.Source
open FreeNet.Distributed FreeNet.Distributed.DividerSpine FreeNet.Distributed.Twelve
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

def stations (n : ℕ) := 865 + 20*n
def stages (n : ℕ) := 432 + 10*n
def boardWidth (n : ℕ) : ℝ := 12+3*(stations n:ℝ)
def powerCost (n : ℕ) := (stations n).log2.succ
def sourceBits (n : ℕ) := (20+4*stations n)+(18+(powerCost n+4))+(10+(powerCost n+4))*stages n
def sourceRadius (n : ℕ) := tolerance (sourceBits n)

theorem count_bounds (n : ℕ) :
    1 ≤ boardWidth n ∧ boardWidth n ≤ 2^(powerCost n+4) := by
  have l : (stations n:ℝ) < 2^(powerCost n) := by
    exact_mod_cast (show stations n < 2^(powerCost n) from Nat.lt_log2_self)
  have g : (1:ℝ) ≤ 2^(powerCost n) := one_le_pow₀ (by norm_num)
  unfold boardWidth
  rw [pow_add]
  constructor <;> linarith only [l,g,Nat.cast_nonneg (α:=ℝ) (stations n)]

theorem radius_cap (n : ℕ) : sourceRadius n * 16^(stations n) ≤ 1/1000000 := by
  have t : 20+4*stations n ≤ sourceBits n := by unfold sourceBits; omega
  have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) t
  rw [pow_add 2 20,pow_mul,show (2:ℝ)^4=16 by norm_num] at h
  rw [sourceRadius,tolerance,div_mul_eq_mul_div,one_mul,div_le_div_iff₀
    (by positivity : (0:ℝ) < 2^(sourceBits n)) (by norm_num)]
  linarith only [h,show (0:ℝ) < 16^(stations n) by positivity]

theorem source_space (n : ℕ) {N : ℕ} (h : N ≤ stations n) : Space (sourceRadius n) N := by
  have p : 0 < sourceRadius n := tol_positive _
  have lo : (1:ℝ) ≤ 16^(stations n) := one_le_pow₀ (by norm_num)
  have hi : (N:ℝ) ≤ 16^(stations n) := by
    have t := (show stations n < 2^(stations n) from Nat.lt_two_pow_self)
    have w : (N:ℝ) ≤ 2^(stations n) := by exact_mod_cast (h.trans t.le)
    exact w.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have cap := radius_cap n
  have S : Pair.Small (sourceRadius n) := ⟨p,by
    linarith only [cap,mul_le_mul_of_nonneg_left lo p.le]⟩
  refine ⟨S,?_,?_⟩
  · rw [le_div_iff₀ (by positivity : 0 < 1000*sourceRadius n)]
    linarith only [cap,mul_le_mul_of_nonneg_left hi p.le]
  · apply lt_of_lt_of_le _ (pitch_anti h)
    rw [pitch,lt_div_iff₀ (by positivity : 0 < (1000:ℝ)*16^(stations n))]
    have e : sourceRadius n ^ 40 ≤ sourceRadius n := by simpa using S.mono (i:=40) (j:=1) (by decide)
    linarith only [cap,mul_le_mul_of_nonneg_right e (by positivity : (0:ℝ) ≤ 16^(stations n))]

theorem source_tight (n : ℕ) {m : ℕ} (h : m ≤ stages n) :
    200000 * boardWidth n * levels (sourceRadius n) (boardWidth n) m ≤ sourceRadius n^44 := by
  let b := powerCost n+4
  obtain ⟨l,r⟩ := count_bounds n
  have u : 0 < boardWidth n := by linarith
  have v : 200000 * boardWidth n ≤ 2^(18+b) := by
    rw [pow_add]
    exact mul_le_mul (by norm_num) r u.le (by positivity)
  have w : 1000 * boardWidth n ≤ 2^(10+b) := by
    rw [pow_add]
    exact mul_le_mul (by norm_num) r u.le (by positivity)
  have y : 200000 * boardWidth n * (1000*boardWidth n)^m ≤ (2:ℝ)^(sourceBits n) := by
    apply (mul_le_mul v (pow_le_pow_left₀ (by positivity) w m) (by positivity) (by positivity)).trans
    rw [←pow_mul,←pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have t := Nat.mul_le_mul_left (10+b) h
    unfold sourceBits
    unfold b at *
    omega
  have t : sourceRadius n*(200000 * boardWidth n * (1000*boardWidth n)^m) ≤ 1 := by
    rw [sourceRadius,tolerance,one_div,inv_mul_le_iff₀ (by positivity),mul_one]
    exact y
  rw [levels]
  linarith only [mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ sourceRadius n^44)]

variable {n : ℕ} (I : SingleCut.Instance n)

def wire := (FreeNet.Source.Wire.wiring I).length

theorem station_count :
    Fintype.card (Row I) ≤ stations (wire I) ∧ Fintype.card (Col I) ≤ stations (wire I) ∧
      2*groups I ≤ stages (wire I) := by
  obtain ⟨l,r⟩ := counts I
  change Fintype.card (Row I) = _ at l
  change Fintype.card (Col I) = _ at r
  have u := linear I
  unfold wire stations stages groups
  unfold budget at l r
  omega

theorem room : RoomFor I (boardWidth (wire I)) := by
  obtain ⟨l,r,_⟩ := station_count I
  have a : (Fintype.card (Row I):ℝ) ≤ stations (wire I) := by exact_mod_cast l
  have b : (Fintype.card (Col I):ℝ) ≤ stations (wire I) := by exact_mod_cast r
  unfold boardWidth
  constructor <;> linarith only [a,b,Nat.cast_nonneg (α:=ℝ) (stations (wire I))]

theorem explicit_scale : Scale I (sourceRadius (wire I)) (boardWidth (wire I)) :=
  ⟨source_space _ (station_count I).1,source_space _ (station_count I).2.1,
    (count_bounds _).1,fun _ h => source_tight _ (h.trans (station_count I).2.2)⟩

#print axioms explicit_scale
#print axioms room
end SaddleMount.Strip.Source
end
