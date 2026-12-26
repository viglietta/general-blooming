import SolverSampleYard
import SolverBookBackbone

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet.Distributed.Twelve hiding reach
open SaddleKin SaddleMount
open Attach Crossing FanSample FanSample.Junction
open scoped Classical
set_option maxHeartbeats 490000
set_option synthInstance.maxSize 512
variable {n i : ℕ} {E : Type} [Fintype E] {r : ℝ} {p o : V}
    (G : Incidence E n) (S : Space r n) (d : Side)

private theorem scaled_le {a : ℝ} (h : Pair.Small r)
    (u : |a / reach r| ≤ 2*r^39) : |a| ≤ reach r/1000 := by
  rw [abs_div,abs_of_pos (reach_pos h.pos)] at u
  have q := (div_le_iff₀ (reach_pos h.pos)).mp u
  linarith only [q,reach_pos h.pos,mul_le_mul_of_nonneg_right (h.drop 39 0) (reach_pos h.pos).le]

theorem station_drift (h : i ≤ n) :
    let C := track G S d
    |C.place i - C.place n| ≤ reach r/1000 * (C.time n - C.time i) := by
  intro C
  rcases h.eq_or_lt with u|u
  · simp [u]
  have a := scaled_le S.toSmall (chord_rate G S (sign d) u le_rfl)
  have t := sub_nonneg.mpr (C.increasing u le_rfl).le
  have e := C.chord u le_rfl
  rw [← e.1,← e.2,show C.intercept i n - C.chordSlope i n * C.time i -
      (C.intercept i n - C.chordSlope i n * C.time n) =
      C.chordSlope i n * (C.time n-C.time i) by ring,abs_mul,abs_of_nonneg t]
  exact mul_le_mul_of_nonneg_right a t

theorem line_drift (h : i < n) {t : ℝ} (v : t ≤ (track G S d).time (i+1)) :
    let C := track G S d
    |C.atTime i t - C.place n| ≤ reach r/1000 * (C.time n - t) := by
  intro C
  have a := scaled_le S.toSmall (small_rate G S (sign d) h)
  have b := station_drift G S d (i:=i+1) h
  have e : C.atTime i t - C.place n = C.slope i * (C.time (i+1)-t) +
      (C.place (i+1) - C.place n) := by
    rw [← C.meets h,Balance.Chain.atTime,Balance.Chain.atTime]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr v)]
  have c := mul_le_mul_of_nonneg_right a (sub_nonneg.mpr v)
  change |C.slope i| * (C.time (i+1)-t) ≤ _ at c
  linarith only [b,c]

private theorem error_drift (h : Pair.Small r) {z f x t : ℝ}
    (u : 0 ≤ z) (q : z ≤ 4*t) (v : |f| ≤ 2) (e : r^3*x = z*f) :
    |x| ≤ reach r/1000 * t := by
  have a := congrArg abs e
  rw [abs_mul,abs_mul,abs_of_pos (pow_pos h.pos 3),abs_of_nonneg u] at a
  have p := h.pos
  have w : 8 ≤ r^3 * (reach r/1000) := by
    unfold reach
    field_simp
    linarith only [h.drop 37 0,pow_pos p 37]
  apply le_of_mul_le_mul_left _ (pow_pos p 3)
  linarith only [a,mul_le_mul_of_nonneg_left v u,q,
    mul_le_mul_of_nonneg_right w (show 0 ≤ t by linarith only [q,u])]

theorem drift (h : i < n) (P : Surface (track G S d) d r i p) (x : ℝ) :
    let C := track G S d
    let W := image G S d i x p
    let y := reach r * (C.time n - countAt d r W)
    |d.X W - C.place n| ≤ y/100 ∧ |Front.depth r W| ≤ y/100 := by
  intro C W y
  have a := trace G S d h P x
  dsimp only at a
  obtain ⟨q,z,t,_⟩ := a.sample.near (times C (i:=i+1) h).1 (by linarith only [S.drop 8 0])
  have u : countAt d r W ≤ C.time (i+1) := sub_nonneg.mp q
  have b := line_drift G S d h u
  have c := valid G S d h
  have g : |Front.gap d (rail G S d h) x| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (c.error x),
      abs_le.mp (motion_bounds c.norm.1 x).1,S.drop 10 0]
  have f : |ratio (Front.axis d (rail G S d h)) (Front.rate d (rail G S d h)) x| ≤ 2 := by
    unfold ratio
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (motion_bounds c.norm.1 x).2,abs_le.mp (rate_term c x)]
  have w : 0 ≤ C.time n - countAt d r W :=
    sub_nonneg.mpr (u.trans ((times C (i:=i+1) h).2.trans C.ends.2.1.ge))
  have m : level r p ≤ 4*(C.time n - countAt d r W) := by
    linarith only [t,(times C (i:=i+1) h).2,C.ends.2.1]
  have e := error_drift S.toSmall z m g a.offset
  have v := error_drift S.toSmall z m f (x:=Front.depth r W) a.depth
  have hy := mul_nonneg (reach_pos S.pos).le w
  constructor
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp b,abs_le.mp e,hy]
  linarith only [v,hy]

#print axioms drift
end TriangleTree.Book.Clear
