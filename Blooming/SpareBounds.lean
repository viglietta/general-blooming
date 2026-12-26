import AnglePath
import BasePolygon

noncomputable section
namespace SaddleKin
namespace Side
variable {n T M E K L δ : ℝ} (s : Scale n T M E K L δ) {i : ℕ}

include s in
theorem shallow {t : ℝ} (h : 100*(i:ℝ) ≤ n) (ht : |t-center n T i| ≤ 1/2) :
    -(21/20)*T ≤ t := by
  have hp := npos s
  have hq : ((i:ℝ)-1/2)/n ≤ 1/100 := (div_le_iff₀ hp).mpr (by linarith)
  have hl := mul_le_mul_of_nonneg_left hq (show 0 ≤ T by linarith [s.big,s.tall])
  unfold center at ht
  linarith [(abs_le.mp ht).1,s.big,s.tall]

include s in
theorem projected_low {y q : ℝ} (h : 100*(i:ℝ) ≤ n)
    (hy : Projected n M E (center n T i) y q) :
    -(21/20)*T ≤ y ∧ 0 ≤ q ∧ q ≤ 2*M := by
  obtain ⟨c,a,b,q₀,hc,hc',ha,hb,hq,rfl,rfl⟩ := hy.data
  have ha' := shallow s h ha
  have hb' : -(21/20)*T ≤ b := by linarith [(abs_le.mp hb).1,s.big,s.tall]
  have hq' : 0 ≤ q₀ := by linarith [(abs_le.mp hq).1,s.small,s.deep,s.big]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hc'),
          mul_le_mul_of_nonneg_left hb' hc], mul_nonneg hc hq',
      (mul_le_of_le_one_left hq' hc').trans
        (by linarith [(abs_le.mp hq).2,s.small,s.deep,s.big])⟩

theorem line_low (d : Side) (hi : 1 ≤ i) (hin : (i:ℝ) ≤ n)
    {y : ℝ} (hy : -(21/20)*T ≤ y) : -(1/100)*T ≤ (d.mount s).F i y := by
  have p := d.plate s hi hin
  have ii : 0 < (d.mount s).I i :=
    (intercept_bound s (by exact_mod_cast hi : (1:ℝ) ≤ i) hin (d.base_bound s)).1
  have h : (d.mount s).A i ≤ 1/1000 := by linarith [p.A₁,s.tiny]
  unfold Chain.F line
  linarith [mul_le_mul_of_nonneg_left hy p.A₀,
    mul_le_mul_of_nonneg_right h (show 0 ≤ T by linarith [s.big,s.tall]),s.tall,s.big]

theorem front_low (d : Side) (hi : 1 ≤ i) (hin : (i:ℝ) ≤ n)
    (h : 100*(i:ℝ) ≤ n) (large : 100*M ≤ T) {p : V} (hp : d.Panel s i p)
    (r : ℝ) : -(6/5)*T ≤ (d.rotate s i r p).x + (d.rotate s i r p).y := by
  obtain ⟨pr,eq,_⟩ := d.panel_move s hi hin hp r
  obtain ⟨hy,hq,hq'⟩ := projected_low s h pr
  have hh := line_low s d hi hin hy
  have lo : -2 ≤ d.gapFactor s i r := by
    linarith [(abs_le.mp (d.error s hi hin r)).1,s.tiny,
      (abs_le.mp (motion_bounds (d.norm_axis s hi hin).1 r).1).1]
  have aux (z : V) : z.x+z.y = d.X z+d.Y z := by
    cases d <;> simp [X,Y,add_comm]
  rw [aux]
  linarith [mul_le_mul_of_nonneg_left lo hq,s.tall,s.big]

end Side
end SaddleKin

namespace FreeNet
open SaddleKin
variable {E V : Type} [Fintype E] [Fintype V]

theorem short_index (i : Pin E V) : 100*(ix i:ℝ) ≤ 1/rho E V := by
  change 100*(ix i:ℝ) ≤ 1/(1/size E V)
  rw [one_div_one_div,size]
  have a : (0:ℝ) ≤ Fintype.card (L E) := by positivity
  have b : (0:ℝ) ≤ Fintype.card (R V) := by positivity
  rcases i with l|k
  · have h : (num l:ℝ) ≤ Fintype.card (L E) := by exact_mod_cast (num_range l).2
    rw [ix]
    linarith
  · have h : (num k:ℝ) ≤ Fintype.card (R V) := by exact_mod_cast (num_range k).2
    rw [ix]
    linarith

theorem tall_mount (E V : Type) [Fintype E] [Fintype V] :
    100*(1/(rho E V)^3) ≤ 1/(rho E V)^40 := by
  let n := 1/rho E V
  have hb : 1000000 ≤ n := (sc E V).big
  have hp : 0 < n := by linarith
  rw [← one_div_pow,← one_div_pow]
  change 100*n^3 ≤ n^40
  have h : n ≤ n^37 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ n by linarith)
      (by decide : 1 ≤ 37)
  rw [show 40 = 37+3 by decide,pow_add]
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hp.le _)

end FreeNet
