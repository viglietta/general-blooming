import EffectivePlaneError
import BitGridHeight

namespace SaddleMount.EffectivePlane
open ExplicitNormal FreeNet.BitGrid

def Bound (b : ℕ) (x : V) :=
  Height b x.1 ∧ Height b x.2.1 ∧ Height b x.2.2

variable {b c : ℕ} {n x y v p q : V}

theorem reduced {r : ℚ} (h : Height b (r : ℝ)) :
    r.num.natAbs ≤ 2^b ∧ r.den ≤ 2^b := by
  obtain ⟨a,d,hd,ha,hd',eq⟩ := h
  have e : (a : ℚ) / d = r := by
    apply (div_eq_iff (by exact_mod_cast hd)).mpr
    rw [mul_comm]
    exact_mod_cast eq.symm
  obtain ⟨j,ea,ed⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den a hd
  rw [e] at ea ed
  have hj : 1 ≤ |j| := by
    have : j ≠ 0 := by intro z; simp [z] at ed; contradiction
    have ht : 0 < |j| := abs_pos.mpr this
    omega
  have ha' : |r.num| ≤ (2:ℤ)^b := by
    rw [ea,abs_mul] at ha
    exact (le_mul_of_one_le_left (abs_nonneg _) hj).trans ha
  have hd'' : |(r.den : ℤ)| ≤ (2:ℤ)^b := by
    rw [ed,abs_mul] at hd'
    exact (le_mul_of_one_le_left (abs_nonneg _) hj).trans hd'
  rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ r.den)] at hd''
  have eq' : (r.num.natAbs : ℤ) = |r.num| := by simp
  rw [← eq'] at ha'
  exact ⟨by exact_mod_cast ha',by exact_mod_cast hd''⟩

theorem Bound.mono (a : Bound b x) (h : b ≤ c) : Bound c x :=
  ⟨a.1.mono h,a.2.1.mono h,a.2.2.mono h⟩

theorem Bound.sub (a : Bound b x) (d : Bound c y) : Bound (b+c+1) (x-y) := by
  simp only [Bound,Prod.fst_sub,Prod.snd_sub,Rat.cast_sub]
  exact ⟨a.1.sub d.1,a.2.1.sub d.2.1,a.2.2.sub d.2.2⟩

theorem Bound.smul {z : ℚ} (a : Bound b x) (d : Height c (z:ℝ)) : Bound (c+b) (z • x) := by
  simp only [Bound,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Rat.cast_mul]
  exact ⟨d.mul a.1,d.mul a.2.1,d.mul a.2.2⟩

theorem Bound.inner (a : Bound b x) (d : Bound c y) : Height (3*(b+c)+2) (dot x y : ℝ) := by
  simp only [dot,Rat.cast_mul,Rat.cast_add]
  exact (((a.1.mul d.1).add (a.2.1.mul d.2.1)).add (a.2.2.mul d.2.2)).mono (by omega)

theorem Bound.signed (a : Bound b n) (x : V) : Bound b (seed n x) := by
  unfold EffectivePlane.seed
  split
  · exact a
  · simp only [Bound,Prod.fst_neg,Prod.snd_neg,Rat.cast_neg]
    exact ⟨a.1.neg,a.2.1.neg,a.2.2.neg⟩

theorem Bound.snap (hn : Bound b n) (hx : Bound b x) : Bound (24*b+16) (snap n x) := by
  have a := hn.signed x
  have k := a.sub hx
  have ratio : Height (21*b+14) ((2 * dot (seed n x) (seed n x - x) /
      dot (seed n x - x) (seed n x - x) : ℚ) : ℝ) := by
    push_cast
    exact ((Height.two.mul (a.inner k)).div (k.inner k)).mono (by omega)
  exact (a.sub (k.smul ratio)).mono (by omega)

theorem Bound.free (hx : Bound b x) : Bound (24*b+16) (free x) := by
  have e : Bound 0 (1,0,0) := by
    simp only [Bound,Rat.cast_one,Rat.cast_zero]
    exact ⟨Height.one,Height.zero,Height.zero⟩
  exact (e.mono (Nat.zero_le b)).snap hx

theorem Bound.project (hv : Bound b v) (hx : Bound b x) :
    Bound (14*b+5) (project v x) := by
  have ratio : Height (12*b+4) ((dot x v / dot v v : ℚ) : ℝ) := by
    rw [Rat.cast_div]
    exact ((hx.inner hv).div (hv.inner hv)).mono (by omega)
  exact (hx.sub (hv.smul ratio)).mono (by omega)

theorem Bound.transmit (hn : Bound b n) (hv : Bound b v) (hx : Bound b x) :
    Bound (336*b+136) (transmit n v x) :=
  ((hn.mono (show b ≤ 14*b+5 by omega)).snap (hv.project hx)).mono (by omega)

theorem pencil_height (hn : Bound b n) (hp : Bound b p) (hq : Bound b q) (hx : Bound b x) :
    Bound (672*b+472) (pencil n p q x).1 ∧
      Height (2019*b+1418) ((pencil n p q x).2 : ℝ) := by
  have a := (hn.mono (show b ≤ b+b+1 by omega)).transmit (hq.sub hp) (hx.mono (by omega))
  exact ⟨a.mono (by omega),(hp.inner a).mono (by omega)⟩

#print axioms reduced
#print axioms Bound.free
#print axioms pencil_height
end SaddleMount.EffectivePlane
