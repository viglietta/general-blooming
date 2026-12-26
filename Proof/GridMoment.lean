import ApproxGeneric
import Mathlib.Data.Int.ModEq

namespace SaddleMount.TrianglePair.Approx.Grid
open EffectivePlane TriangleTree.Deform

abbrev I := ℤ × ℤ × ℤ

def modulus (k : ℕ) : ℤ := 2^(6*k+1)

def moment (i : ℕ) : I := ((i:ℤ),(i:ℤ)^2,(i:ℤ)^3)

def vol (x y z : I) : ℤ :=
  x.1*(y.2.1*z.2.2-y.2.2*z.2.1) +
  x.2.1*(y.2.2*z.1-y.1*z.2.2) +
  x.2.2*(y.1*z.2.1-y.2.1*z.1)

def signed (x a b c : I) := vol (a-x) (b-x) (c-x)

def tag (k : ℕ) (x : I) (i : ℕ) : I := modulus k • x + moment i

def same (m : ℤ) (v w : I) :=
  Int.ModEq m v.1 w.1 ∧ Int.ModEq m v.2.1 w.2.1 ∧ Int.ModEq m v.2.2 w.2.2

theorem same.sub {m : ℤ} {x y v w : I} (p : same m x y) (q : same m v w) :
    same m (x-v) (y-w) :=
  ⟨p.1.sub q.1,p.2.1.sub q.2.1,p.2.2.sub q.2.2⟩

theorem vol_mod {m : ℤ} {a b c x y z : I} (p : same m a x)
    (q : same m b y) (r : same m c z) : Int.ModEq m (vol a b c) (vol x y z) :=
  ((p.1.mul ((q.2.1.mul r.2.2).sub (q.2.2.mul r.2.1))).add
    (p.2.1.mul ((q.2.2.mul r.1).sub (q.1.mul r.2.2)))).add
    (p.2.2.mul ((q.1.mul r.2.1).sub (q.2.1.mul r.1)))

theorem tag_mod (k : ℕ) (x : I) (i : ℕ) : same (modulus k) (tag k x i) (moment i) := by
  have h (u v : ℤ) : Int.ModEq (modulus k) (modulus k*u + v) v := by
    simpa only [zero_add] using (dvd_mul_right (modulus k) u).modEq_zero_int.add_right v
  simpa only [same,tag,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    using And.intro (h x.1 (moment i).1) (And.intro (h x.2.1 (moment i).2.1)
      (h x.2.2 (moment i).2.2))

theorem tag_signed_mod (k : ℕ) (x a b c : I) (i j l r : ℕ) :
    Int.ModEq (modulus k)
      (signed (tag k x i) (tag k a j) (tag k b l) (tag k c r))
      (signed (moment i) (moment j) (moment l) (moment r)) :=
  vol_mod ((tag_mod k a j).sub (tag_mod k x i))
    ((tag_mod k b l).sub (tag_mod k x i)) ((tag_mod k c r).sub (tag_mod k x i))

theorem moment_formula (i j l r : ℕ) :
    signed (moment i) (moment j) (moment l) (moment r) =
      ((j:ℤ)-i)*(l-i:ℤ)*(r-i:ℤ)*(l-j:ℤ)*(r-j:ℤ)*(r-l:ℤ) := by
  simp only [signed,moment,vol,Prod.fst_sub,Prod.snd_sub]
  ring

theorem moment_ne {i j l r : ℕ} (h : Four.distinct (i,j,l,r)) :
    signed (moment i) (moment j) (moment l) (moment r) ≠ 0 := by
  have d : j ≠ i ∧ l ≠ i ∧ r ≠ i ∧ l ≠ j ∧ r ≠ j ∧ r ≠ l := h
  obtain ⟨a,b,c,e,f,g⟩ := d
  have sub {i j : ℕ} (p : j ≠ i) : (j:ℤ)-i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast p)
  rw [moment_formula]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (sub a) (sub b)) (sub c)) (sub e)) (sub f)) (sub g)

theorem moment_lt {i j l r k : ℕ} (hi : i ≤ 2^k) (hj : j ≤ 2^k)
    (hl : l ≤ 2^k) (hr : r ≤ 2^k) :
    |signed (moment i) (moment j) (moment l) (moment r)| < modulus k := by
  have sub {i j : ℕ} (p : j ≤ 2^k) (q : i ≤ 2^k) : |(j:ℤ)-i| ≤ 2^k := by
    have a : (i:ℤ) ≤ 2^k := by exact_mod_cast q
    have b : (j:ℤ) ≤ 2^k := by exact_mod_cast p
    rw [abs_le]
    omega
  have mul {a b : ℤ} {j : ℕ} (p : |a| ≤ 2^j) (q : |b| ≤ 2^k) : |a*b| ≤ 2^(j+k) := by
    rw [pow_add,abs_mul]
    exact mul_le_mul p q (abs_nonneg _) (by positivity)
  have e := mul (mul (mul (mul (mul (sub hj hi) (sub hl hi))
    (sub hr hi)) (sub hl hj)) (sub hr hj)) (sub hr hl)
  rw [moment_formula]
  apply lt_of_le_of_lt e
  exact pow_lt_pow_right₀ (by decide) (by omega)

theorem tag_general {i j l r k : ℕ} (hi : i ≤ 2^k) (hj : j ≤ 2^k)
    (hl : l ≤ 2^k) (hr : r ≤ 2^k) (h : Four.distinct (i,j,l,r)) (x a b c : I) :
    signed (tag k x i) (tag k a j) (tag k b l) (tag k c r) ≠ 0 := by
  intro z
  have t := (tag_signed_mod k x a b c i j l r).symm
  rw [z,Int.modEq_zero_iff_dvd] at t
  have ht := moment_lt hi hj hl hr
  have e : 0 < modulus k := by unfold modulus; positivity
  have b : (signed (moment i) (moment j) (moment l) (moment r)).natAbs <
      (modulus k).natAbs := by
    have lt : |signed (moment i) (moment j) (moment l) (moment r)| < |modulus k| := by
      rw [abs_of_pos e]
      exact ht
    exact_mod_cast (by simpa only [Int.natCast_natAbs] using lt :
      (((signed (moment i) (moment j) (moment l) (moment r)).natAbs : ℕ):ℤ) <
      ((modulus k).natAbs:ℤ))
  exact moment_ne h (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs t b)

#print axioms tag_general

end SaddleMount.TrianglePair.Approx.Grid
