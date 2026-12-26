import GridStability
import Mathlib.Data.Nat.Choose.Basic

noncomputable section
namespace SaddleMount.TrianglePair.Approx.Grid.Anchored
open EffectivePlane ExplicitNormal TriangleTree.Deform

def bin₂ (n : ℕ) : ℤ := n.choose 2
def bin₃ (n : ℕ) : ℤ := n.choose 3

def polynomial (a b c d : I) (n : ℕ) : I :=
  a + (((n:ℤ)-2*bin₂ n+3*bin₃ n) • (b-a) +
    (bin₂ n-3*bin₃ n) • (c-a) + bin₃ n • (d-a))

theorem bin₂_eq (n : ℕ) : (bin₂ n:ℝ) = n*((n:ℝ)-1)/2 := by
  simp only [bin₂,Int.cast_natCast]
  induction n with
  | zero => norm_num
  | succ i ih =>
    rw [Nat.choose_succ_succ' i 1,Nat.choose_one_right,Nat.cast_add,ih,Nat.cast_succ]
    ring

theorem bin₃_eq (n : ℕ) : (bin₃ n:ℝ) = n*((n:ℝ)-1)*(n-2)/6 := by
  simp only [bin₃,Int.cast_natCast]
  induction n with
  | zero => norm_num
  | succ i ih =>
    have e := bin₂_eq i
    simp only [bin₂,Int.cast_natCast] at e
    rw [Nat.choose_succ_succ' i 2,Nat.cast_add,e,ih,Nat.cast_succ]
    ring

theorem polynomial_eq (a b c d : I) (n : ℕ) :
    integerLift (polynomial a b c d n) =
      curve (integerLift a) (integerLift b) (integerLift c) (integerLift d) n := by
  ext <;> simp only [integerLift,polynomial,curve,affine,basis,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul,Int.cast_add,
    Int.cast_mul,Int.cast_natCast,Int.cast_sub,Int.cast_ofNat,bin₂_eq,bin₃_eq] <;> ring

theorem lift_inj : Function.Injective integerLift := by
  intro a b h
  simpa [integerLift,Prod.ext_iff] using h

theorem fixed (a b c d : I) :
    polynomial a b c d 0 = a ∧ polynomial a b c d 1 = b ∧
    polynomial a b c d 2 = c ∧ polynomial a b c d 3 = d := by
  have v := knots (integerLift a) (integerLift b) (integerLift c) (integerLift d)
  simp only [←lift_inj.eq_iff,polynomial_eq]
  norm_num
  exact v

theorem orient_eq (x a b c : I) :
    orient (integerLift x) (integerLift a) (integerLift b) (integerLift c) =
      (signed x a b c:ℝ) := by
  rw [← integer_triple]
  simp only [orient,SaddleShell.volume,triple,inner,crossR]
  ring

theorem nonzero {a b c d : I} {x i j l : ℕ}
    (frame : signed a b c d ≠ 0) (h : Four.distinct (x,i,j,l)) :
    signed (polynomial a b c d x) (polynomial a b c d i)
      (polynomial a b c d j) (polynomial a b c d l) ≠ 0 := by
  have u : orient (integerLift a) (integerLift b) (integerLift c) (integerLift d) ≠ 0 :=
    by rw [orient_eq]; exact_mod_cast frame
  have d : i ≠ x ∧ j ≠ x ∧ l ≠ x ∧ j ≠ i ∧ l ≠ i ∧ l ≠ j := h
  obtain ⟨p,q,r,s,t,v⟩ := d
  intro z
  have eq := orient_eq (polynomial a b c d x) (polynomial a b c d i)
    (polynomial a b c d j) (polynomial a b c d l)
  simp only [polynomial_eq,z,Int.cast_zero] at eq
  exact curve_ok u (by exact_mod_cast p) (by exact_mod_cast q) (by exact_mod_cast r)
    (by exact_mod_cast s) (by exact_mod_cast t) (by exact_mod_cast v) eq

variable {k m : ℕ}

theorem coefficient {n : ℕ} (h : n ≤ 2^k) :
    |(basis n).1| ≤ (2:ℝ)^(3*(k+2)) ∧ |(basis n).2.1| ≤ (2:ℝ)^(3*(k+2)) ∧
    |(basis n).2.2| ≤ (2:ℝ)^(3*(k+2)) := by
  let t := (2:ℝ)^(k+2)
  have bound {v : ℝ} (a : 0 ≤ v) (b : v ≤ 3) : |(n:ℝ)-v| ≤ t := by
    have x : (n:ℝ) ≤ 2^k := by exact_mod_cast h
    unfold t
    rw [abs_le,pow_add]
    constructor <;> linarith only [x,a,b,Nat.cast_nonneg (α:=ℝ) n,
      one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k)]
  have h0 : |(n:ℝ)| ≤ t := by simpa using bound (v:=0) le_rfl (by norm_num)
  have h1 := bound (v:=1) (by norm_num) (by norm_num)
  have h2 := bound (v:=2) (by norm_num) (by norm_num)
  have h3 := bound (v:=3) (by norm_num) (by norm_num)
  have prod {x y : ℝ} (a : |x| ≤ t) (b : |y| ≤ t) : |(n:ℝ)*x*y| ≤ (2:ℝ)^(3*(k+2)) := by
    rw [abs_mul,abs_mul,Nat.mul_comm 3,pow_mul,pow_succ,sq]
    exact mul_le_mul (mul_le_mul h0 a (abs_nonneg _) (by positivity)) b
      (abs_nonneg _) (by positivity)
  simp only [basis,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by norm_num : (0:ℝ) < 6)]
  exact ⟨(div_le_self (abs_nonneg _) (by norm_num)).trans (prod h2 h3),
    (div_le_self (abs_nonneg _) (by norm_num)).trans (prod h1 h3),
    (div_le_self (abs_nonneg _) (by norm_num)).trans (prod h1 h2)⟩

def scale (m k : ℕ) := m+3*(k+2)+3

theorem polynomial_size {a b c d : I} (ha : ‖integerLift a‖ ≤ (2:ℝ)^m)
    (hb : ‖integerLift b‖ ≤ (2:ℝ)^m) (hc : ‖integerLift c‖ ≤ (2:ℝ)^m)
    (hd : ‖integerLift d‖ ≤ (2:ℝ)^m) {n : ℕ} (h : n ≤ 2^k) :
    ‖integerLift (polynomial a b c d n)‖ ≤ (2:ℝ)^(scale m k) := by
  let j := 3*(k+2)
  have one {u : ℝ} {X : I} (t : |u| ≤ 2^j) (x : ‖integerLift X‖ ≤ (2:ℝ)^m) :
      ‖u • (integerLift X - integerLift a)‖ ≤ 2*(2:ℝ)^(m+j) := by
    rw [norm_smul,Real.norm_eq_abs]
    apply (mul_le_mul t ((norm_sub_le _ _).trans (add_le_add x ha)) (norm_nonneg _) (by positivity)).trans
    rw [pow_add]
    exact le_of_eq (by ring)
  obtain ⟨u,v,w⟩ := coefficient h
  have h₁ := one u hb
  have h₂ := one v hc
  have h₃ := one w hd
  have h₀ := ha.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right m j))
  rw [polynomial_eq,curve,affine]
  apply (norm_add_le _ _).trans
  apply (add_le_add h₀ ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃))).trans
  change _ ≤ (2:ℝ)^(m+j+3)
  rw [pow_add _ (m+j) 3]
  linarith only [show (0:ℝ) ≤ 2^(m+j) by positivity]

#print axioms nonzero
#print axioms polynomial_size
end SaddleMount.TrianglePair.Approx.Grid.Anchored
end
