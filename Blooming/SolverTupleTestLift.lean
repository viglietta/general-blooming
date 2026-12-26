import SolverSignTupleLift
import SolverAxisSingle

namespace Bridge.Workspace.TupleTest
open Complexity FiniteDrawing.FiniteZero Thom Thom.Rational Finset
open Param (Bivariate)
noncomputable section

def lift₂ {R : Type} [CommRing R] (M N : ℕ) (g : ℕ → ℕ → R) (a b d : R) :=
  homogeneous N (fun j => homogeneous M (g j) a d) b d

theorem hom_value (n : ℕ) (f : ℕ → ℝ) (a : ℝ) {d : ℝ} (hd : d ≠ 0) :
    homogeneous n f a d = value n f (a/d) * d^(2*n) := by
  rw [value,sum_mul]
  apply sum_congr rfl
  intro j hj
  have le := mem_range.mp hj
  rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero j hd),
    mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)]

theorem value_scale (n : ℕ) (f : ℕ → ℝ) (t c : ℝ) :
    value n (fun j => f j * c) t = value n f t * c := by
  rw [value,value,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem lift₂_sign (M N : ℕ) (g : Polar.Table) (a b : ℝ) {d : ℝ} (hd : d ≠ 0) :
    signed (lift₂ M N (fun j i => (g j i : ℝ)) a b d) =
      signed (Bivariate M N g (a/d) (b/d)) := by
  have pos (n : ℕ) : 0 < d^(2*n) := by rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero hd) _
  simp only [lift₂,hom_value _ _ _ hd,value_scale,signed_mul,signed_pos (pos _),mul_one]
  rfl

theorem lift₂_bounded (M N : ℕ) (g : ℕ → ℕ → ℝ) {m : ℕ} {a b d : ℝ → ℝ}
    (ha : Bounded m a) (hb : Bounded m b) (hd : Bounded m d) :
    Bounded (2*M*m + 2*N*m) (fun t => lift₂ M N g (a t) (b t) (d t)) := by
  apply Bounded.sum_bounded (v:=fun j t =>
    homogeneous M (g j) (a t) (d t) * b t ^ j * d t ^ (2*N-j))
  intro j hj
  apply (((bounded_homogeneous M (g j) ha hd).mul (hb.pow j)).mul
    (hd.pow (2*N-j))).mono
  rw [Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le (show j ≤ 2*N by omega)]

theorem lift₂_cast (M N : ℕ) (g : Polar.Table) (a b d : ℤ) :
    ((lift₂ M N g a b d : ℤ) : ℝ) = lift₂ M N (fun j i => (g j i : ℝ)) a b d := by
  simp only [lift₂,homogeneous,Int.cast_sum,Int.cast_mul,Int.cast_pow]

theorem origin (M N : ℕ) (g : Polar.Table) : Bivariate M N g 0 0 = g 0 0 := by
  have zero (d : ℕ) (f : ℕ → ℝ) : value d f 0 = f 0 := by
    rw [value,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos d))]
    · simp
    · intro i _ ne
      simp [zero_pow ne]
  simp only [Bivariate,Extremum.twoValue,zero]

variable {X : Type} {s : X → Word} {M N m : X → ℕ} {g : X → Polar.Table}

theorem lift₂_space {a b d : X → ℤ} (hM : Short s M) (hN : Short s N)
    (hg : Walk.Entries s g) (ha : ExactInt s a) (hb : ExactInt s b) (hd : ExactInt s d) :
    ExactInt s (fun x => lift₂ (M x) (N x) (g x) (a x) (b x) (d x)) := by
  have rows : IntFamily s (fun x j => homogeneous (M x) (g x j) (a x) (d x)) := by
    intro Y u x j ctx hj
    have row : IntFamily u (fun y => g (x y) (j y)) := by
      intro Z t y i e hi
      exact hg (x ∘ y) (ctx.lift y e) (hj.lift y e) hi
    exact homogeneous_space (f:=fun y => g (x y) (j y)) (hM.lift x ctx) row
      (ha.lift x ctx) (hd.lift x ctx)
  exact homogeneous_space (f:=fun x j => homogeneous (M x) (g x j) (a x) (d x)) hN rows hb hd

theorem cap_space (hM : Short s M) (hN : Short s N) (hm : Short s m) :
    Short s (fun x => 2*M x*m x + 2*N x*m x) :=
  (((Short.const s 2).mul hM).mul hm).add (((Short.const s 2).mul hN).mul hm)

#print axioms lift₂_sign
#print axioms lift₂_bounded
#print axioms lift₂_space
end
end Bridge.Workspace.TupleTest
