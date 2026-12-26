import SolverRationalLogic
import SolverThomOrderSpace

namespace FiniteDrawing.FiniteZero.Thom.Rational
open Finset Bridge.Workspace Complexity
noncomputable section

def homogeneous {A : Type} [CommRing A] (d : ℕ) (f : ℕ → A) (a b : A) :=
  ∑ j ∈ range (d+1), f j * a^j * b^(2*d-j)

theorem homogeneous_sign {d : ℕ} {Q : Poly} (dq : natDegree Q ≤ d)
    (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    signed (homogeneous d Q.coeff a b) = signed (Q.eval (a/b)) := by
  have eq : homogeneous d Q.coeff a b = Q.eval (a/b) * b^(2*d) := by
    rw [eval_value dq,value,sum_mul]
    apply sum_congr rfl
    intro j hj
    have le := mem_range.mp hj
    rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero j hb),
      mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)]
  have pos : 0 < b^(2*d) := by rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero hb) _
  rw [eq,signed_mul,signed_pos pos,mul_one]

theorem Bounded.sum_bounded {m : ℕ} {v : ℕ → ℝ → ℝ} (k : ℕ)
    (h : ∀ i < k, Bounded m (v i)) :
    Bounded m (fun a => ∑ i ∈ Finset.range k, v i a) := by
  induction k with
  | zero => simpa using (const 0).mono (Nat.zero_le m)
  | succ k ih =>
    simpa only [sum_range_succ] using
      (ih fun i hi => h i (Nat.lt_succ_of_lt hi)).add (h _ (Nat.lt_succ_self _))

theorem bounded_homogeneous (d : ℕ) (f : ℕ → ℝ) {m : ℕ} {a b : ℝ → ℝ}
    (ha : Bounded m a) (hb : Bounded m b) :
    Bounded (2*d*m) (fun t => homogeneous d f (a t) (b t)) := by
  apply Bounded.sum_bounded (v:=fun j t => f j * a t ^ j * b t ^ (2*d-j))
  intro j hj
  apply (((Bounded.const (f j)).mul (ha.pow j)).mul (hb.pow (2*d-j))).mono
  rw [zero_add,← Nat.add_mul, Nat.add_sub_of_le (show j ≤ 2*d by omega)]

variable {X : Type} {s : X → Word} {P Q A B : X → Poly} {d r m i : X → ℕ}

theorem homogeneous_space {f : X → ℕ → ℤ} {a b : X → ℤ}
    (hd : Short s d) (hf : IntFamily s f) (ha : ExactInt s a) (hb : ExactInt s b) :
    ExactInt s (fun x => homogeneous (d x) (f x) (a x) (b x)) := by
  have H : IntFamily s (fun x j => f x j * a x ^ j * b x ^ (2*d x-j)) := by
    intro Y u x j ctx hj
    exact ((hf x ctx hj).mul ((ha.lift x ctx).pow hj)).mul
      ((hb.lift x ctx).pow (((Short.const u 2).mul (hd.lift x ctx)).sub hj))
  exact H.sum hd.succ

theorem lift_unary
    (hq : PolyAccess s Q) (hd : Short s d)
    (ha : PolyAccess s A) (hb : PolyAccess s B) (hm : Short s m)
    (da : ∀ x, natDegree (A x) ≤ m x) (db : ∀ x, natDegree (B x) ≤ m x) :
    ∃ H : X → Poly, PolyAccess s H ∧ (∀ x, natDegree (H x) ≤ 2*d x*m x) ∧
      ∀ x t, signed ((H x).eval t) = signed (homogeneous (d x) (Q x).coeff
        ((A x).eval t) ((B x).eval t)) := by
  let F x t := homogeneous (d x) (Q x).coeff ((A x).eval t) ((B x).eval t)
  have bd (x) : Bounded (2*d x*m x) (F x) :=
    bounded_homogeneous (d x) (Q x).coeff (a:=fun t => (A x).eval t)
      (b:=fun t => (B x).eval t) ⟨A x,da x,fun _ => rfl⟩ ⟨B x,db x,fun _ => rfl⟩
  obtain ⟨a,ha,ea⟩ := ha
  obtain ⟨b,hb,eb⟩ := hb
  obtain ⟨f,hf,ef⟩ := hq
  let v x t := homogeneous (d x) (f x) (atNat (a x) (m x) t) (atNat (b x) (m x) t)
  have grid : IntFamily s v := by
    intro Y u x t ctx ht
    exact homogeneous_space (f:=fun y => f (x y)) (hd.lift x ctx) (hf.lift x ctx)
      (atNat_space (c:=fun y => a (x y)) (ha.lift x ctx) (hm.lift x ctx) ht)
      (atNat_space (c:=fun y => b (x y)) (hb.lift x ctx) (hm.lift x ctx) ht)
  refine interpolate_access (v:=v) (((Short.const s 2).mul hd).mul hm) bd grid ?_
  intro x t
  simp only [v,homogeneous,Int.cast_sum,Int.cast_mul,Int.cast_pow,ef,
    atNat_real (da x) (ea x),atNat_real (db x) (eb x)]

theorem read_unary
    (hq : PolyAccess s Q) (hd : Short s d) (dq : ∀ x, natDegree (Q x) ≤ d x)
    (ha : PolyAccess s A) (hb : PolyAccess s B) (hm : Short s m)
    (da : ∀ x, natDegree (A x) ≤ m x) (db : ∀ x, natDegree (B x) ≤ m x)
    (hp : PolyAccess s P) (hr : Short s r) (dp : ∀ x, natDegree (P x) ≤ r x)
    (nz : ∀ x, P x ≠ 0) (hi : Short s i) :
    ExactInt s (fun x => signed ((Q x).eval
      ((A x).eval (rootAt (r x) (P x).coeff (i x)) /
       (B x).eval (rootAt (r x) (P x).coeff (i x))))) := by
  obtain ⟨H,hH,degree,eq⟩ := lift_unary hq hd ha hb hm da db
  have main := hp.read_root hH hr (((Short.const s 2).mul hd).mul hm) dp degree nz hi
  have den := hp.read_root hb hr hm dp db nz hi
  apply (ExactInt.cond (den.eq_bit (ExactInt.const s 0))
    (hq.sign (Short.const s 0)) main).change
  intro x
  simp only [decide_eq_true_eq,signed_zero]
  split
  · rename_i e
    rw [e,div_zero,value_at_zero]
  · rename_i ne
    rw [eq,homogeneous_sign (dq x) _ ne]

#print axioms read_unary
end
end FiniteDrawing.FiniteZero.Thom.Rational
