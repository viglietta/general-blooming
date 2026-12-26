import SolverShellShiftBox
import BitGridHeight

noncomputable section
namespace FiniteDrawing.FiniteZero.Minimum
open FreeNet.BitGrid
open scoped Classical
set_option maxHeartbeats 550000

def RationalCost {ι : Type} (d m : ℕ) (F : (ι → ℝ) → ℝ) : Prop :=
  ∃ q : ℤ, 0 < q ∧ q.natAbs ≤ 2^m ∧
    IDegree d (2^m) (fun x => (q:ℝ)*F x)

namespace RationalCost
variable {ι : Type} {d e m n : ℕ} {F G : (ι → ℝ) → ℝ}

theorem const {a : ℝ} (h : Height m a) : RationalCost (ι:=ι) 0 m (fun _ => a) := by
  obtain ⟨p,q,hq,hp,l,w⟩ := h.positive
  have b : p.natAbs ≤ 2^m := by
    rw [← Int.natCast_natAbs] at hp
    exact_mod_cast hp
  refine ⟨q,hq,?_,?_⟩
  · have : |q| ≤ 2^m := (abs_of_pos hq).trans_le l
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  · simp only [w]
    exact (IDegree.const p).raise le_rfl b

theorem coord (i : ι) : RationalCost 1 0 (fun x => x i) := by
  refine ⟨1,by decide,by decide,?_⟩
  simp only [Int.cast_one,one_mul,pow_zero]
  exact IDegree.coord i

theorem mono (f : RationalCost d m F) (u : d ≤ e) (v : m ≤ n) : RationalCost e n F := by
  obtain ⟨q,hq,p,g⟩ := f
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) v
  exact ⟨q,hq,p.trans a,g.raise u a⟩

theorem negative (f : RationalCost d m F) : RationalCost d m (fun x => -F x) := by
  obtain ⟨q,hq,p,g⟩ := f
  refine ⟨q,hq,p,?_⟩
  simp only [mul_neg]
  exact neg g

theorem mul (f : RationalCost d m F) (g : RationalCost e n G) :
    RationalCost (d+e) (m+n) (fun x => F x * G x) := by
  obtain ⟨p,hp,h,f⟩ := f
  obtain ⟨q,hq,k,g⟩ := g
  refine ⟨p*q,mul_pos hp hq,?_,?_⟩
  · rw [Int.natAbs_mul,Nat.pow_add]
    exact Nat.mul_le_mul h k
  · have z : (fun x => ((p*q:ℤ):ℝ)*(F x * G x)) =
        (fun x => (p:ℝ)*F x * ((q:ℝ)*G x)) := by
      funext x
      push_cast
      ring
    rw [z,Nat.pow_add]
    exact f.mul g

theorem add (f : RationalCost d m F) (g : RationalCost d n G) :
    RationalCost d (m+n+1) (fun x => F x + G x) := by
  obtain ⟨p,hp,h,f⟩ := f
  obtain ⟨q,hq,k,g⟩ := g
  refine ⟨p*q,mul_pos hp hq,?_,?_⟩
  · rw [Int.natAbs_mul,Nat.pow_succ 2 (m+n),Nat.pow_add 2 m n]
    exact (Nat.mul_le_mul h k).trans (Nat.le_mul_of_pos_right _ (by decide))
  have z : (fun x => ((p*q:ℤ):ℝ)*(F x + G x)) =
      (fun x => (p:ℝ)*F x * (q:ℝ) + (q:ℝ)*G x * (p:ℝ)) := by
    funext x
    push_cast
    ring
  rw [z]
  have u := f.mul ((IDegree.const q).raise le_rfl k)
  have v := g.mul ((IDegree.const p).raise le_rfl h)
  exact (u.add v).raise le_rfl (by
    rw [Nat.pow_succ 2 (m+n),Nat.pow_add 2 m n,mul_two,Nat.mul_comm (2^n) (2^m)])

theorem sub (f : RationalCost d m F) (g : RationalCost d n G) :
    RationalCost d (m+n+1) (fun x => F x - G x) := by
  simp only [sub_eq_add_neg]
  exact f.add g.negative

theorem pow (f : RationalCost d m F) (k : ℕ) :
    RationalCost (d*k) (m*k) (fun x => F x ^ k) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,pow_zero]
    exact const Height.one
  | succ k ih =>
    simp only [Nat.mul_succ,pow_succ]
    exact ih.mul f

theorem sum {J : Type} (s : Finset J) {f : J → (ι → ℝ) → ℝ}
    (a : ∀ j, RationalCost d m (f j)) :
    RationalCost d ((m+1)*s.card) (fun x => ∑ j ∈ s, f j x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (const Height.zero).mono (Nat.zero_le _) (Nat.zero_le _)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj,Finset.card_insert_of_notMem hj,Nat.mul_succ]
    exact ((a j).add ih).mono le_rfl (by omega)

def exponent (n d m b : ℕ) := box_bits n d m b + m

theorem lower [Fintype ι] (f : RationalCost d m F) (nn : ∀ z, 0 ≤ F z) (b : ℕ)
    (positive : ∀ z, penalty 0 z ≤ (2:ℝ)^b → 0 < F z)
    (x : ι → ℝ) (p : penalty 0 x ≤ (2:ℝ)^b) :
    1/(2:ℝ)^exponent (Fintype.card ι) d m b ≤ F x := by
  obtain ⟨q,hq,h,g⟩ := f
  have v : (0:ℝ) < q := by exact_mod_cast hq
  have w : (q:ℝ) ≤ (2:ℝ)^m := by
    have t : |q| ≤ 2^m := by rw [← Int.natCast_natAbs]; exact_mod_cast h
    rw [abs_of_pos hq] at t
    exact_mod_cast t
  have a := box_lower g (fun z => mul_nonneg v.le (nn z)) b
    (fun z hz => mul_pos v (positive z hz)) x p
  rw [exponent,pow_add,← div_div,div_le_iff₀ (by positivity)]
  exact a.trans ((mul_le_mul_of_nonneg_right w (nn x)).trans_eq (mul_comm _ _))

#print axioms add
#print axioms mul
#print axioms lower
end RationalCost
end FiniteDrawing.FiniteZero.Minimum
