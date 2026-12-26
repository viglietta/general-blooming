import SolverDegree
import Mathlib.Data.Fintype.Pigeonhole

namespace FiniteDrawing.FiniteZero
namespace Pigeon

theorem count (n m H : ℕ) (lt : m < n) :
    let B := (2*n*H+1)^m
    (2*(n*(B*H))+1)^m < (B+1)^n := by
  let B := (2*n*H+1)^m
  have side : 2*(n*(B*H))+1 ≤ (2*n*H+1)*(B+1) := by
    rw [show (2*n*H+1)*(B+1) = 2*(n*(B*H))+1 + (2*n*H+B) by ring]
    exact Nat.le_add_right _ _
  calc
    _ ≤ ((2*n*H+1)*(B+1))^m := Nat.pow_le_pow_left side _
    _ = B*(B+1)^m := mul_pow _ _ _
    _ < (B+1)^(m+1) := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos (Nat.succ_pos _) _)
    _ ≤ (B+1)^n := Nat.pow_le_pow_right (Nat.succ_pos _) lt

theorem sum_bound {X : Type} [Fintype X] (f : X → ℤ) {L : ℕ}
    (hf : ∀ x, (f x).natAbs ≤ L) : (∑ x, f x).natAbs ≤ Fintype.card X * L := by
  classical
  have bound (s : Finset X) : (∑ x ∈ s, f x).natAbs ≤ s.card * L := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx,Finset.card_insert_of_notMem hx,Nat.succ_mul,add_comm (s.card*L)]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hf x) ih)
  exact bound Finset.univ

def code {A : ℕ} (z : ℤ) (hz : z.natAbs ≤ A) : Fin (2*A+1) :=
  ⟨(z+A).toNat,by omega⟩

theorem code_inj {A : ℕ} {z w : ℤ} {hz : z.natAbs ≤ A} {hw : w.natAbs ≤ A}
    (e : code z hz = code w hw) : z = w := by
  have eq := congrArg Fin.val e
  change (z+A).toNat = (w+A).toNat at eq
  omega

end Pigeon

theorem small_kernel {X Y : Type} [Fintype X] [Fintype Y]
    (v : X → Y → ℤ) {H : ℕ} (hv : ∀ x y, (v x y).natAbs ≤ H)
    (lt : Fintype.card Y < Fintype.card X) :
    ∃ c : X → ℤ, (∃ x, c x ≠ 0) ∧
      (∀ x, (c x).natAbs ≤ (2*Fintype.card X*H+1)^Fintype.card Y) ∧
      ∀ y, (∑ x, c x * v x y) = 0 := by
  classical
  let B := (2*Fintype.card X*H+1)^Fintype.card Y
  let A := Fintype.card X*(B*H)
  let image (u : X → Fin (B+1)) (y : Y) := ∑ x, ((u x).val : ℤ) * v x y
  have size (u : X → Fin (B+1)) (y : Y) : (image u y).natAbs ≤ A := by
    apply Pigeon.sum_bound
    intro x
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul (Nat.le_of_lt_succ (u x).isLt) (hv x y)
  let pack (u : X → Fin (B+1)) (y : Y) := Pigeon.code (image u y) (size u y)
  have fewer : Fintype.card (Y → Fin (2*A+1)) < Fintype.card (X → Fin (B+1)) := by
    simp only [Fintype.card_fun,Fintype.card_fin]
    exact Pigeon.count _ _ H lt
  obtain ⟨u,w,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt pack fewer
  refine ⟨fun x => ((u x).val : ℤ) - (w x).val,?_,?_,fun y => ?_⟩
  · obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
    exact ⟨x,fun z => hx (Fin.ext (Int.ofNat_inj.mp (sub_eq_zero.mp z)))⟩
  · intro x
    change (((u x).val : ℤ) - (w x).val).natAbs ≤ B
    omega
  · simp only [sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Pigeon.code_inj (congrFun e y))

#print axioms small_kernel
end FiniteDrawing.FiniteZero
