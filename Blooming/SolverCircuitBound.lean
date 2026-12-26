import SolverCircuit
import SolverExactInt
import SolverShortSize

namespace Bridge.Workspace.Circuit
open Complexity
open Emit (ones)

variable {X : Type} (s : X → Word) (base : X → ℤ) (left right : X → X)
    (product : X → Bool)

theorem eval_width {w : ℕ} (hw : 0 < w) (P : ℕ → X → Prop)
    (leaf : ∀ z, P 0 z → (base z).natAbs < 2^w)
    (bl : ∀ n z, P (n+1) z → P n (left z))
    (br : ∀ n z, P (n+1) z → P n (right z))
    (n : ℕ) (z : X) (h : P n z) :
    (eval base left right product n z).natAbs < 2^(w * 2^n) := by
  induction n generalizing z with
  | zero => simpa only [eval,pow_zero,mul_one] using leaf z h
  | succ n ih =>
    have a := ih _ (bl n z h)
    have b := ih _ (br n z h)
    rw [eval,pow_succ,← Nat.mul_assoc,Nat.mul_two]
    split
    · rw [Int.natAbs_mul,pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt a b
    · apply lt_of_le_of_lt (Int.natAbs_add_le _ _)
      have pos := Nat.mul_pos hw (Nat.two_pow_pos n)
      have le : w * 2^n + 1 ≤ w * 2^n + w * 2^n := by omega
      apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) le)
      rw [pow_succ]
      omega

theorem widthWith (hbase : ExactInt s base)
    {Y : Type} {u : Y → Word} (x : Y → X) (depth : Y → ℕ)
    (hd : Space u (fun y => ones (depth y)))
    (P : Y → ℕ → X → Prop) (root : ∀ y, P y (depth y) (x y))
    (bl : ∀ y n z, P y (n+1) z → P y n (left z))
    (br : ∀ y n z, P y (n+1) z → P y n (right z))
    {B : ℕ → ℕ} (p : PolynomialBound B)
    (len : ∀ y n z, P y n z → (s z).length ≤ B (u y).length) :
    ∃ w, Short u w ∧ ∀ y,
      (eval base left right product (depth y) (x y)).natAbs < 2^(w y) := by
  obtain ⟨f,⟨v,hv,ev⟩,bound⟩ := hbase.width
  obtain ⟨c,k,size⟩ := hv.length
  obtain ⟨d,l,dom⟩ := (PolynomialBound.power c k).comp p
  have cap : Short u (fun y => 2^(powerBound d l (u y).length)) :=
    Short.two_pow (Space.poly (Short.unary_power d l))
  refine ⟨_,cap.mul (Short.two_pow hd),fun y => ?_⟩
  refine eval_width base left right product (Nat.two_pow_pos _) (P y) ?_
    (bl y) (br y) _ _ (root y)
  intro z hz
  have le := (size z).trans ((powerBound_mono c k (len y 0 z hz)).trans (dom _))
  apply (bound z).trans_le
  apply Nat.pow_le_pow_right (by decide)
  rw [← ev]
  exact (counter_bound (v z)).le.trans (Nat.pow_le_pow_right (by decide) le)

variable (hbase : ExactInt s base) (hl : Space s (s ∘ left)) (hr : Space s (s ∘ right))
    (hp : Space s (fun x => [product x]))
include hbase hl hr hp

theorem exactIntWith {Y : Type} {u : Y → Word} (x : Y → X) (depth : Y → ℕ)
    (hx : Space u (fun y => s (x y))) (hd : Space u (fun y => ones (depth y)))
    (P : Y → ℕ → X → Prop) (root : ∀ y, P y (depth y) (x y))
    (bl : ∀ y n z, P y (n+1) z → P y n (left z))
    (br : ∀ y n z, P y (n+1) z → P y n (right z))
    {B : ℕ → ℕ} (p : PolynomialBound B)
    (len : ∀ y n z, P y n z → (s z).length ≤ B (u y).length) :
    ExactInt u (fun y => eval base left right product (depth y) (x y)) :=
  ⟨residuesWith s base left right product hbase.query hl hr hp x depth hx hd P root bl br p len,
    widthWith s base left right product hbase x depth hd P root bl br p len⟩

theorem exactInt (bl : ∀ x, (s (left x)).length ≤ (s x).length)
    (br : ∀ x, (s (right x)).length ≤ (s x).length)
    {Y : Type} {u : Y → Word} (x : Y → X) (depth : Y → ℕ)
    (hx : Space u (fun y => s (x y))) (hd : Space u (fun y => ones (depth y))) :
    ExactInt u (fun y => eval base left right product (depth y) (x y)) := by
  obtain ⟨c,k,bound⟩ := hx.length
  exact exactIntWith s base left right product hbase hl hr hp x depth hx hd
    (fun y _ z => (s z).length ≤ (s (x y)).length) (fun _ => le_rfl)
    (fun _ _ z h => (bl z).trans h) (fun _ _ z h => (br z).trans h)
    (PolynomialBound.power c k) (fun y _ _ h => h.trans (bound y))

#print axioms eval_width
#print axioms widthWith
#print axioms exactIntWith
#print axioms exactInt
end Bridge.Workspace.Circuit
