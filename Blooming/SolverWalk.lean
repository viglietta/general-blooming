import SolverWalkGate
import SolverCircuit

namespace Bridge.Workspace.Walk

def mul (m : ℕ) (A B : ℕ → ℕ → ℤ) (i j : ℕ) :=
  ∑ t ∈ Finset.range (2^m), A i t * B t j

def pow (m : ℕ) (M : ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0 => fun i j => if i = j then 1 else 0
  | n+1 => mul m (pow m M n) M

theorem mul_assoc (m : ℕ) (A B C : ℕ → ℕ → ℤ) :
    mul m (mul m A B) C = mul m A (mul m B C) := by
  funext i j
  simp only [mul,Finset.sum_mul,Finset.mul_sum,Int.mul_assoc]
  rw [Finset.sum_comm]

theorem pow_one (m : ℕ) (M : ℕ → ℕ → ℤ) (i j : ℕ) (hi : i < 2^m) :
    pow m M 1 i j = M i j := by
  simp [pow,mul,ite_mul,hi]

theorem pow_add (m : ℕ) (M : ℕ → ℕ → ℤ) (a b i j : ℕ) (hj : j < 2^m) :
    pow m M (a+b) i j = mul m (pow m M a) (pow m M b) i j := by
  induction b generalizing j with
  | zero => simp [pow,mul,mul_ite,hj]
  | succ b ih =>
    rw [Nat.add_succ,pow,pow, ← mul_assoc]
    exact Finset.sum_congr rfl fun t ht =>
      congrArg (fun v => v * M t j) (ih t (Finset.mem_range.mp ht))

abbrev value (m : ℕ) (M : ℕ → ℕ → ℤ) :=
  Circuit.eval (base M) (child m false) (child m true) product

theorem eval_splits (m : ℕ) (M : ℕ → ℕ → ℤ) (d i j r t : ℕ) :
    value m M (d+r) ⟨i,j,r,t⟩ =
      ∑ h ∈ Finset.range (2^r), value m M d ⟨i,j,0,t*2^r+h⟩ := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    rw [Nat.add_succ]
    have split : value m M (d+r+1) ⟨i,j,r+1,t⟩ =
        value m M (d+r) ⟨i,j,r,t+t⟩ + value m M (d+r) ⟨i,j,r,t+t+1⟩ := by
      simp [value,Circuit.eval,child,product]
    rw [split,ih,ih,show 2^(r+1) = 2^r+2^r by rw [pow_succ,Nat.mul_two],
      Finset.sum_range_add]
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.add_assoc]

theorem eval_square (m : ℕ) (M : ℕ → ℕ → ℤ) (d i j : ℕ) :
    value m M (d+(m+1)) (start m i j) =
      mul m (fun a b => value m M d (start m a b))
        (fun a b => value m M d (start m a b)) i j := by
  rw [show d+(m+1) = d+1+m by omega, start, eval_splits]
  unfold mul
  apply Finset.sum_congr rfl
  intro t _
  simp [value,Circuit.eval,child,product]

theorem eval_pow (m : ℕ) (M : ℕ → ℕ → ℤ) (k i j : ℕ) (hi : i < 2^m) (hj : j < 2^m) :
    Circuit.eval (base M) (child m false) (child m true) product (k*(m+1)) (start m i j) =
      pow m M (2^k) i j := by
  induction k generalizing i j with
  | zero => simp [Circuit.eval,base,start,pow_one m M i j hi]
  | succ k ih =>
    change value m M (k.succ * (m+1)) (start m i j) = _
    rw [Nat.succ_mul,eval_square,pow_succ,Nat.mul_two,pow_add m M _ _ _ _ hj]
    unfold mul
    apply Finset.sum_congr rfl
    intro t ht
    have h := Finset.mem_range.mp ht
    exact congrArg₂ (· * ·) (ih i t hi h) (ih t j h hj)

section Map
variable {X : Type} (m : X → ℕ) (M : X → ℕ → ℕ → ℤ) (g : X → Gate)
    (child' : Bool → X → X)
    (hm : ∀ b x, m (child' b x) = m x)
    (hM : ∀ b x, M (child' b x) = M x)
    (hg : ∀ b x, g (child' b x) = child (m x) b (g x))
include hm hM hg

theorem eval_map (d : ℕ) (x : X) :
    Circuit.eval (fun y => base (M y) (g y)) (child' false) (child' true)
      (fun y => product (g y)) d x = value (m x) (M x) d (g x) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [Circuit.eval,ih,ih,hm,hm,hM,hM,hg,hg]
    simp only [value,Circuit.eval]

theorem eval_pow_map (x : X) (k i j : ℕ) (hs : g x = start (m x) i j)
    (hi : i < 2^(m x)) (hj : j < 2^(m x)) :
    Circuit.eval (fun y => base (M y) (g y)) (child' false) (child' true)
      (fun y => product (g y)) (k*(m x+1)) x = pow (m x) (M x) (2^k) i j := by
  rw [eval_map m M g child' hm hM hg,hs]
  exact eval_pow _ _ _ _ _ hi hj
end Map

#print axioms eval_pow
#print axioms eval_pow_map
end Bridge.Workspace.Walk
