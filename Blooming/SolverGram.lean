import SolverWalk

namespace Bridge.Workspace.Walk
open Finset

def act (m : ℕ) (A : ℕ → ℕ → ℤ) (v : ℕ → ℤ) (i : ℕ) :=
  ∑ j ∈ range (2^m), A i j * v j

def gram (rows : ℕ) (A : ℕ → ℕ → ℤ) (i j : ℕ) :=
  ∑ t ∈ range rows, A t i * A t j

theorem act_mul (m : ℕ) (A B : ℕ → ℕ → ℤ) (v : ℕ → ℤ) (i : ℕ) :
    act m (mul m A B) v i = act m A (act m B v) i := by
  simp only [act,mul,sum_mul,mul_sum,Int.mul_assoc]
  rw [sum_comm]

theorem act_zero (m : ℕ) (A : ℕ → ℕ → ℤ) (v : ℕ → ℤ)
    (h : ∀ i < 2^m, v i = 0) (i : ℕ) : act m A v i = 0 :=
  sum_eq_zero fun j hj => by rw [h j (mem_range.mp hj),mul_zero]

theorem act_gram (m rows : ℕ) (A : ℕ → ℕ → ℤ) (v : ℕ → ℤ) (i : ℕ) :
    act m (gram rows A) v i = ∑ t ∈ range rows, A t i * act m A v t := by
  simp only [act,gram,sum_mul,mul_sum,Int.mul_assoc]
  rw [sum_comm]

theorem gram_pair (m rows : ℕ) (A : ℕ → ℕ → ℤ) (v w : ℕ → ℤ) :
    ∑ i ∈ range (2^m), v i * act m (gram rows A) w i =
      ∑ t ∈ range rows, act m A v t * act m A w t := by
  simp only [act_gram,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [show act m A v t = ∑ i ∈ range (2^m), A t i * v i from rfl,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem gram_kernel (m rows : ℕ) (A : ℕ → ℕ → ℤ) (v : ℕ → ℤ) :
    (∀ i < 2^m, act m (gram rows A) v i = 0) ↔ ∀ i < rows, act m A v i = 0 := by
  constructor
  · intro h t ht
    have e : ∑ t ∈ range rows, act m A v t * act m A v t = 0 := by
      rw [← gram_pair]
      exact sum_eq_zero fun i hi => by rw [h i (mem_range.mp hi),mul_zero]
    exact (sum_mul_self_eq_zero_iff _ _).mp e t (mem_range.mpr ht)
  · intro h i _
    rw [act_gram]
    exact sum_eq_zero fun t ht => by rw [h t (mem_range.mp ht),mul_zero]

theorem gram_power (m rows : ℕ) (A : ℕ → ℕ → ℤ) (v : ℕ → ℤ) (k : ℕ)
    (h : ∀ i < 2^m, act m (pow m (gram rows A) k) v i = 0) :
    ∀ i < rows, act m A v i = 0 := by
  induction k generalizing v with
  | zero =>
    have z (i : ℕ) (hi : i < 2^m) : v i = 0 := by
      simpa [act,pow,ite_mul,hi] using h i hi
    exact fun i _ => act_zero m A v z i
  | succ k ih =>
    have kill : ∀ t < rows, act m A (act m (gram rows A) v) t = 0 := by
      apply ih
      intro i hi
      rw [← act_mul]
      exact h i hi
    apply (gram_kernel m rows A v).mp
    have e : ∑ i ∈ range (2^m), act m (gram rows A) v i * act m (gram rows A) v i = 0 := by
      rw [gram_pair m rows A (act m (gram rows A) v) v]
      exact sum_eq_zero fun t ht => by rw [kill t (mem_range.mp ht),zero_mul]
    exact fun i hi => (sum_mul_self_eq_zero_iff _ _).mp e i (mem_range.mpr hi)

theorem gram_power_iff (m rows : ℕ) (A : ℕ → ℕ → ℤ) (v : ℕ → ℤ) (k : ℕ) :
    (∀ i < 2^m, act m (pow m (gram rows A) (k+1)) v i = 0) ↔
      ∀ i < rows, act m A v i = 0 := by
  refine ⟨gram_power m rows A v _,fun h i _ => ?_⟩
  rw [pow,act_mul]
  exact act_zero _ _ _ ((gram_kernel m rows A v).mpr h) i

#print axioms gram_kernel
#print axioms gram_power
#print axioms gram_power_iff
end Bridge.Workspace.Walk
