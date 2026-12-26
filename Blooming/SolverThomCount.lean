import SolverThomSigns
import Mathlib.Data.Set.Card

namespace FiniteDrawing.FiniteZero.Thom
open Finset

theorem value_succ (d : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    value (d+1) f x = x * value d (fun i => f (i+1)) x + f 0 := by
  unfold value
  rw [sum_range_succ',mul_sum,pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem divide (d : ℕ) (f : ℕ → ℝ) (a : ℝ) :
    ∃ g : ℕ → ℝ, g d = f (d+1) ∧ ∀ x,
      value (d+1) f x = value (d+1) f a + (x-a) * value d g x := by
  induction d generalizing f with
  | zero =>
    refine ⟨fun _ => f 1,rfl,fun x => ?_⟩
    rw [value_succ,value_succ]
    simp [value]
    ring
  | succ d ih =>
    let tail := fun i => f (i+1)
    obtain ⟨q,top,eq⟩ := ih tail
    let g : ℕ → ℝ := fun i => Nat.casesOn i (value (d+1) tail a) q
    refine ⟨g,top,fun x => ?_⟩
    rw [value_succ (d+1) f x,value_succ (d+1) f a,value_succ d g x]
    change x * value (d+1) tail x + f 0 =
      a * value (d+1) tail a + f 0 + (x-a) * (x * value d q x + value (d+1) tail a)
    rw [eq x]
    ring

theorem root_count {d : ℕ} {f : ℕ → ℝ} (nz : ∃ i ≤ d, f i ≠ 0) :
    {x | value d f x = 0}.Finite ∧ {x | value d f x = 0}.ncard ≤ d := by
  induction d generalizing f with
  | zero =>
    have ne : f 0 ≠ 0 := by simpa using nz
    simp [value,ne]
  | succ d ih =>
    by_cases z : f (d+1) = 0
    · have low : ∃ i ≤ d, f i ≠ 0 := by
        obtain ⟨i,hi,e⟩ := nz
        have le : i ≠ d+1 := fun h => e (h ▸ z)
        exact ⟨i,by omega,e⟩
      have eq : value (d+1) f = value d f := by
        funext x
        rw [value,value,sum_range_succ,z,zero_mul,add_zero]
      rw [eq]
      exact ⟨(ih low).1,Nat.le_succ_of_le (ih low).2⟩
    rcases Set.eq_empty_or_nonempty {x | value (d+1) f x = 0} with empty|⟨a,ha⟩
    · simp [empty]
    obtain ⟨g,top,eq⟩ := divide d f a
    obtain ⟨fin,bd⟩ := ih (f:=g) ⟨d,le_rfl,top ▸ z⟩
    have sub : {x | value (d+1) f x = 0} ⊆ insert a {x | value d g x = 0} := by
      intro x hx
      change value (d+1) f a = 0 at ha
      change value (d+1) f x = 0 at hx
      simpa only [eq x,ha,zero_add,mul_eq_zero,sub_eq_zero,Set.mem_insert_iff,
        Set.mem_ofPred_eq] using hx
    exact ⟨(fin.insert a).subset sub,(Set.ncard_le_ncard sub (fin.insert a)).trans
      ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ bd))⟩

#print axioms divide
#print axioms root_count
end FiniteDrawing.FiniteZero.Thom
