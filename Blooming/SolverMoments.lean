import SolverDependence

namespace Bridge.Workspace.Grid
open Complexity Finset

theorem vanish (n : ℕ) (a : ℕ → ℤ)
    (h : ∀ p < n, (∑ u ∈ range n, (u : ℤ)^p * a u) = 0) :
    ∀ u < n, a u = 0 := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    let b (u : ℕ) := ((u : ℤ) - n) * a u
    have zero (p : ℕ) (hp : p < n) : (∑ u ∈ range n, (u : ℤ)^p * b u) = 0 := by
      calc
        _ = ∑ u ∈ range (n+1), (u : ℤ)^p * b u := by simp [sum_range_succ,b]
        _ = ∑ u ∈ range (n+1), ((u : ℤ)^(p+1) * a u - (n : ℤ) * ((u : ℤ)^p * a u)) := by
          apply sum_congr rfl
          intro u _
          unfold b
          ring
        _ = 0 := by
          rw [sum_sub_distrib,← mul_sum,h (p+1) (by omega),h p (by omega),mul_zero,sub_zero]
    have low (u : ℕ) (hu : u < n) : a u = 0 := by
      have eq : ((u : ℤ) - n) * a u = 0 := ih b zero u hu
      exact (mul_eq_zero.mp eq).resolve_left (by omega)
    intro u hu
    by_cases lt : u < n
    · exact low u lt
    have eq := h 0 (Nat.succ_pos n)
    have first : (∑ j ∈ range n, a j) = 0 := sum_eq_zero fun j hj => low j (mem_range.mp hj)
    rw [show u = n by omega]
    simpa [sum_range_succ,first] using eq

def system (D r p u : ℕ) : ℤ := if u < D+1 then (u : ℤ)^p else if r = p then -1 else 0

theorem null_spec (D r : ℕ) (a : ℕ → ℤ) (ne : ∃ j < D+2, a j ≠ 0)
    (h : ∀ p < D+1, (∑ u ∈ range (D+2), system D r p u * a u) = 0) :
    a (D+1) ≠ 0 ∧ ∀ p ≤ D, (∑ u ∈ range (D+1), (u : ℤ)^p * a u) =
      if p = r then a (D+1) else 0 := by
  have moment (p : ℕ) (hp : p ≤ D) : (∑ u ∈ range (D+1), (u : ℤ)^p * a u) =
      if p = r then a (D+1) else 0 := by
    have eq := h p (Nat.lt_succ_of_le hp)
    have low : (∑ u ∈ range (D+1), system D r p u * a u) =
        ∑ u ∈ range (D+1), (u : ℤ)^p * a u := by
      exact sum_congr rfl fun u hu => by simp [system,mem_range.mp hu]
    rw [sum_range_succ,low] at eq
    by_cases e : p = r
    · simp [system,e] at eq ⊢
      omega
    · simpa [system,e,Ne.symm e] using eq
  refine ⟨?_,moment⟩
  intro end_zero
  have low := vanish (D+1) a (fun p hp => by rw [moment p (by omega),end_zero]; simp)
  obtain ⟨j,hj,nz⟩ := ne
  by_cases lt : j < D+1
  · exact nz (low j lt)
  exact nz (by rw [show j = D+1 by omega,end_zero])

variable {X : Type} {s : X → Word} {D r : X → ℕ}

theorem entries (hd : Short s D) (hr : Short s r) :
    Walk.Entries s (fun x => system (D x) (r x)) := by
  intro Y u x p j ctx hp hj
  have test := (hr.lift x ctx).eq_bit hp
  have tail := ExactInt.cond test (ExactInt.const u (-1)) (ExactInt.const u 0)
  apply (ExactInt.cond (hj.lt_bit (hd.lift x ctx).succ) (hj.exactInt.pow hp) tail).change
  intro y
  simp [system]

theorem weights (hd : Short s D) (hr : Short s r) :
    ∃ a : X → ℕ → ℤ, IntFamily s a ∧ ∀ x,
      a x (D x + 1) ≠ 0 ∧ ∀ p ≤ D x,
        (∑ u ∈ range (D x + 1), (u : ℤ)^p * a x u) = if p = r x then a x (D x + 1) else 0 := by
  have mat : Walk.Entries s (fun x => system (D x) (r x)) := entries hd hr
  obtain ⟨a,h,eq⟩ := mat.dependence hd.succ hd.succ.succ (fun _ => Nat.lt_succ_self _)
  exact ⟨a,h,fun x => null_spec _ _ _ (eq x).1 (eq x).2⟩

#print axioms vanish
#print axioms null_spec
#print axioms weights
end Bridge.Workspace.Grid
