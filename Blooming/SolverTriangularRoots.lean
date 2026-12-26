import SolverTriangularLift
import SolverThomSlope

namespace Bridge.Workspace.Triangular.Fixed
open Rewrite Finset FiniteDrawing.FiniteZero
noncomputable section

def coeff (L : ℕ) (e : Powers) (c : Coefs) (x : ℕ → ℝ) (i r : ℕ) :=
  ∑ t ∈ range L, if e i t i = r then (c i t : ℝ) * mon i x (e i t) else 0

structure Root (k H L : ℕ) (e : Powers) (c : Coefs) (x : ℕ → ℝ) : Prop where
  nonzero : ∀ i < k, ∃ r ≤ H, coeff L e c x i r ≠ 0
  zero : ∀ i < k, Thom.value H (coeff L e c x i) (x i) = 0

def guess (H u i : ℕ) := Radix.get H u i + 1

variable {k H L : ℕ} {e : Powers} {c : Coefs} {x : ℕ → ℝ}

theorem actual_degree {p : ℕ → ℝ} {a : ℝ} (nz : ∃ j ≤ H, p j ≠ 0)
    (root : Thom.value H p a = 0) :
    ∃ d, 0 < d ∧ d ≤ H ∧ p d ≠ 0 ∧ Thom.value d p a = 0 := by
  classical
  let S := (range (H+1)).filter (fun i => p i ≠ 0)
  have mem (i) : i ∈ S ↔ i ≤ H ∧ p i ≠ 0 := by simp [S]
  obtain ⟨j,hj,ne⟩ := nz
  obtain ⟨d,hd,top⟩ := exists_max_image S id ⟨j,(mem j).mpr ⟨hj,ne⟩⟩
  obtain ⟨le,live⟩ := (mem d).mp hd
  have trim : Thom.value d p a = 0 := by
    rw [← root,Thom.value,Thom.value]
    apply sum_subset (range_mono (Nat.succ_le_succ le))
    intro i hi out
    have dead : p i = 0 := by
      by_contra h
      exact out (mem_range.mpr (Nat.lt_succ_of_le (top i
        ((mem i).mpr ⟨Nat.le_of_lt_succ (mem_range.mp hi),h⟩))))
    rw [dead,zero_mul]
  refine ⟨d,Nat.pos_of_ne_zero ?_,le,live,trim⟩
  intro eq
  rw [eq] at live trim
  exact live (by simpa [Thom.value] using trim)

theorem solved {d : ℕ → ℕ} (nz : ∀ i < k, coeff L e c x i (d i) ≠ 0)
    (root : ∀ i < k, Thom.value (d i) (coeff L e c x i) (x i) = 0) :
    Solves k L d e c x := by
  refine ⟨nz,?_⟩
  intro i hi
  have eq := root i hi
  rw [Thom.value,sum_range_succ] at eq
  have rest : (∑ j ∈ range (d i), coeff L e c x i j * x i ^ j) = lower L d e c x i := by
    simp only [coeff,sum_mul,ite_mul,zero_mul]
    rw [sum_comm,lower]
    refine sum_congr rfl fun t _ => ?_
    by_cases lt : e i t i < d i <;> simp [lt]
  rw [rest] at eq
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans eq)

theorem Root.guess_exists (h : Root k H L e c x) (pos : 0 < H) :
    ∃ u < H^k, Solves k L (guess H u) e c x := by
  have each (i : ℕ) : ∃ d, i < k → 0 < d ∧ d ≤ H ∧ coeff L e c x i d ≠ 0 ∧
      Thom.value d (coeff L e c x i) (x i) = 0 := by
    by_cases hi : i < k
    · obtain ⟨d,hd⟩ := actual_degree (h.nonzero i hi) (h.zero i hi)
      exact ⟨d,fun _ => hd⟩
    · exact ⟨0,fun a => (hi a).elim⟩
  choose d hd using each
  let digit (i : ℕ) := d i - 1
  have lim (i : ℕ) (hi : i < k) : digit i < H := by
    obtain ⟨lt,le,_⟩ := hd i hi
    unfold digit
    omega
  let u := Radix.pack H k digit
  have eq (i : ℕ) (hi : i < k) : guess H u i = d i := by
    rw [guess,Radix.get_pack _ _ _ pos lim _ hi]
    exact Nat.sub_add_cancel (hd i hi).1
  refine ⟨u,Radix.pack_lt _ _ _ pos lim,solved ?_ ?_⟩
  · intro i hi
    rw [eq i hi]
    exact (hd i hi).2.2.1
  · intro i hi
    rw [eq i hi]
    exact (hd i hi).2.2.2

#print axioms Root.guess_exists
end
end Bridge.Workspace.Triangular.Fixed
