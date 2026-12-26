import SolverTriangularMultiply

namespace Bridge.Workspace.Triangular.Symbolic
open Rewrite Finset
noncomputable section
variable {k n B D N E L m i r : ℕ} {p e : Powers} {c : Coefs} {T x : ℕ → ℝ}

theorem vector_unit (n D : ℕ) (x : ℕ → ℝ) : vector n D x 0 = 1 := by
  simp [vector,pow_pos (Nat.succ_pos D) n,Polar.mon,digits,Radix.get]

theorem row (hi : i < n) (le : D+1 ≤ N) (bound : n*D+1 ≤ N)
    (fit : N*E ≤ B) (size : Param.rows k n B N ≤ 2^m)
    (deg : Param.Degree k n D E L p e) (sol : Param.Solves k n D L p e c T x)
    (u : ℕ) (hu : u < (D+1)^n) :
    x i * Polar.mon n x (digits D u) =
      ∑ v ∈ range ((D+1)^n), matrix k n B D N L m i p e c T u v * Polar.mon n x (digits D v) := by
  have dn : D ≤ N := Nat.le_of_succ_le le
  obtain ⟨lt,h,eq⟩ := init hi le bound fit k u T x
  have ht := lt.trans_le size
  have out : ∀ a < Param.rows k n B D, terminal n D N a < 2^m :=
    fun _ ha => (Param.out_lt dn ha).trans_le size
  have r : Param.measure n D N (addrOf k n B D N i u) ≤ N+1 := by
    unfold Param.measure
    split
    · exact Nat.zero_le _
    exact Nat.succ_le_succ h.2.1
  rw [← eq,Walk.propagate m (Param.step k n B D N L p e c)
    (Param.val k n B N T x) (Param.measure n D N)
    (Param.room k n B E N) (Param.rows k n B D) (terminal n D N)
    (fun a => Param.val k n B N T x (terminal n D N a)) out
    (fun _ _ a b => Param.halt p e c T x L m dn a b)
    (fun _ _ a b => Param.advance size a b deg sol) _ _ ht h r]
  rw [Param.rows,Grid.sum_blocks,sum_comm]
  refine sum_congr rfl fun v hv => ?_
  rw [matrix,ite_eq_left hu,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  have low := mem_range.mp hv
  have within : a*(D+1)^n+v < Param.rows k n B D := by
    apply lt_of_lt_of_le (Nat.add_lt_add_left low _)
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (mem_range.mp ha)
  rw [raw,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt (out _ within),terminal_eval low dn,mul_assoc]

theorem eigen (hi : i < n) (le : D+1 ≤ N) (bound : n*D+1 ≤ N)
    (fit : N*E ≤ B) (size : Param.rows k n B N ≤ 2^m) (pad : (D+1)^n ≤ 2^r)
    (deg : Param.Degree k n D E L p e) (sol : Param.Solves k n D L p e c T x) :
    Eigen r (matrix k n B D N L m i p e c T) (x i) (vector n D x) := by
  intro u _
  by_cases hu : u < (D+1)^n
  · rw [show vector n D x u = Polar.mon n x (digits D u) from ite_eq_left hu,row hi le bound fit size deg sol u hu]
    symm
    refine Eq.trans ?_ (sum_subset (range_mono pad) ?_)
    · exact sum_congr rfl fun v hv => by rw [vector,ite_eq_left (mem_range.mp hv)]
    · intro v _ ne
      rw [vector,ite_eq_right (mt mem_range.mpr ne),mul_zero]
  · simp [matrix,vector,hu]

#print axioms eigen
end
end Bridge.Workspace.Triangular.Symbolic
