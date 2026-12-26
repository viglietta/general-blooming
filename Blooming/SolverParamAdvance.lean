import SolverParamProgress
namespace Bridge.Workspace.Param
open Finset Radix Rewrite
noncomputable section
variable {k n B D E N L M m i u : ℕ} {p e : Powers} {c : Coefs} {T x : ℕ → ℝ}

theorem substitute (h : room k n B E N u) (r : 0 < measure n D N u)
    (deg : Degree k n D E L p e) (sol : Solves k n D L p e c T x) :
    let i := pivot n D N u - 1
    val k n B N T x u =
      ∑ t ∈ range L, (c i t : ℝ) * val k n B N T x (goal k n B D N p e u t) := by
  intro i
  have ne : pivot n D N u ≠ 0 := by intro a; simp [measure,a] at r
  have hp : i < n ∧ D < digits N u i := last_pos _ _ _ (Nat.pos_of_ne_zero ne)
  have split : Polar.mon n x (digits N u) =
      Polar.mon n x (rest D i (digits N u)) * x i ^ (D+1) := by
    unfold Polar.mon
    conv => lhs; rw [rest_add D i _ hp.2]
    simp only [pow_add,prod_mul_distrib]
    congr 1
    rw [prod_eq_single_of_mem i (mem_range.mpr hp.1)]
    · simp [unit,pow_succ]
    · intro j _ hj
      simp [unit,hj]
  rw [val,split,sol i hp.1,mul_sum,mul_sum]
  apply sum_congr rfl
  intro t ht
  have pr := (progress h r deg t (mem_range.mp ht)).2.2.2
  let a := next n B N p u i t
  let b := nextExp D N i (digits N u) (e i t)
  have ha : ∀ j < k, a j ≤ B := fun _ _ => Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos B))
  have hb : ∀ j < n, b j ≤ N := fun j _ => nextExp_le _ _ _ _ _ j
  have tr := (next_weight n D N 0 i (digits N u) (e i t) hp.1 hp.2
    (by simpa using h.2.1) (deg i hp.1 t (mem_range.mp ht)).1).2
  have eq₁ : Polar.mon k T a = Polar.mon k T (params n B N u) * Polar.mon k T (p i t) := by
    unfold Polar.mon
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    exact (congrArg (T j ^ ·) (pr j (mem_range.mp hj))).trans (pow_add _ _ _)
  have eq₂ : Polar.mon n x b =
      Polar.mon n x (rest D i (digits N u)) * Polar.mon n x (e i t) := by
    unfold Polar.mon
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    exact (congrArg (x j ^ ·) (tr j (mem_range.mp hj))).trans (pow_add _ _ _)
  change _ = (c i t : ℝ) * val k n B N T x (loc k n B N a b)
  rw [eval_loc ha hb,eq₁,eq₂]
  ac_rfl

theorem advance (size : rows k n B N ≤ 2^m) (h : room k n B E N u)
    (r : 0 < measure n D N u) (deg : Degree k n D E L p e) (sol : Solves k n D L p e c T x) :
    (val k n B N T x u = ∑ v ∈ range (2^m),
      (step k n B D N L p e c u v : ℝ) * val k n B N T x v) ∧
    ∀ v < 2^m, step k n B D N L p e c u v ≠ 0 →
      room k n B E N v ∧ measure n D N v < measure n D N u := by
  have ne : pivot n D N u ≠ 0 := by intro a; simp [measure,a] at r
  constructor
  · rw [substitute h r deg sol]
    simp only [step,ite_eq_right ne,Int.cast_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro t ht
    have bound := (progress h r deg t (mem_range.mp ht)).1.trans_le size
    simp [ite_mul,bound]
  · intro v _ hv
    by_cases a : ∃ t < L, goal k n B D N p e u t = v
    · obtain ⟨t,ht,rfl⟩ := a
      obtain ⟨_,ok,lt,_⟩ := progress h r deg t ht
      exact ⟨ok,lt⟩
    exfalso
    apply hv
    rw [step,ite_eq_right ne]
    exact sum_eq_zero fun t ht => ite_eq_right (fun z => a ⟨t,mem_range.mp ht,z⟩)

#print axioms advance

end
end Bridge.Workspace.Param
