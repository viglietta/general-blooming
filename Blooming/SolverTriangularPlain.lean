import SolverInterpolate

namespace Bridge.Workspace.Triangular.Symbolic
open FiniteDrawing.FiniteZero Finset Rewrite Grid
noncomputable section

def plain (k M : ℕ) (w : Coefs) (T f : ℕ → ℝ) :=
  ∑ v ∈ range ((M+1)^k), (∑ u ∈ range ((M+1)^k), f u * (kernel k M w v u : ℝ)) *
    ∏ j ∈ range k, T j ^ digits M v j

theorem plain_mono {k M : ℕ} {w : Coefs} (hw : Moments M w) (T : ℕ → ℝ)
    (p : ℕ → ℕ) (h : weight k p ≤ M) :
    plain k M w T (fun u => ∏ j ∈ range k, (digits M u j : ℝ)^p j) =
      (scale M w : ℝ)^k * ∏ j ∈ range k, T j ^ p j := by
  have ht := Radix.pack_lt (M+1) k p (Nat.succ_pos _) (mono_lt k M p h)
  unfold plain
  rw [sum_eq_single_of_mem _ (mem_range.mpr ht)]
  · rw [mono_extract k M w hw p h _ ht,ite_eq_left rfl]
    exact congrArg (_ * ·) (prod_congr rfl fun j hj =>
      congrArg (T j ^ ·) (Radix.get_pack _ _ _ (Nat.succ_pos M) (mono_lt _ _ _ h) j (mem_range.mp hj)))
  · intro v hv ne
    rw [mono_extract k M w hw p h _ (mem_range.mp hv),ite_eq_right ne,zero_mul]

theorem plain_eval {k M : ℕ} {w : Coefs} {f : (Fin k → ℝ) → ℝ} (hf : Degree M f)
    (hw : Moments M w) (T : ℕ → ℝ) :
    plain k M w T (fun u => f (point (Fin.val (n:=k)) M u)) =
      (scale M w : ℝ)^k * f (fun i => T i.val) := by
  let P (a : (Fin k → ℝ) → ℝ) := plain k M w T (fun u => a (point (Fin.val (n:=k)) M u)) =
    (scale M w : ℝ)^k * a (fun i => T i.val)
  have plus (a b) (ha : P a) (hb : P b) : P (fun x => a x + b x) := by
    unfold P plain at *
    simp only [add_mul,sum_add_distrib,mul_add,ha,hb]
  have smul (a) (r : ℝ) (ha : P a) : P (fun x => a x * r) := by
    unfold P plain at *
    rw [← mul_assoc,← ha,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  let v (x : Fin k → ℝ) (j : ℕ) := if u : j < k then x ⟨j,u⟩ else 0
  have mon (p) (h : weight k p ≤ M) :
      P (fun x => 1 * ∏ j ∈ range k, v x j ^ p j) := by
    have eq (U : ℕ → ℝ) : (∏ j ∈ range k, v (fun i => U i.val) j ^ p j) =
        ∏ j ∈ range k, U j ^ p j :=
      prod_congr rfl fun j hj => by simp [v,mem_range.mp hj]
    have e (u) : (∏ j ∈ range k, v (point (Fin.val (n:=k)) M u) j ^ p j) =
        ∏ j ∈ range k, (digits M u j : ℝ) ^ p j := eq (fun j => digits M u j)
    unfold P
    simp only [one_mul,e,eq T]
    exact plain_mono hw T p h
  simpa only [one_mul] using linear_test v (Fin.val (n:=k)) (fun i => i.isLt)
    (fun _ _ => by simp [v]) P plus smul hf (fun _ => 1) mon

#print axioms plain_eval
end
end Bridge.Workspace.Triangular.Symbolic
