import SolverAxisStationary
namespace Bridge.Workspace.Param
open LeanCanny.ETR FiniteDrawing.FiniteZero Boundary Complexity
open Emit (ones)
noncomputable section

variable {k n d M N a b : ℕ} {f : Term} {F : (Fin k → ℝ) → (Fin n → ℝ) → ℝ}

def AxisLaw (k n d M N : ℕ) (f : Term) (i : Fin n) (c : Polar.Table) : Prop :=
  ∀ T z, (∀ l < n, z l ^ (2*d+1) =
    (Syntax.rhs k n d f l).eval (concat (k+1) n T z)) →
    Polar.H (k+1) M N c 0 T (z i.val) = 0

def axisRow (N : ℕ) (c : Polar.Table) (M : ℕ) (p : Fin k → ℝ) (v : ℝ) (j : ℕ) :=
  ∑ l ∈ Finset.range (N+1), coeff M c p j l * v^l

theorem axis_zero {c : Polar.Table} {i : Fin n}
    (ok : ∀ p t x y, f.eval (Syntax.env p t x y) = F p x)
    (law : AxisLaw k n d M N f i c) (lead : Leading k M N c a b)
    (p : Fin k → ℝ) (x : Fin n → ℝ)
    (lim : ((0 : ℝ),x) ∈ closure (stationary d (F p))) :
    axisRow N c M p (x i) a = 0 := by
  let φ : ℝ × (Fin n → ℝ) → ℝ × ℝ := fun w => (w.2 i,Boundary.weight d * w.1)
  have cont : Continuous φ :=
    ((continuous_apply _).comp continuous_snd).prodMk (continuous_const.mul continuous_fst)
  let S := φ '' stationary d (F p)
  have mem : (x i,(0 : ℝ)) ∈ closure S := by
    have sub : Set.MapsTo φ (stationary d (F p)) S := Set.mapsTo_image _ _
    simpa only [φ,mul_zero] using sub.closure cont lim
  refine Boundary.leading (axisRow N c M p) ?_ lead.left ?_ ?_ ?_ mem
  · intro j
    unfold axisRow
    exact continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_id.pow _)
  · intro v j above le
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [lead.above p j le l (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) (.inl above),zero_mul]
  · rintro _ ⟨⟨ε,z⟩,st,rfl⟩
    exact mul_pos (Boundary.weight_pos d) st.1
  · rintro _ ⟨⟨ε,z⟩,st,rfl⟩
    let t := (Boundary.weight d * ε)⁻¹
    have eq := law (Syntax.env p t z 0) (Formula.extend z) (stationary_eq ok p st)
    rw [split_H M N c p t _ _ (Syntax.env_low p t z 0) (Syntax.env_multiplier p t z 0),
      Formula.extend,dite_eq_left i.isLt] at eq
    refine Eq.trans ?_ eq
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [axisRow,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

#print axioms axis_zero

end
end Bridge.Workspace.Param
