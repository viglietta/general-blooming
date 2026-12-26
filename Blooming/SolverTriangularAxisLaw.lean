import SolverTriangularAxisMachine
import SolverTriangularSplit
import SolverTriangularBox

namespace Bridge.Workspace.Triangular.LocalAxis
open LeanCanny.ETR FiniteDrawing.FiniteZero Finset
open Boundary
open Param (axisRow AxisLaw stationary_eq split_H)
open Complexity
open Bridge.Emit (ones)
noncomputable section

variable {k n d M N A : ℕ} {f : Term} {F : (Fin k → ℝ) → (Fin n → ℝ) → ℝ}

theorem vanishes {c : Polar.Table} {i : Fin n}
    (ok : ∀ p t x y, f.eval (Syntax.env p t x y) = F p x)
    (law : AxisLaw k n d M N f i c) (bound : A ≤ M)
    (p : Fin k → ℝ) (x : Fin n → ℝ)
    (above : ∀ j ≤ M, A < j → ∀ l ≤ N, Param.coeff M c p j l = 0)
    (lim : ((0 : ℝ),x) ∈ closure (stationary d (F p))) :
    axisRow N c M p (x i) A = 0 := by
  let φ : ℝ × (Fin n → ℝ) → ℝ × ℝ := fun w => (w.2 i,Boundary.weight d * w.1)
  have cont : Continuous φ :=
    ((continuous_apply _).comp continuous_snd).prodMk (continuous_const.mul continuous_fst)
  let S := φ '' stationary d (F p)
  have mem : (x i,(0 : ℝ)) ∈ closure S := by
    have sub : Set.MapsTo φ (stationary d (F p)) S := Set.mapsTo_image _ _
    simpa only [φ,mul_zero] using sub.closure cont lim
  refine Boundary.leading (axisRow N c M p) ?_ bound ?_ ?_ ?_ mem
  · intro j
    unfold axisRow
    exact continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_id.pow _)
  · intro v j lt le
    refine sum_eq_zero fun l hl => ?_
    rw [above j le lt l (Nat.le_of_lt_succ (mem_range.mp hl)),zero_mul]
  · rintro _ ⟨⟨ε,z⟩,st,rfl⟩
    exact mul_pos (Boundary.weight_pos d) st.1
  · rintro _ ⟨⟨ε,z⟩,st,rfl⟩
    let t := (Boundary.weight d * ε)⁻¹
    have eq := law (Syntax.env p t z 0) (Formula.extend z) (stationary_eq ok p st)
    rw [split_H M N c p t _ _ (Syntax.env_low p t z 0) (Syntax.env_multiplier p t z 0),
      Formula.extend,dite_eq_left i.isLt] at eq
    refine Eq.trans ?_ eq
    refine sum_congr rfl fun j _ => ?_
    rw [axisRow,sum_mul]
    exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

def params (z : Fin k → ℝ) (v : ℝ) := BoxCut.join (1+k) z (fun _ : Fin 1 => v)

def rows (M : ℕ) (c : Polar.Table) (A : ℕ) (z : Fin k → ℝ) (b : ℕ) :=
  BoxCut.sectionAt 1 M c A b z

def Live (M N : ℕ) (g : ℕ → ℕ → ℝ) := ∃ b ≤ N, ∃ u ≤ M, g b u ≠ 0

theorem row_value (M A b : ℕ) (c : Polar.Table) (z : Fin k → ℝ) (v : ℝ) :
    Param.coeff M c (params z v) A b = Thom.value M (rows M c A z b) v := by
  rw [params,BoxCut.split_coeff rfl,Extremum.expand,pow_one,Thom.value]
  refine sum_congr rfl fun u hu => ?_
  have h := mem_range.mp hu
  simp [rows,Formula.extend,Rewrite.digits,Radix.get,Nat.mod_eq_of_lt h]

#print axioms row_value
#print axioms vanishes
end
end Bridge.Workspace.Triangular.LocalAxis
