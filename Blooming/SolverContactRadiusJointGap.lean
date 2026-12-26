import SolverContactRadiusJointFrame
import SolverContactRadiusBranches

namespace Bridge.Workspace.Triangular.Tensor.Combined
open LeanCanny.ETR FiniteDrawing.FiniteZero Thom Filter Topology
open LocalAxis (axis Live Fits coeff_append coeff_live d trim pad_eq atLevel pinnedCost)
noncomputable section

variable {k n M N m E B R u : ℕ} {cap : N ≤ 2^m}
    {c : Fin n → Polar.Table} {f : Input k n E B R} {z : Fin k → ℝ}

theorem Actual.coefficients (ok : Actual M N c z u) (cap : N ≤ 2^m) (f : Input k n E B R)
    (t : ℝ) (i : Fin n) :
    (frame M cap c f u).P (Menu.append z t) i.val = atLevel M (axis M N (c i) z) t := by
  simp only [frame,coeff_append,pad_eq,(ok i).1,Function.iterate_zero_apply,axis]

theorem Actual.good (ok : Actual M N c z u) (cap : N ≤ 2^m) (f : Input k n E B R)
    (live : ∀ i, Live M N (axis M N (c i) z)) :
    (frame M cap c f u).Good z := by
  intro j hj
  let i : Fin n := ⟨j,hj⟩
  obtain ⟨t,ht⟩ := coeff_live (live i) (Nat.zero_le _)
  refine ⟨t,?_⟩
  change (frame M cap c f u).P (Menu.append z t) i.val (degree n M N u i.val) ≠ 0
  rw [ok.coefficients,(ok i).2]
  simpa only [Function.iterate_zero_apply,Nat.sub_zero] using ht

theorem Actual.roots (ok : Actual M N c z u) (cap : N ≤ 2^m) (f : Input k n E B R)
    {t : ℝ} {y : Fin n → ℝ} (fit : Fits M N (fun i => axis M N (c i) z) t y) :
    (frame M cap c f u).Roots (Menu.append z t) (Formula.extend y) := by
  intro j hj
  let i : Fin n := ⟨j,hj⟩
  change value (degree n M N u i.val)
    ((frame M cap c f u).P (Menu.append z t) i.val) (Formula.extend y j) = 0
  rw [ok.coefficients,(ok i).2,trim,Formula.extend,dite_eq_left hj]
  exact fit i

theorem gap {P h : Term} {le : k ≤ n} {C a : ℝ} (nz : C ≠ 0)
    (eq : ∀ t (y : Fin n → ℝ),
      test n R f.e (f.Q (Menu.append z t)) (Formula.extend y) = C * pinnedCost le P h z t y)
    (live : ∀ i, Live M N (axis M N (c i) z))
    (clear : ¬ (menu M cap c f).Root z a) :
    Extremum.ValueGap (fun t v => ∃ y, Fits M N (fun i => axis M N (c i) z) t y ∧
      pinnedCost le P h z t y = v) a := by
  obtain ⟨u,hu,ok⟩ := actual M N c z
  have away : ¬ (frame M cap c f u).menu.Root z a :=
    fun bad => clear ((Frame.batch_root (f:=frame M cap c f) (r:=count n M N)).mpr ⟨u,hu,bad⟩)
  have sep := Frame.gap (ok.good cap f live) away
  apply sep.scaled (A:=fun _ => C) (p:=1) continuousAt_const nz
  refine Eventually.of_forall fun t v hv => ?_
  obtain ⟨y,fit,rfl⟩ := hv
  exact ⟨C * pinnedCost le P h z t y,⟨Formula.extend y,ok.roots cap f fit,eq t y⟩,
    by rw [pow_one,pow_one]⟩

#print axioms gap
end
end Bridge.Workspace.Triangular.Tensor.Combined
