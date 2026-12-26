import SolverLevelPair

namespace Bridge.Workspace.LevelCode
open FiniteDrawing.FiniteZero Thom Complexity
noncomputable section

variable {X : Type} {s : X → Word} {a b : X → ℝ}

def difference : Polar.Table := fun j i => (i : ℤ) - (j : ℤ)

theorem difference_value (t y : ℝ) :
    Param.Bivariate 1 1 difference t y = t-y := by
  simp [Param.Bivariate,Extremum.twoValue,value,Finset.sum_range_succ,difference]
  ring

theorem compare (A : LevelCode s a) (B : LevelCode s b) :
    ExactInt s (fun x => signed (a x - b x)) := by
  have acc : Walk.Entries s (fun _ => difference) := by
    intro Y u x j i ctx hj hi
    exact hi.exactInt.sub hj.exactInt
  apply (A.mixed (g:=fun _ => difference) B (Short.const s 1) (Short.const s 1) acc).change
  intro x
  rw [difference_value]

theorem lt (A : LevelCode s a) (B : LevelCode s b) :
    Space s (fun x => [decide (a x < b x)]) := by
  apply (A.compare B).sign.change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,Rational.signed_lt,sub_neg]

theorem eq (A : LevelCode s a) (B : LevelCode s b) :
    Space s (fun x => [decide (a x = b x)]) := by
  apply ((A.compare B).eq_bit (ExactInt.const _ 0)).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,Rational.signed_zero,sub_eq_zero]

#print axioms lt
#print axioms eq
end
end Bridge.Workspace.LevelCode
