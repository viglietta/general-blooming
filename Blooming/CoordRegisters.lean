import BitPhysicalFile
import CornerJoin

noncomputable section
namespace FiniteDrawing.Register
open FreeNet.Physical Complexity ConvexUnfolding
open _root_.Bridge.Controller (value)

def ratio (u v z : ℝ) := (v = 0 ∧ z = 0) ∨ (v ≠ 0 ∧ z*v = u)

theorem ratio_iff (u v z : ℝ) : ratio u v z ↔ z = u/v := by
  by_cases h : v = 0
  · simp [ratio,h]
  simp [ratio,h,eq_div_iff h]

def root (u z : ℝ) := (u < 0 ∧ z = 0) ∨ (0 ≤ u ∧ 0 ≤ z ∧ z*z = u)

theorem root_iff (u z : ℝ) : root u z ↔ z = Real.sqrt u := by
  rcases lt_or_ge u 0 with h | h
  · simp [root,h,not_le.mpr h,Real.sqrt_eq_zero_of_nonpos h.le]
  have k := Real.sq_sqrt h
  have g := Real.sqrt_nonneg u
  simp only [root,not_lt.mpr h,false_and,false_or,h,true_and]
  constructor
  · rintro ⟨a,b⟩
    nlinarith
  · rintro rfl
    exact ⟨g,by nlinarith⟩

def step (x y z : ℝ) : Op → Prop
  | (false,false,false) => z = x+y
  | (false,false,true) => z = x-y
  | (false,true,false) => z = x*y
  | (false,true,true) => ratio x y z
  | (true,false,false) => root x z
  | (true,false,true) => z = -x
  | (true,true,false) => z = x^2
  | (true,true,true) => z = x^10

theorem step_iff (x y z : ℝ) (o : Op) : step x y z o ↔ z = applyOp x y o := by
  rcases o with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> simp [step,applyOp,ratio_iff,root_iff]

def Box : Formula → Type
  | .literal .. => ℝ
  | .node _ l r => ℝ × Box l × Box r

def out : (e : Formula) → Box e → ℝ
  | .literal .. => fun x => x
  | .node .. => fun x => x.1

def values : (e : Formula) → Box e
  | .literal s a b => (Formula.literal s a b).eval
  | .node o l r => ((Formula.node o l r).eval,values l,values r)

theorem out_values (e : Formula) : out e (values e) = e.eval := by cases e <;> rfl

def fixed : (e : Formula) → Box e → Prop
  | .literal s a b => fun z =>
    ratio (if s then -(value a:ℝ) else (value a:ℝ)) (value b:ℝ) z
  | .node o l r => fun z =>
    fixed l z.2.1 ∧ fixed r z.2.2 ∧ step (out l z.2.1) (out r z.2.2) z.1 o

theorem fixed_iff (e : Formula) (z : Box e) : fixed e z ↔ z = values e := by
  induction e with
  | literal => exact ratio_iff _ _ _
  | node o l r left right =>
    change ℝ × Box l × Box r at z
    rcases z with ⟨v,a,b⟩
    simp only [fixed,left,right,step_iff]
    change _ ↔ (v,a,b) = (applyOp l.eval r.eval o,values l,values r)
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl,h⟩
      rw [out_values,out_values] at h
      exact ⟨h,rfl,rfl⟩
    · rintro ⟨rfl,rfl,rfl⟩
      exact ⟨rfl,rfl,by rw [out_values,out_values]⟩

def count : Formula → ℕ
  | .literal .. => 1
  | .node _ l r => 1 + count l + count r

theorem linear (e : Formula) : count e ≤ e.code.length := by
  induction e <;> simp only [count,Formula.code,List.length_cons,pairWords_length] <;> omega

#print axioms fixed_iff
#print axioms linear
end FiniteDrawing.Register
