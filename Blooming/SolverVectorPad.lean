import SolverVectorRead
import SolverAxisSample

namespace Bridge.Workspace
open Complexity FiniteDrawing.FiniteZero Thom LeanCanny.ETR
open Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {n : X → ℕ} {v : X → ℝ}
    {z : ∀ x, Fin (n x) → ℝ}

theorem LevelCode.guard {p : X → Prop} [DecidablePred p] {a : Subtype p → ℝ}
    (V : LevelCode s v) (test : Space s (fun x => [decide (p x)]))
    (A : LevelCode (fun y : Subtype p => s y.val) a) :
    Nonempty (LevelCode s (fun x => if h : p x then a ⟨x,h⟩ else v x)) := by
  have f := PolyAccess.cond test (PolyAccess.whenTrue (p:=p) test A.coeff) V.coeff
  have d := Short.cond test (Short.whenTrue (p:=p) test A.degree) V.degree
  have j := Short.cond test (Short.whenTrue (p:=p) test A.slot) V.slot
  refine ⟨⟨_,_,_,f,d,j,?_,?_,?_⟩⟩
  · intro x
    by_cases h : p x
    · simpa [h] using A.nz ⟨x,h⟩
    · simpa [h] using V.nz x
  · intro x
    by_cases h : p x
    · simpa [h] using A.bound ⟨x,h⟩
    · simpa [h] using V.bound x
  · intro x
    by_cases h : p x
    · simpa [h] using A.spec ⟨x,h⟩
    · simpa [h] using V.spec x

namespace VectorRead

def pad {m : ℕ} (a : ℝ) (w : Fin m → ℝ) (i : Fin (m+2)) : ℝ :=
  if h : 2 ≤ i.val then w ⟨i.val-2,by omega⟩ else a

theorem padded (read : VectorRead s z) (V : LevelCode s v) :
    VectorRead (n:=fun x => n x+2) s (fun x => pad (v x) (z x)) := by
  intro Y t x i ctx hi
  let p (y : Y) := 2 ≤ (i y).val
  let idx (y : Subtype p) : Fin (n (x y.val)) :=
    ⟨(i y.val).val-2,by
      have e : 2 ≤ (i y.val).val := y.property
      have l : (i y.val).val < n (x y.val) + 2 := (i y.val).isLt
      omega⟩
  obtain ⟨A⟩ := read (fun y : Subtype p => x y.val) idx (ctx.pull Subtype.val)
    ((hi.sub (Short.const t 2)).pull Subtype.val)
  exact LevelCode.guard (p:=fun y => 2 ≤ (i y).val) (V.lift x ctx)
    ((Short.const t 2).le_bit hi) A

open Boundary.Syntax (env)

theorem pad_eq {m : ℕ} {u : ℕ → ℝ} {a : ℝ} {w : Fin m → ℝ}
    (ok : ∀ i : Fin (m+2), u i.val = pad a w i)
    (outside : ∀ j, m+2 ≤ j → u j = 0) :
    u = env (fun _ : Fin 1 => a) a w 0 := by
  funext i
  by_cases fit : i < m+2
  · have e := ok ⟨i,fit⟩
    change u i = _ at e
    rw [e]
    simp only [pad,env,Formula.extend,Boundary.Syntax.extend]
    split_ifs <;> first | rfl | omega
  · rw [outside i (by omega)]
    simp only [env,Formula.extend,Boundary.Syntax.extend]
    split_ifs <;> first | rfl | omega

#print axioms padded
#print axioms pad_eq
end VectorRead
end
end Bridge.Workspace
