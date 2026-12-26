import SolverTestGate

namespace Bridge.Workspace
open Complexity ConvexUnfolding GateInit
open LeanCanny LeanCanny.ETR FiniteDrawing.Signs

namespace TestGate

private theorem leaf_le (f : Formula) : (leaf f).length ≤ (code f).length := by
  cases f <;> simp only [leaf,list,code,Data.length_toBits,Formula.toData,List.map_cons,
    List.map_nil,Data.cons_size,show (Data.l []).size = 2 from Data.size_empty] <;> omega

private theorem left_le (f : Formula) : (code (left f)).length ≤ (code f).length := by
  cases f <;> simp only [code,left,Data.length_toBits,Formula.toData,Data.cons_size] <;> omega

private theorem right_le (f : Formula) : (code (right f)).length ≤ (code f).length := by
  cases f <;> simp only [code,right,Data.length_toBits,Formula.toData,Data.cons_size] <;> omega

abbrev run := Stack.eval leaf left right combine

theorem small (n : ℕ) (f : Formula) : (run n f).length ≤ (code f).length := by
  induction n generalizing f with
  | zero => exact leaf_le f
  | succ n ih =>
    cases f with
    | falsum => exact leaf_le .falsum
    | eqZero p => exact leaf_le (.eqZero p)
    | ltZero p => exact leaf_le (.ltZero p)
    | not f => exact (ih f).trans (left_le (.not f))
    | and f g | or f g =>
      apply (join_small (run n f) (run n g)).trans
      apply (Nat.add_le_add (ih f) (ih g)).trans
      simp only [code,Data.length_toBits,Formula.toData,Data.cons_size]
      omega

theorem correct (n : ℕ) (f : Formula) (le : (code f).length ≤ n) :
    run n f = list (tests f) := by
  induction n generalizing f with
  | zero =>
    have pos := @Data.size_pos f.toData
    rw [code,Data.length_toBits] at le
    omega
  | succ n ih =>
    cases f with
    | falsum | eqZero | ltZero => rfl
    | not f =>
      apply ih f
      simp only [code,Data.length_toBits,Formula.toData,Data.cons_size,show (Data.l []).size = 2 from Data.size_empty] at le ⊢
      omega
    | and f g | or f g =>
      change join (run n f) (run n g) = list (tests f ++ tests g)
      rw [ih f,ih g,join_list] <;>
        simp only [code,Data.length_toBits,Formula.toData,Data.cons_size,show (Data.l []).size = 2 from Data.size_empty] at le ⊢ <;> omega

theorem all_space : Space code (fun f => list (tests f)) := by
  have start := Space.id code
  apply (Stack.space code leaf left right combine leaf_space left_space right_space combine_space
    left_le right_le small id (fun f => (code f).length) start start.unaryLength).change
  exact fun f => correct _ f le_rfl
end TestGate

namespace Space
variable {X : Type} {s : X → Word} {f : X → Formula} {j : X → ℕ}

theorem testList (h : Space s (fun x => (f x).toData.toBits)) :
    Space s (fun x => (Data.l ((tests (f x)).map Term.toData)).toBits) :=
  TestGate.all_space.lift f h

theorem testUnaryLength (h : Space s (fun x => (f x).toData.toBits)) :
    Space s (fun x => Emit.ones (tests (f x)).length) :=
  h.testList.dataUnaryLength.change fun _ => by simp

theorem testLength (h : Space s (fun x => (f x).toData.toBits)) :
    Short s (fun x => (tests (f x)).length) := Short.ofUnary h.testUnaryLength

theorem testAt (h : Space s (fun x => (f x).toData.toBits)) (hj : Short s j) :
    Space s (fun x => (((tests (f x))[j x]?).getD (.const 0)).toData.toBits) := by
  have get := h.testList.childDataAt hj
  apply ((hj.lt_bit h.testLength).cond get (Space.poly (const_poly (Term.const 0).toData.toBits))).change
  intro x
  by_cases e : j x < (tests (f x)).length <;> simp [e]

#print axioms testList
#print axioms testLength
#print axioms testUnaryLength
#print axioms testAt
end Space
end Bridge.Workspace
