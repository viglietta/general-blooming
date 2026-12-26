import CompileDescent

namespace FiniteDrawing.Compile.Walk
open Complexity ConvexUnfolding Bridge.GateInit Bridge.SourceSpace
open Bridge.Emit (ones ones_length)
open SectionE.RegisteredPairMaps SectionF.RegisteredIteration
open FreeNet.Physical
open Register (count)

def state (f : Formula) (i p : ℕ) := pack f.code (ones i) (ones p)
theorem state_length (f : Formula) (i p : ℕ) :
    (state f i p).length = 2*f.code.length+1+(2*i+1+p) := by
  simp only [state,pack,pairWords_length,ones_length]
theorem node_length (o l r) : (Formula.node o l r).code.length =
    4 + 2*l.code.length+1+r.code.length := by
  simp [Formula.code,pairWords_length]
  omega
theorem raw_state (f i p) : raw (state f i p) = next f.code (ones i) (ones p) := by
  simp only [raw,state,pack,firstWord_pair,secondWord_pair]

theorem unchanged (f i p) (h : raw (state f i p) = state f i p) (k : ℕ) :
    iter step k (state f i p) = state f i p := by
  have e : step (state f i p) = state f i p := by rw [step,h,List.take_length]
  induction k with
  | zero => rfl
  | succ _ ih => rw [iter_succ,e,ih]

theorem start (f p k) : iter step k (state f 0 p) = state f 0 p := by
  apply unchanged
  rw [raw_state,next,ite_eq_left (by rfl)]
  rfl
variable (o : Op) (l r : Formula) (p : ℕ)
local notation "t" => Formula.node o l r
theorem middle (k) : iter step k (state t (1+span l) p) = state t (1+span l) p := by
  apply unchanged
  rw [raw_state,next,mid_ok,ite_eq_left (decide_eq_true rfl)]
  simp only [ite_self]
  rfl
theorem finish (k) :
    iter step k (state t (1+span l+1+span r) p) = state t (1+span l+1+span r) p := by
  apply unchanged
  rw [raw_state,next,last_ok,ite_eq_left (decide_eq_true rfl)]
  simp only [ite_self]
  rfl

theorem ne_ones {a b : ℕ} (h : a ≠ b) : ¬decide (ones a = ones b) = true := by
  intro e
  exact h (by simpa only [ones_length] using congrArg List.length (of_decide_eq_true e))

theorem branch_at (i : ℕ) (a : i ≠ 0) (b : i ≠ 1+span l) (c : i ≠ 1+span l+1+span r) :
    raw (state t i p) = child (t).code (ones i) (ones p) := by
  rw [raw_state,next,mid_ok,last_ok,ite_eq_right (show ¬decide (ones i = []) = true by
    simp [ones,a]),ite_eq_right (ne_ones b),ite_eq_right (ne_ones c)]

theorem go_left (i : ℕ) (h : i < span l) :
    step (state t (1+i) p) = state l i (p+1) := by
  have e : raw (state t (1+i) p) = state l i (p+1) := by
    rw [branch_at o l r p _ (by omega) (by omega) (by omega),child,mid_ok,larger_ok,
      ite_eq_right (by simp; omega),left_ok,Indexed.ones_add,
      show (ones (1+i)).tail = ones i by simp [ones,add_comm,List.replicate_succ]]
    rfl
  rw [step,e]
  apply List.take_of_length_le
  rw [state_length,state_length,node_length]
  omega
theorem go_right (i : ℕ) (h : i < span r) :
    step (state t (1+span l+1+i) p) = state r i (p+1+count l) := by
  have e : raw (state t (1+span l+1+i) p) = state r i (p+1+count l) := by
    have d : ((ones (1+span l+1+i)).drop (ones (1+span l)).length).tail = ones i := by
      rw [ones_length]
      simp only [ones,List.drop_replicate,show 1+span l+1+i-(1+span l) = i+1 by omega,
        List.replicate_succ,List.tail_cons]
    rw [branch_at o l r p _ (by omega) (by omega) (by omega),child,mid_ok,larger_ok,
      ite_eq_left (by simp; omega),right_ok,d,left_ok,Scan.size_ok,Indexed.ones_add,Indexed.ones_add]
    rfl
  rw [step,e]
  apply List.take_of_length_le
  rw [state_length,state_length,node_length]
  have := Register.linear l
  omega

#print axioms go_right
end FiniteDrawing.Compile.Walk
