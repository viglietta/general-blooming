import CoordRegisters

namespace FiniteDrawing.Budget
open FreeNet.Physical Complexity ConvexUnfolding Binary
open _root_.Bridge.Controller (value value_bound)

def payload : Formula → ℕ
  | .literal _ a b => a.length + b.length
  | .node _ l r => payload l + payload r

theorem literal_bound (s : Bool) (a b : Word) :
    value a < 2 ^ payload (.literal s a b) ∧ value b < 2 ^ payload (.literal s a b) := by
  simp only [payload]
  exact ⟨(value_bound a).trans_le (Nat.pow_le_pow_right (by decide) (by omega)),
    (value_bound b).trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem formula (e : Formula) :
    Register.count e + payload e ≤ e.code.length := by
  induction e <;> simp only [Register.count,payload,Formula.code,List.length_cons,
    pairWords_length] <;> omega

def vector (f : Formula → ℕ) (v : Vec) := f v.1 + f v.2.1 + f v.2.2
def sample (f : Formula → ℕ) (p : Sample) := vector f p.1 + vector f p.2
def rowSum (f : Formula → ℕ) (l : List Sample) := (l.map (sample f)).sum
def total (f : Formula → ℕ) (x : File) := (x.map (rowSum f)).sum
def slots (x : File) := (x.map List.length).sum

theorem vector_bound (v : Vec) :
    vector Register.count v + vector payload v + 2 ≤ (encodeVec v).length := by
  have a := formula v.1
  have b := formula v.2.1
  have c := formula v.2.2
  simp only [vector,encodeVec,pairWords_length]
  omega

theorem sample_bound (p : Sample) :
    3 + sample Register.count p + sample payload p ≤ (encodeSample p).length := by
  have a := vector_bound p.1
  have b := vector_bound p.2
  simp only [sample,encodeSample,pairWords_length]
  omega

theorem row_bound (l : List Sample) :
    3 * l.length + rowSum Register.count l + rowSum payload l ≤ (pack encodeSample l).length := by
  induction l with
  | nil => simp [rowSum]
  | cons p l ih =>
    have h := sample_bound p
    change _ ≤ (pairWords (encodeSample p) (pack encodeSample l)).length
    simp only [rowSum,List.map_cons,List.sum_cons,List.length_cons,pairWords_length] at ih ⊢
    omega

theorem file_bound (x : File) :
    x.length + 3 * slots x + total Register.count x + total payload x ≤ (code x).length := by
  induction x with
  | nil => simp [slots,total]
  | cons l x ih =>
    have h := row_bound l
    change _ ≤ (pairWords (pack encodeSample l) (code x)).length
    simp only [slots,total,List.map_cons,List.sum_cons,List.length_cons,pairWords_length] at ih ⊢
    omega

theorem dimension_bound (x : File) :
    3 * slots x + total Register.count x ≤ (code x).length := by
  have h := file_bound x
  omega

#print axioms file_bound
#print axioms dimension_bound
end FiniteDrawing.Budget
