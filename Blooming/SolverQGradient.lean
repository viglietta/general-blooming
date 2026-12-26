import SolverGradient
import SolverQDegree

namespace FiniteDrawing.FiniteZero
open LeanCanny LeanCanny.ETR LeanCanny.ETR.Codec Signs

variable {ι : Type}

theorem QDegree.int (a : ℤ) : QDegree (ι:=ι) 0 (fun _ => (a : ℝ)) := by
  simpa using QDegree.const (ι:=ι) (a : ℚ)

namespace Jet
variable {v : (ι → ℝ) → ℕ → ℝ} {i : ℕ} {p q : Term} {d e : ℕ}

def Has (v : (ι → ℝ) → ℕ → ℝ) (i d : ℕ) (p : Term) : Prop :=
  QDegree d (fun z => p.eval (v z)) ∧ QDegree d (fun z => (Diff.term i p).eval (v z))

theorem Has.int (x : ℤ) : Has v i 0 (.const x) :=
  ⟨.int x,.int 0⟩

theorem Has.raise (h : Has v i d p) (le : d ≤ e) : Has v i e p :=
  ⟨h.1.raise le,h.2.raise le⟩

theorem Has.add (a : Has v i d p) (b : Has v i d q) : Has v i d (.add p q) :=
  ⟨a.1.add b.1,a.2.add b.2⟩

theorem Has.mul (a : Has v i d p) (b : Has v i e q) : Has v i (d+e) (.mul p q) :=
  ⟨a.1.mul b.1,(a.2.mul b.1).add (a.1.mul b.2)⟩

private theorem unary_length (j : ℕ) : (unary j).size = 2*j + 2 := by
  unfold unary
  induction j with
  | zero => exact Data.size_empty
  | succ j ih =>
    rw [List.replicate_succ,Data.cons_size,Data.size_empty,ih]
    omega

theorem term_degree (h : ∀ j, Has v i 1 (.var j)) (p : Term) :
    ∃ d, 1 ≤ d ∧ 18*d ≤ p.toData.size + 10 ∧ Has v i d p := by
  induction p with
  | const x =>
    refine ⟨1,le_rfl,?_,(Has.int x).raise (by decide)⟩
    cases x <;> simp only [Term.toData,integer,Data.cons_size,Data.size_empty,unary_length] <;>
      omega
  | var j =>
    refine ⟨1,le_rfl,?_,h j⟩
    simp only [Term.toData,Data.cons_size,Data.size_empty,unary_length]
    omega
  | add p q hp hq =>
    obtain ⟨d,a,b,g⟩ := hp
    obtain ⟨e,c,f,k⟩ := hq
    refine ⟨max d e,by omega,?_,(g.raise (le_max_left ..)).add (k.raise (le_max_right ..))⟩
    simp only [Term.toData,Data.cons_size,Data.size_empty,unary_length]
    omega
  | mul p q hp hq =>
    obtain ⟨d,a,b,g⟩ := hp
    obtain ⟨e,c,f,k⟩ := hq
    refine ⟨d+e,by omega,?_,g.mul k⟩
    simp only [Term.toData,Data.cons_size,Data.size_empty,unary_length]
    omega

theorem residual_degree {p : Term} {d : ℕ} (n : ℕ) (h : ∀ j, Has v i 1 (.var j))
    (a : 1 ≤ d) (b : Has v i d p) :
    Has v i (4*d+2) (residual p (.var n)) := by
  have g := (b.mul (h n)).add ((Has.int (-1)).raise (Nat.zero_le _))
  have s := (b.mul b).add (((h n).mul (h n)).raise (by omega))
  exact ((g.mul g).mul s).raise (by omega)

theorem equation_degree (n : ℕ) (l : List Term)
    (h : ∀ j, Has v i 1 (.var j)) {s : ℕ} (bound : weight l + 6*l.length ≤ s) :
    Has v i (4*((s+4)/18)+2) (equation n l) := by
  induction l generalizing n with
  | nil => exact (Has.int 0).raise (Nat.zero_le _)
  | cons p l ih =>
    change p.toData.size + weight l + 6*(l.length+1) ≤ s at bound
    obtain ⟨d,a,b,g⟩ := term_degree h p
    exact ((residual_degree n h a g).raise (by omega)).add (ih (n+1) (by omega))

end Jet

namespace Reciprocal
variable (n : ℕ) (f : Formula)

theorem var_jet (i j : ℕ) :
    Jet.Has (fun z => env n f (unpack n f z)) i 1 (.var j) := by
  refine ⟨?_,(QDegree.int (if j = i then 1 else 0)).raise (by decide)⟩
  simp only [Term.eval,env,Formula.extend]
  split
  · exact .coord _
  split
  · exact .coord _
  simpa using (QDegree.const (ι:=Index n f) 0).raise (show 0 ≤ 1 by decide)

theorem right_rational (i : Index n f) : QDegree (2*limit f) (rightSide n f i) := by
  have h := (Jet.equation_degree n (tests f) (var_jet n f (slot n f i)) (test_cost f).2.1).2
  have k := QDegree.const (ι:=Index n f) (-(((2*limit f+2 : ℕ) : ℚ)⁻¹))
  unfold rightSide derivative
  simp only [Rat.cast_neg,Rat.cast_inv,Rat.cast_natCast] at k
  apply (k.mul h).raise
  unfold limit
  omega

#print axioms right_rational
end Reciprocal
end FiniteDrawing.FiniteZero
