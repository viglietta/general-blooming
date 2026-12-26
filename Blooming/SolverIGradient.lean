import SolverQGradient
import SolverIDegree

namespace FiniteDrawing.FiniteZero
open LeanCanny LeanCanny.ETR LeanCanny.ETR.Codec Signs

namespace IJet
variable {ι : Type} {v : (ι → ℝ) → ℕ → ℝ} {i : ℕ} {p q : Term} {d e m n : ℕ}

def Has (v : (ι → ℝ) → ℕ → ℝ) (i d m : ℕ) (p : Term) : Prop :=
  IDegree d (2^m) (fun z => p.eval (v z)) ∧
  IDegree d (2^m) (fun z => (Diff.term i p).eval (v z))

theorem Has.int (x : ℤ) (h : x.natAbs ≤ 2^m) : Has v i 0 m (.const x) :=
  ⟨(IDegree.const x).raise le_rfl h,(IDegree.const 0).raise le_rfl (Nat.zero_le _)⟩

theorem Has.raise (a : Has v i d m p) (le : d ≤ e) (b : m ≤ n) : Has v i e n p :=
  ⟨a.1.raise le (Nat.pow_le_pow_right (by decide) b),
    a.2.raise le (Nat.pow_le_pow_right (by decide) b)⟩

theorem Has.add (a : Has v i d m p) (b : Has v i d n q) : Has v i d (max m n + 1) (.add p q) := by
  have h : 2^m + 2^n ≤ 2^(max m n + 1) := by
    rw [pow_succ,mul_two]
    exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (le_max_left ..))
      (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  exact ⟨(a.1.add b.1).raise le_rfl h,(a.2.add b.2).raise le_rfl h⟩

theorem Has.mul (a : Has v i d m p) (b : Has v i e n q) : Has v i (d+e) (m+n+1) (.mul p q) := by
  have h : 2^m * 2^n + 2^m * 2^n = 2^(m+n+1) := by rw [pow_succ,pow_add,mul_two]
  exact ⟨(a.1.mul b.1).raise le_rfl (by omega),
    ((a.2.mul b.1).add (a.1.mul b.2)).raise le_rfl h.le⟩

private theorem bits_le (j : ℕ) : j < 2^j.bits.length := by
  induction j using Nat.binaryRec' with
  | zero => simp
  | bit b j hj ih =>
    rw [Nat.bits_append_bit j b hj,List.length_cons,pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

private theorem natural_length (j : ℕ) : 2*j.bits.length ≤ (natural j).size := by
  unfold natural
  generalize j.bits = l
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons,Data.cons_size,List.length_cons]
    cases b <;> simp only [bit,ite_true,Bool.false_eq_true,ite_false,Data.cons_size,Data.size_empty] <;>
      omega

private theorem unary_length (j : ℕ) : (unary j).size = 2*j + 2 := by
  unfold unary
  induction j with
  | zero => exact Data.size_empty
  | succ j ih =>
    rw [List.replicate_succ,Data.cons_size,Data.size_empty,ih]
    omega

theorem int_size (x : ℤ) : x.natAbs ≤ 2^((Term.const x).toData.size/2) := by
  cases x with
  | ofNat j =>
    apply (bits_le j).le.trans
    apply Nat.pow_le_pow_right (by decide)
    have := natural_length j
    simp only [Term.toData,integer,Data.cons_size,Data.size_empty,unary_length]
    omega
  | negSucc j =>
    apply (Nat.succ_le_of_lt (bits_le j)).trans
    apply Nat.pow_le_pow_right (by decide)
    have := natural_length j
    simp only [Term.toData,integer,Data.cons_size,Data.size_empty,unary_length]
    omega

theorem term_degree (h : ∀ j, Has v i 1 0 (.var j)) (p : Term) :
    ∃ d, 1 ≤ d ∧ 18*d ≤ p.toData.size + 10 ∧ Has v i d (p.toData.size/2) p := by
  induction p with
  | const x =>
    refine ⟨1,le_rfl,?_,(Has.int x (int_size x)).raise (by decide) le_rfl⟩
    cases x <;> simp only [Term.toData,integer,Data.cons_size,Data.size_empty,unary_length] <;>
      omega
  | var j =>
    refine ⟨1,le_rfl,?_,(h j).raise le_rfl (Nat.zero_le _)⟩
    simp only [Term.toData,Data.cons_size,Data.size_empty,unary_length]
    omega
  | add p q hp hq =>
    obtain ⟨d,a,b,g⟩ := hp
    obtain ⟨e,c,f,k⟩ := hq
    have both := (g.raise (le_max_left d e) le_rfl).add (k.raise (le_max_right d e) le_rfl)
    refine ⟨max d e,by omega,?_,both.raise le_rfl ?_⟩ <;>
      simp only [Term.toData,Data.cons_size,Data.size_empty,unary_length] <;> omega
  | mul p q hp hq =>
    obtain ⟨d,a,b,g⟩ := hp
    obtain ⟨e,c,f,k⟩ := hq
    refine ⟨d+e,by omega,?_,(g.mul k).raise le_rfl ?_⟩ <;>
      simp only [Term.toData,Data.cons_size,Data.size_empty,unary_length] <;> omega

theorem residual_degree (j : ℕ) (h : ∀ k, Has v i 1 0 (.var k))
    (a : 1 ≤ d) (b : Has v i d m p) :
    Has v i (4*d+2) (4*m+8) (residual p (.var j)) := by
  have neg : Has v i 0 0 (.const (-1)) := Has.int _ (by decide)
  have g := (b.mul (h j)).add (neg.raise (Nat.zero_le _) le_rfl)
  have s := (b.mul b).add (((h j).mul (h j)).raise (by omega) le_rfl)
  exact ((g.mul g).mul s).raise (by omega) (by omega)

theorem equation_degree (j : ℕ) (l : List Term) (h : ∀ k, Has v i 1 0 (.var k))
    {s : ℕ} (bound : weight l + 6*l.length ≤ s) :
    Has v i (4*((s+4)/18)+2) (2*(weight l + 6*l.length)) (equation j l) := by
  induction l generalizing j with
  | nil => exact (Has.int (m:=0) 0 (by decide)).raise (Nat.zero_le _) (Nat.zero_le _)
  | cons p l ih =>
    change p.toData.size + weight l + 6*(l.length+1) ≤ s at bound
    obtain ⟨d,a,b,g⟩ := term_degree h p
    have e := (residual_degree j h a g).raise (show 4*d+2 ≤ 4*((s+4)/18)+2 by omega) le_rfl
    apply (e.add (ih (j+1) (by omega))).raise le_rfl
    change _ ≤ 2*(p.toData.size + weight l + 6*(l.length+1))
    omega
end IJet

namespace Reciprocal
variable (n : ℕ) (f : Formula)

theorem var_integral (i j : ℕ) :
    IJet.Has (fun z => env n f (unpack n f z)) i 1 0 (.var j) := by
  refine ⟨?_,(IDegree.const (if j = i then 1 else 0)).raise (by decide) ?_⟩
  · simp only [Term.eval,env,Formula.extend]
    split
    · exact .coord _
    split
    · exact .coord _
    simpa using (IDegree.const (ι:=Index n f) 0).raise (show 0 ≤ 1 by decide)
      (show Int.natAbs 0 ≤ 1 by decide)
  · split <;> decide

noncomputable def negative (i : Index n f) (z : Index n f → ℝ) :=
  -((derivative n f i).eval (env n f (unpack n f z)))

def weightBound (_n : ℕ) (f : Formula) := 4*f.toData.size

theorem negative_tight (i : Index n f) :
    IDegree (limit f) (2^(2*f.toData.size)) (negative n f i) := by
  have b := (test_cost f).2.1
  have h := (IJet.equation_degree n (tests f) (var_integral n f (slot n f i)) b).2
  have g := (IDegree.const (ι:=Index n f) (-1)).mul h
  have cost : 2^(2*(weight (tests f)+6*(tests f).length)) ≤ 2^(2*f.toData.size) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ b)
  unfold negative derivative
  simpa only [limit,Int.cast_neg,Int.cast_one,neg_one_mul,zero_add] using g.raise le_rfl
      (show Int.natAbs (-1)*2^(2*(weight (tests f)+6*(tests f).length)) ≤ 2^(2*f.toData.size)
        from by simpa using cost)

theorem negative_bound (i : Index n f) :
    IDegree (2*limit f) (2^weightBound n f) (negative n f i) :=
  (negative_tight n f i).raise (by omega)
    (Nat.pow_le_pow_right (by decide) (by unfold weightBound; omega))

#print axioms negative_tight
#print axioms negative_bound
end Reciprocal
end FiniteDrawing.FiniteZero
