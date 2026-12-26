import SolverReindexRun

namespace Bridge.Workspace
open Complexity ConvexUnfolding GateInit LeanCanny LeanCanny.ETR
open Emit (ones ones_length)

variable {X : Type} {s : X → Word} {p : X → Term} {v : X → ℕ → Term} {r : X → ℕ → ℕ}

namespace Rename
private theorem unary_size (i : ℕ) : (Codec.unary i).size = 2*i + 2 := by
  unfold Codec.unary
  induction i with
  | zero => exact Data.size_empty
  | succ i ih =>
    rw [List.replicate_succ,Data.cons_size,Data.size_empty,ih]
    omega

private theorem add_size (p q : Term) :
    (Term.add p q).toData.size = p.toData.size + q.toData.size + 8 := by
  simp only [Term.toData,Data.cons_size,Data.size_empty,unary_size]
  omega

private theorem mul_size (p q : Term) :
    (Term.mul p q).toData.size = p.toData.size + q.toData.size + 10 := by
  simp only [Term.toData,Data.cons_size,Data.size_empty,unary_size]
  omega

theorem size (f : ℕ → Term) (a : Term) (b : ℕ)
    (h : ∀ i ≤ a.toData.size, (f i).toData.size ≤ b) :
    (replaceVars f a).toData.size ≤ a.toData.size * (b+1) := by
  induction a with
  | const z => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  | var i =>
    have eq : (Term.var i).toData.size = 2*i + 8 := by
      simp only [Term.toData,Data.cons_size,Data.size_empty,unary_size]
      omega
    apply (h i (by omega)).trans
    exact (Nat.le_succ b).trans (Nat.le_mul_of_pos_left _ (by omega))
  | add a c ih ig | mul a c ih ig =>
    simp only [replaceVars,add_size,mul_size] at h ⊢
    have left := ih (fun i hi => h i (by omega))
    have right := ig (fun i hi => h i (by omega))
    simp only [Nat.add_mul]
    omega

theorem budget (a : Space s (fun x => (p x).toData.toBits)) (b : TermMap s v) :
    ∃ B : ℕ → ℕ, PolynomialBound B ∧ ∀ x, 2*(s x).length + 2*(p x).toData.size +
        (replaceVars (v x) (p x)).toData.size + 4 ≤ B (s x).length := by
  let addr : X × ℕ → Word := fun z => pairWords (s z.1) (ones z.2)
  have pair : Space addr (fun z => pairWords (s z.1) (ones z.2)) := Space.id _
  obtain ⟨c,k,b1⟩ := a.length
  obtain ⟨d,l,b2⟩ := (b Prod.fst pair.fstField pair.sndField).length
  have q := PolynomialBound.power c k
  have two := (PolynomialBound.constant 2).mul PolynomialBound.identity
  have u := (PolynomialBound.power d l).comp ((two.add (PolynomialBound.constant 1)).add q)
  have term := q.mul (u.add (PolynomialBound.constant 1))
  refine ⟨_,((two.add ((PolynomialBound.constant 2).mul q)).add term).add
    (PolynomialBound.constant 4),fun x => ?_⟩
  have cost : (p x).toData.size ≤ powerBound c k (s x).length := by
    simpa only [Data.length_toBits] using b1 x
  have sub (i) (le : i ≤ (p x).toData.size) : (v x i).toData.size ≤
      powerBound d l (2*(s x).length+1+powerBound c k (s x).length) := by
    have bound := b2 (x,i)
    simp only [addr,pairWords_length,ones_length,Data.length_toBits] at bound
    exact bound.trans (powerBound_mono d l (by omega))
  have result := (size (v x) (p x) _ sub).trans (Nat.mul_le_mul_right _ cost)
  omega

end Rename

theorem Space.replaceTerm (a : Space s (fun x => (p x).toData.toBits)) (b : TermMap s v) :
    Space s (fun x => (replaceVars (v x) (p x)).toData.toBits) := by
  obtain ⟨B,hB,lim⟩ := Rename.budget a b
  let initial (x : X) : Rename.State X := (x,[some (p x)],[])
  have boot : Space s (fun x => Rename.code s (initial x)) := by
    apply ((Space.id s).pair ((a.cat (Space.poly (const_poly [true]))).pair
      (Space.poly (const_poly [])))).change
    intro x
    simp only [initial,Rename.code,Rename.tape_cons,Rename.data]
    rfl
  exact repeat_space_boot (Rename.tick_space b) initial _ boot hB
    (fun x => Rename.run s v x _ (p x) (lim x))

theorem Space.renameTerm (a : Space s (fun x => (p x).toData.toBits)) (b : Reindex s r) :
    Space s (fun x => ((p x).rename (r x)).toData.toBits) := by
  have vars : TermMap s (fun x i => Term.var (r x i)) := by
    intro Y u x i ctx hi
    exact (b x ctx hi).variableTerm
  apply (a.replaceTerm (v:=fun x i => Term.var (r x i)) vars).change
  intro x
  rw [replaceVars_rename]

theorem Space.offsetTerm {k : X → ℕ} (a : Space s (fun x => (p x).toData.toBits))
    (hk : Space s (fun x => ones (k x))) :
    Space s (fun x => ((p x).rename (fun i => k x + i)).toData.toBits) := by
  apply a.renameTerm
  intro Y u x i ctx hi
  exact (hk.lift x ctx).unaryAdd hi

theorem Reindex.bounded {k : X → ℕ} (hk : Space s (fun x => ones (k x)))
    (hr : ∀ {Y : Type} {u : Y → Word} (x : Y → X) {i : Y → ℕ},
      Space u (fun y => s (x y)) → Short u i → Short u (fun y => r (x y) (i y)))
    (le : ∀ x i, r x i ≤ k x) : Reindex s r := by
  intro Y u x i ctx hi
  exact Space.onesOfShort (hr x ctx (Short.ofUnary hi)) (hk.lift x ctx) (fun _ => le _ _)

#print axioms Space.replaceTerm
#print axioms Space.renameTerm
#print axioms Space.offsetTerm
#print axioms Reindex.bounded
end Bridge.Workspace
