import SolverRationalSign
import SolverTestGate

namespace FiniteDrawing.FiniteZero.Thom.Rational
open LeanCanny LeanCanny.ETR Finset Bridge.Workspace Complexity
noncomputable section

open ConvexUnfolding Bridge.GateInit SectionE.RegisteredPairMaps
open scoped Classical

variable {X : Type} {s : X → Word} {z : X → ℕ → ℝ}

structure Reads (s : X → Word) (z : X → ℕ → ℝ) : Prop where
  atTerm : ∀ {Y : Type} {u : Y → Word} (x : Y → X) {t : Y → Term},
    Space u (fun y => s (x y)) → Space u (fun y => (t y).toData.toBits) →
      ExactInt u (fun y => signed ((t y).eval (z (x y))))

theorem signed_zero (a : ℝ) : signed a = 0 ↔ a = 0 := by
  rw [signed_eq]
  split_ifs <;> simp_all
  exact ne_of_lt (by assumption)

theorem signed_lt (a : ℝ) : signed a < 0 ↔ a < 0 := by
  rw [signed_eq]
  split_ifs <;> simp_all

namespace Logic
open Bridge.Workspace.TestGate (code tag left right)

def tape (s : X → Word) (u : X × Formula) : Word := pairWords (s u.1) (code u.2)
def next (f : Formula → Formula) (u : X × Formula) := (u.1,f u.2)
def term : Formula → Term
  | .eqZero p | .ltZero p => p
  | _ => .const 0

def atom (z : X → ℕ → ℝ) (u : X × Formula) : Word :=
  let a := signed ((term u.2).eval (z u.1))
  if tag u.2 = 1 then [decide (a = 0)]
  else if tag u.2 = 2 then [decide (a < 0)] else [false]

def branch (z : X → ℕ → ℝ) (u : X × Formula) (a b : Word) : Word :=
  if tag u.2 < 3 then atom z u
  else if tag u.2 = 3 then [!(a.headD false)]
  else if tag u.2 = 4 then [a.headD false && b.headD false]
  else [a.headD false || b.headD false]

abbrev run (z : X → ℕ → ℝ) :=
  Stack.eval (atom z) (next left) (next right) (branch z)

theorem small (s : X → Word) (z : X → ℕ → ℝ) (n : ℕ) (u : X × Formula) :
    (run z n u).length ≤ (tape s u).length := by
  have len : (run z n u).length = 1 := by
    cases n <;> simp only [run,Stack.eval,branch,atom] <;> split_ifs <;> rfl
  rw [len,tape,pairWords_length]
  omega

theorem correct (z : X → ℕ → ℝ) (x : X) (n : ℕ) (f : Formula) (le : (code f).length ≤ n) :
    run z n (x,f) = [decide (f.Holds (z x))] := by
  have valid (b : Bool) (P : Prop) : [b] = [decide P] ↔ (b = true ↔ P) := by
    simp only [List.cons.injEq,and_true]
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
  induction n generalizing f with
  | zero =>
    have pos := @Data.size_pos f.toData
    rw [TestGate.code,Data.length_toBits] at le
    omega
  | succ n ih =>
    cases f with
    | falsum =>
      change [false] = _
      rw [valid]
      simp [Formula.Holds]
    | eqZero p =>
      change [decide (signed (p.eval (z x)) = 0)] = _
      rw [valid]
      simp [Formula.Holds,signed_zero]
    | ltZero p =>
      change [decide (signed (p.eval (z x)) < 0)] = _
      rw [valid]
      simp [Formula.Holds,signed_lt]
    | not f =>
      have small : (code f).length ≤ n := by
        simp only [TestGate.code,Data.length_toBits,Formula.toData,Data.cons_size,show (Data.l []).size = 2 from Data.size_empty] at le ⊢
        omega
      change [!((run z n (x,f)).headD false)] = _
      rw [ih f small,valid]
      simp [Formula.Holds]
    | and f g | or f g =>
      have a : (code f).length ≤ n := by
        simp only [TestGate.code,Data.length_toBits,Formula.toData,Data.cons_size,show (Data.l []).size = 2 from Data.size_empty] at le ⊢
        omega
      have b : (code g).length ≤ n := by
        simp only [TestGate.code,Data.length_toBits,Formula.toData,Data.cons_size,show (Data.l []).size = 2 from Data.size_empty] at le ⊢
        omega
      first
      | change [(run z n (x,f)).headD false && (run z n (x,g)).headD false] = _
      | change [(run z n (x,f)).headD false || (run z n (x,g)).headD false] = _
      rw [ih f a,ih g b,valid]
      simp [Formula.Holds]

theorem term_space : Space code (fun f => (term f).toData.toBits) := by
  have src : Space code (fun f => f.toData.toBits) := Space.id _
  have zero : Space code (fun _ => (Term.const 0).toData.toBits) := Space.poly (const_poly _)
  have num := TestGate.tag_space
  apply ((num.lt_bit (Short.const code 3)).cond (num.zero_bit.cond zero (src.childData 1)) zero).change
  intro f
  cases f <;> simp [tag,term,Formula.toData]

theorem atom_space (h : Reads s z) : Space (tape s) (atom z) := by
  have src : Space (tape s) (fun u => pairWords (s u.1) (code u.2)) := Space.id _
  have num := TestGate.tag_space.lift Prod.snd src.sndField
  have t := h.atTerm Prod.fst (t:=fun u => term u.2) src.fstField
    (term_space.lift Prod.snd src.sndField)
  have zero := ExactInt.const (tape s) 0
  apply ((num.eq_bit (Short.const _ 1)).cond (t.eq_bit zero)
    ((num.eq_bit (Short.const _ 2)).cond (t.lt_bit zero) (Space.poly (const_poly [false])))).change
  intro u
  simp [atom]

def ctx (s : X → Word) (v : (X × Formula) × Word × Word) :=
  pairWords (tape s v.1) (pairWords v.2.1 v.2.2)

theorem branch_space (h : Reads s z) :
    Space (ctx s) (fun v => branch z v.1 v.2.1 v.2.2) := by
  have src : Space (ctx s) (fun v => pairWords (tape s v.1) (pairWords v.2.1 v.2.2)) := Space.id _
  have root : Space (ctx s) (fun v => pairWords (s v.1.1) (code v.1.2)) := src.fstField
  have a := src.sndField.fstField.map (Bridge.Emit.head_poly polyTime_id)
  have b := src.sndField.sndField.map (Bridge.Emit.head_poly polyTime_id)
  have yes : Space (ctx s) (fun _ => [true]) := Space.poly (const_poly _)
  have no : Space (ctx s) (fun _ => [false]) := Space.poly (const_poly _)
  have num := TestGate.tag_space.lift (fun v : (X × Formula) × Word × Word => v.1.2) root.sndField
  apply ((num.lt_bit (Short.const _ 3)).cond ((atom_space h).lift Prod.fst src.fstField)
    ((num.eq_bit (Short.const _ 3)).cond (a.cond no yes)
      ((num.eq_bit (Short.const _ 4)).cond (a.cond b no) (a.cond yes b)))).change
  intro v
  simp only [branch,decide_eq_true_eq]
  cases v.2.1.headD false <;> rfl

theorem evaluate (h : Reads s z) {f : X → Formula}
    (hf : Space s (fun x => (f x).toData.toBits)) :
    Space s (fun x => [decide ((f x).Holds (z x))]) := by
  have src : Space (tape s) (fun u => pairWords (s u.1) (code u.2)) := Space.id _
  have l : Space (tape s) (tape s ∘ next left) :=
    src.fstField.pair (TestGate.left_space.lift Prod.snd src.sndField)
  have r : Space (tape s) (tape s ∘ next right) :=
    src.fstField.pair (TestGate.right_space.lift Prod.snd src.sndField)
  have bl (u : X × Formula) : (tape s (next left u)).length ≤ (tape s u).length := by
    rcases u with ⟨x,t⟩
    cases t <;> simp only [tape,next,pairWords_length,TestGate.code,left,Data.length_toBits,
      Formula.toData,Data.cons_size] <;> omega
  have br (u : X × Formula) : (tape s (next right u)).length ≤ (tape s u).length := by
    rcases u with ⟨x,t⟩
    cases t <;> simp only [tape,next,pairWords_length,TestGate.code,right,Data.length_toBits,
      Formula.toData,Data.cons_size] <;> omega
  apply (Stack.space (tape s) (atom z) (next left) (next right) (branch z)
    (atom_space h) l r (branch_space h) bl br (small s z)
    (fun x => (x,f x)) (fun x => (code (f x)).length) ((Space.id s).pair hf) hf.unaryLength).change
  exact fun x => correct z x _ _ le_rfl
end Logic

theorem Reads.formula (h : Reads s z) {f : X → Formula}
    (hf : Space s (fun x => (f x).toData.toBits)) :
    Space s (fun x => [decide ((f x).Holds (z x))]) := Logic.evaluate h hf

theorem Reads.lift (h : Reads s z) {Y : Type} {u : Y → Word} (x : Y → X)
    (hx : Space u (fun y => s (x y))) : Reads u (fun y => z (x y)) := by
  constructor
  intro Z v y t hy ht
  exact h.atTerm (x ∘ y) (hx.lift y hy) ht

theorem reads {N : X → ℕ → Poly} {D P : X → Poly} {M d i : X → ℕ}
    (hn : PolyFamily s N) (hd : PolyAccess s D) (hm : Short s M)
    (bn : ∀ x j, natDegree (N x j) ≤ M x) (bd : ∀ x, natDegree (D x) ≤ M x)
    (hp : PolyAccess s P) (hdeg : Short s d) (dp : ∀ x, natDegree (P x) ≤ d x)
    (nz : ∀ x, P x ≠ 0) (hi : Short s i) :
    Reads s (fun x j => (N x j).eval (rootAt (d x) (P x).coeff (i x)) /
      (D x).eval (rootAt (d x) (P x).coeff (i x))) := by
  constructor
  intro Y u x t hx ht
  have L : PolyFamily u (fun y => N (x y)) := by
    intro Z v y j hy hj
    exact hn (x ∘ y) (hx.lift y hy) hj
  exact read_total (N:=fun y => N (x y)) ht L (hd.lift x hx) (hm.lift x hx)
    (fun y => bn (x y)) (fun y => bd (x y)) (hp.lift x hx) (hdeg.lift x hx)
    (fun y => dp (x y)) (fun y => nz (x y)) (hi.lift x hx)

#print axioms Reads.formula
#print axioms reads
end
end FiniteDrawing.FiniteZero.Thom.Rational
