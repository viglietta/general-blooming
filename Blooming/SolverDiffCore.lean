import SolverTermGate
import CompileNodes

namespace Bridge.Workspace.ReadTerm.Compiler
open Complexity ConvexUnfolding GateInit LeanCanny LeanCanny.ETR
open FiniteDrawing.FiniteZero
open FiniteDrawing.Compile.Serial (two two_eq)
open Emit (ones)

def bits (p : Term) : Word := p.toData.toBits

def leaf (i : ℕ) (p : Term) : Word :=
  if decide (tag p = 1) then
    if decide (index p = i) then bits (.const 1) else bits (.const 0)
  else bits (.const 0)

def join (i : ℕ) (p : Term) (a b : Word) : Word :=
  if decide (tag p = 2) then two 2 a b
  else if decide (tag p = 3) then
    two 2 (two 3 a (bits (arg true p))) (two 3 (bits (arg false p)) b)
  else leaf i p

theorem leaf_ok (i : ℕ) (p : Term) (h : Ready p 0) : leaf i p = bits (Diff.term i p) := by
  cases p with
  | const => rfl
  | var j => by_cases e : j = i <;> simp [leaf,tag,e,Diff.term]
  | add | mul => simp [Ready,tag,Term.toData,Data.cons_size,Data.size_empty] at h

theorem join_ok (i : ℕ) (p : Term) :
    join i p (bits (Diff.term i (arg false p))) (bits (Diff.term i (arg true p))) =
      bits (Diff.term i p) := by
  cases p with
  | const => rfl
  | var j => by_cases e : j = i <;> simp [join,leaf,tag,e,Diff.term]
  | add p q =>
    simp [join,tag,arg,bits,two_eq]
    rfl
  | mul p q =>
    simp [join,tag,arg,bits,two_eq]
    rfl

variable {X : Type}

def code (s : X → Word) (z : X × Term) := pairWords (s z.1) (bits z.2)
def base (i : X → ℕ) (z : X × Term) := leaf (i z.1) z.2
def child (b : Bool) (z : X × Term) := (z.1, arg b z.2)
def combine (i : X → ℕ) (z : X × Term) := join (i z.1) z.2

theorem eval_ok (i : X → ℕ) (d : ℕ) (z : X × Term) (h : Ready z.2 d) :
    Stack.eval (base i) (child false) (child true) (combine i) d z =
      bits (Diff.term (i z.1) z.2) := by
  induction d generalizing z with
  | zero => exact leaf_ok (i z.1) z.2 h
  | succ d ih =>
    rw [Stack.eval, ih _ (ready_arg false _ h), ih _ (ready_arg true _ h)]
    exact join_ok _ _

variable {Y : Type} {u : Y → Word}
variable (ht : Short bits tag) (hn : Short bits index)
    (ha : ∀ b, Space bits (fun p => bits (arg b p)))

theorem pack_two {x y : Y → Word} (k : ℕ) (hx : Space u x) (hy : Space u y) :
    Space u (fun a => two k (x a) (y a)) :=
  (((Space.poly (const_poly _)).cat hx).cat hy).cat (Space.poly (const_poly [true]))

include ht hn in
theorem leaf_space {p : Y → Term} {i : Y → ℕ} (hp : Space u (fun y => bits (p y)))
    (hi : Short u i) : Space u (fun y => leaf (i y) (p y)) := by
  have a := (ht.lift p hp).eq_bit (Short.const u 1)
  have b := (hn.lift p hp).eq_bit hi
  exact a.cond (b.cond (Space.poly (const_poly _)) (Space.poly (const_poly _)))
    (Space.poly (const_poly _))

include ht hn ha in
theorem join_space {p : Y → Term} {i : Y → ℕ} {x y : Y → Word}
    (hp : Space u (fun t => bits (p t))) (hi : Short u i)
    (hx : Space u x) (hy : Space u y) :
    Space u (fun t => join (i t) (p t) (x t) (y t)) := by
  have a := (ht.lift p hp).eq_bit (Short.const u 2)
  have b := (ht.lift p hp).eq_bit (Short.const u 3)
  have l := pack_two 3 hx ((ha true).lift p hp)
  have r := pack_two 3 ((ha false).lift p hp) hy
  exact a.cond (pack_two 2 hx hy)
    (b.cond (pack_two 2 l r) (leaf_space ht hn hp hi))

include ht hn ha in
theorem diff_core {s : X → Word} {p : X → Term} {i : X → ℕ}
    (h : Space s (fun x => bits (p x))) (hi : Short s i) :
    Space s (fun x => bits (Diff.term (i x) (p x))) := by
  have ctx : Space (code s) (fun z => pairWords (s z.1) (bits z.2)) := Space.id _
  have hb : Space (code s) (base i) :=
    leaf_space ht hn (p:=Prod.snd) ctx.sndField (hi.lift Prod.fst ctx.fstField)
  have ch (b : Bool) : Space (code s) (code s ∘ child b) :=
    ctx.fstField.pair ((ha b).lift Prod.snd ctx.sndField)
  have hc : Space
      (fun z : (X × Term) × Word × Word => pairWords (code s z.1) (pairWords z.2.1 z.2.2))
      (fun z => combine i z.1 z.2.1 z.2.2) := by
    let src (z : (X × Term) × Word × Word) := pairWords (code s z.1) (pairWords z.2.1 z.2.2)
    have a : Space src (fun z => pairWords (code s z.1) (pairWords z.2.1 z.2.2)) :=
      Space.id _
    have original := ctx.lift Prod.fst a.fstField
    exact join_space ht hn ha (p:=fun z => z.1.2) original.sndField
      (hi.lift (fun z => z.1.1) original.fstField) a.sndField.fstField a.sndField.sndField
  let start (x : X) := (x,p x)
  let depth (x : X) := (p x).toData.size
  have hx : Space s (fun x => code s (start x)) := (Space.id s).pair h
  have hd : Space s (fun x => ones (depth x)) :=
    h.unaryLength.change fun x => by rw [bits,Data.length_toBits]
  let P (x : X) (n : ℕ) (z : X × Term) :=
    (code s z).length ≤ (code s (start x)).length ∧ Ready z.2 n
  have root (x) : P x (depth x) (start x) := ⟨le_rfl,.inr le_rfl⟩
  have down (b : Bool) (x n z) (hz : P x (n+1) z) : P x n (child b z) := by
    refine ⟨le_trans ?_ hz.1,ready_arg b _ hz.2⟩
    simp only [code,child,pairWords_length,bits,Data.length_toBits]
    exact Nat.add_le_add_left (arg_size b z.2) _
  obtain ⟨c,k,le⟩ := hx.length
  have size := PolynomialBound.power c k
  have live := Stack.spaceWith (code s) (base i) (child false) (child true) (combine i)
    hb (ch false) (ch true) hc start depth hx hd P root (down false) (down true)
    (size.add (size.mul size)) (by
      intro x n z hz
      have upper := hz.1.trans (le x)
      refine ⟨upper.trans (Nat.le_add_right _ _),?_⟩
      rw [eval_ok i n z hz.2,bits,Data.length_toBits]
      have lt : z.2.toData.size ≤ powerBound c k (s x).length := by
        rw [code,pairWords_length,bits,Data.length_toBits] at upper
        omega
      apply le_trans (Diff.term_size _ _)
      rw [pow_two]
      exact (Nat.mul_le_mul lt lt).trans (Nat.le_add_left _ _))
  exact live.change fun x => eval_ok i (depth x) (start x) (root x).2

#print axioms diff_core
end Bridge.Workspace.ReadTerm.Compiler
