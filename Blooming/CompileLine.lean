import CoordSweepSize
import CoordPivot

namespace FiniteDrawing.Compile
open Sweep
variable {V : Type} {n : ℕ}
inductive Poly (V : Type)
  | lit (z : ℤ)
  | var (v : V)
  | add (p q : Poly V)
  | mul (p q : Poly V)
namespace Poly
def opp (p : Poly V) := mul (lit (-1)) p
def sub (p q : Poly V) := add p (opp q)
noncomputable def ev (z : V → ℝ) : Poly V → ℝ
  | .lit k => k
  | .var i => z i
  | .add p q => ev z p + ev z q
  | .mul p q => ev z p * ev z q
@[simp] theorem opp_ev (z : V → ℝ) (p : Poly V) : ev z (opp p) = -ev z p := by
  simp [opp,ev]
@[simp] theorem sub_ev (z : V → ℝ) (p q : Poly V) : ev z (sub p q) = ev z p - ev z q := by
  simp [sub,ev,sub_eq_add_neg]
end Poly
abbrev Env (n : ℕ) := Fin n → ℝ
structure Line (V : Type) (n : ℕ) where
  base : Poly V
  cf : Fin n → Poly V
namespace Line
def const (p : Poly V) : Line V n := ⟨p,fun _ => .lit 0⟩
def slot (j : Fin n) : Line V n := ⟨.lit 0,fun i => .lit (if j = i then 1 else 0)⟩
def add (p q : Line V n) : Line V n := ⟨p.base.add q.base,fun i => (p.cf i).add (q.cf i)⟩
def times (r : Poly V) (p : Line V n) : Line V n := ⟨r.mul p.base,fun i => r.mul (p.cf i)⟩
def opp (p : Line V n) : Line V n := times (.lit (-1)) p
def sub (p q : Line V n) : Line V n := p.add q.opp
def lead (p : Line V (n+1)) := p.cf 0
def tail (p : Line V (n+1)) : Line V n := ⟨p.base,fun i => p.cf i.succ⟩
variable (z : V → ℝ) (w : Env n)
noncomputable def ev (p : Line V n) : ℝ := Poly.ev z p.base + ∑ i, Poly.ev z (p.cf i) * w i
@[simp] theorem const_ev (a : Poly V) : ev z w (const a) = Poly.ev z a := by
  simp [ev,const,Poly.ev]
@[simp] theorem slot_ev (j : Fin n) : ev z w (slot j) = w j := by
  simp [ev,slot,Poly.ev,ite_mul]
@[simp] theorem add_ev (p q : Line V n) : ev z w (add p q) = ev z w p + ev z w q := by
  simp only [ev,add,Poly.ev,add_mul,Finset.sum_add_distrib]
  ring
@[simp] theorem times_ev (a : Poly V) (p : Line V n) :
    ev z w (times a p) = Poly.ev z a * ev z w p := by
  simp only [ev,times,Poly.ev,mul_add,Finset.mul_sum,mul_assoc]
@[simp] theorem opp_ev (p : Line V n) : ev z w (opp p) = -ev z w p := by
  simp [opp,Poly.ev]
@[simp] theorem sub_ev (p q : Line V n) : ev z w (sub p q) = ev z w p - ev z w q := by
  simp [sub,sub_eq_add_neg]
theorem split (p : Line V (n+1)) (t : ℝ) :
    ev z (Fin.cons t w) p = Poly.ev z p.lead * t + ev z w p.tail := by
  simp only [ev,tail,lead,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring
end Line

variable {A B : Type}
abbrev QF (V : Type) := Test (Poly V)
abbrev Block (V : Type) (n : ℕ) := Test (Line V n)
def holds (f : A → ℝ) := Test.eval (tag ∘ f)
def trueF : Test A := .neg .bot
def imp (p q : Test A) := Test.either (.neg p) q
def iffF (p q : Test A) := Test.both (imp p q) (imp q p)
def ge (p : A) : Test A := .neg (.atom p false)
def ne (p : A) : Test A := .neg (.atom p true)
def eq (p : A) : Test A := .atom p true
def lt (p : A) : Test A := .atom p false
def each (l : List A) (g : A → Test B) : Test B := l.foldr (fun i p => .both (g i) p) trueF
def any (l : List A) (g : A → Test B) : Test B := .neg (each l fun i => .neg (g i))
def allFin (k : ℕ) (g : Fin k → Test B) := each (List.finRange k) g
variable (v : A → ℝ)
@[simp] theorem both_ok (p q : Test A) : holds v (.both p q) ↔ holds v p ∧ holds v q := Iff.rfl
@[simp] theorem either_ok (p q : Test A) : holds v (.either p q) ↔ holds v p ∨ holds v q := Iff.rfl
@[simp] theorem neg_ok (p : Test A) : holds v (.neg p) ↔ ¬ holds v p := Iff.rfl
@[simp] theorem bot_ok : ¬ holds v .bot := id
@[simp] theorem imp_ok (p q : Test A) : holds v (imp p q) ↔ (holds v p → holds v q) := by
  simp [imp,imp_iff_not_or]
@[simp] theorem iff_ok (p q : Test A) : holds v (iffF p q) ↔ (holds v p ↔ holds v q) := by
  simp [iffF,iff_iff_implies_and_implies]
@[simp] theorem ge_ok (p : A) : holds v (ge p) ↔ 0 ≤ v p := not_lt
@[simp] theorem ne_ok (p : A) : holds v (ne p) ↔ v p ≠ 0 := Iff.rfl
@[simp] theorem lt_ok (p : A) : holds v (lt p) ↔ v p < 0 := Iff.rfl
@[simp] theorem eq_ok (p : A) : holds v (eq p) ↔ v p = 0 := Iff.rfl
@[simp] theorem each_ok (l : List B) (g : B → Test A) :
    holds v (each l g) ↔ ∀ i ∈ l, holds v (g i) := by
  induction l <;> simp [each,trueF] at *
  intro _
  assumption
@[simp] theorem any_ok (l : List B) (g : B → Test A) :
    holds v (any l g) ↔ ∃ i ∈ l, holds v (g i) := by simp [any]
@[simp] theorem allFin_ok (k : ℕ) (g : Fin k → Test A) :
    holds v (allFin k g) ↔ ∀ i, holds v (g i) := by simp [allFin]

#print axioms Line.split
end FiniteDrawing.Compile
