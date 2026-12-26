import CompileLocal
import CompileScan

namespace FiniteDrawing.Compile.Serial
open Complexity Bridge.GateInit Bridge.Emit FreeNet.Physical
variable {a b c : Word → Word} {V : Type} {n : ℕ} (e : V ≃ Fin n)

def quotient (x y p : Word) := two 5 (two 4 (one 1 y) (one 1 p))
  (two 4 (one 3 (one 1 y)) (one 1 (sub (two 3 p y) x)))

theorem quotient_poly (x : PolyTime a) (y : PolyTime b) (p : PolyTime c) :
    PolyTime (fun w => quotient (a w) (b w) (c w)) :=
  two_poly 5 (two_poly 4 (one_poly 1 y) (one_poly 1 p))
    (two_poly 4 (one_poly 3 (one_poly 1 y)) (one_poly 1 (sub_poly (two_poly 3 p y) x)))

theorem zero_ok (x : Poly V) : one 1 (term e x) = form e (eq x) := atom e x true
theorem below_ok (x : Poly V) : one 2 (term e x) = form e (lt x) := atom e x false

theorem quotient_ok (x y p : Poly V) :
    quotient (term e x) (term e y) (term e p) = form e (ratioGate x y p) := by
  rw [quotient,prod,sub_ok,zero_ok,zero_ok,zero_ok,neg,both,both,either]
  rfl

def rootBits (x p : Word) := two 5 (two 4 (one 2 x) (one 1 p))
  (two 4 (one 3 (one 2 x)) (two 4 (one 3 (one 2 p)) (one 1 (sub (two 3 p p) x))))
theorem rootBits_poly (x : PolyTime a) (p : PolyTime c) :
    PolyTime (fun w => rootBits (a w) (c w)) :=
  two_poly 5 (two_poly 4 (one_poly 2 x) (one_poly 1 p))
    (two_poly 4 (one_poly 3 (one_poly 2 x))
      (two_poly 4 (one_poly 3 (one_poly 2 p)) (one_poly 1 (sub_poly (two_poly 3 p p) x))))
theorem rootBits_ok (x p : Poly V) :
    rootBits (term e x) (term e p) = form e (sqrtGate x p) := by
  rw [rootBits,prod,sub_ok,below_ok,below_ok,zero_ok,zero_ok,neg,neg,both,both,both,either]
  rfl

def powBits (x : Word) : ℕ → Word
  | 0 => one 0 (integerBits (token 1))
  | k+1 => two 3 (powBits x k) x
theorem powBits_poly (x : PolyTime a) (k : ℕ) : PolyTime (fun w => powBits (a w) k) := by
  induction k with
  | zero => exact const_poly _
  | succ k ih => exact two_poly 3 ih x
theorem powBits_ok (x : Poly V) (k : ℕ) : powBits (term e x) k = term e (gatePow x k) := by
  induction k with
  | zero => exact lit e 1
  | succ k ih => rw [powBits,ih,prod,gatePow]

def opBits (o : Op) (x y p : Word) : Word :=
  if o.1 then
    if o.2.1 then
      if o.2.2 then one 1 (sub p (powBits x 10))
      else one 1 (sub p (powBits x 2))
    else
      if o.2.2 then one 1 (sub p (two 3 (one 0 (integerBits (token (-1)))) x))
      else rootBits x p
  else
    if o.2.1 then
      if o.2.2 then quotient x y p
      else one 1 (sub p (two 3 x y))
    else
      if o.2.2 then one 1 (sub p (sub x y))
      else one 1 (sub p (two 2 x y))

theorem opBits_poly {code : Word → Word} (hc : PolyTime code)
    (x : PolyTime a) (y : PolyTime b) (p : PolyTime c) :
    PolyTime (fun w => opBits (Scan.op (code w)) (a w) (b w) (c w)) := by
  have u := tail_poly hc
  have v := tail_poly u
  have t := tail_poly v
  exact cond_poly u
    (cond_poly v
      (cond_poly t (one_poly 1 (sub_poly p (powBits_poly x 10)))
        (one_poly 1 (sub_poly p (powBits_poly x 2))))
      (cond_poly t (one_poly 1 (sub_poly p (two_poly 3 (const_poly _) x))) (rootBits_poly x p)))
    (cond_poly v
      (cond_poly t (quotient_poly x y p) (one_poly 1 (sub_poly p (two_poly 3 x y))))
      (cond_poly t (one_poly 1 (sub_poly p (sub_poly x y)))
        (one_poly 1 (sub_poly p (two_poly 2 x y)))))

theorem opBits_ok (o : Op) (x y p : Poly V) :
    opBits o (term e x) (term e y) (term e p) = form e (opGate x y p o) := by
  rcases o with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;>
    simp only [opBits,opGate,Bool.false_eq_true,ite_false,ite_true,rootBits_ok,quotient_ok,
      powBits_ok,lit e,prod,plus,sub_ok,zero_ok]
  rfl

def operator (code x y p : Word) := opBits (Scan.op code)
  (one 1 (emitUnary x)) (one 1 (emitUnary y)) (one 1 (emitUnary p))

theorem operator_poly {code x y p : Word → Word}
    (hc : PolyTime code) (hx : PolyTime x) (hy : PolyTime y) (hp : PolyTime p) :
    PolyTime (fun w => operator (code w) (x w) (y w) (p w)) :=
  opBits_poly hc (one_poly 1 (unary_poly.comp hx))
    (one_poly 1 (unary_poly.comp hy)) (one_poly 1 (unary_poly.comp hp))

theorem operator_ok (o : Op) (l r : Formula) (x y p : V) :
    operator (Formula.node o l r).code (ones (e x).val) (ones (e y).val) (ones (e p).val) =
      form e (opGate (.var x) (.var y) (.var p) o) := by
  rw [operator,var,var,var,opBits_ok]
  rfl

#print axioms operator_poly
#print axioms operator_ok
#print axioms quotient_poly
#print axioms quotient_ok
end FiniteDrawing.Compile.Serial
