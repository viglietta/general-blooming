import CompileSerial
namespace FiniteDrawing.Compile.Serial
open Complexity Bridge.GateInit Bridge.Emit
open LeanCanny LeanCanny.ETR LeanCanny.ETR.Codec LeanCanny.Connectivity
open Sweep
variable {V : Type} {n : ℕ} (e : V ≃ Fin n)

def one (k : ℕ) (x : Word) := beginNode k ++ x ++ [true]
def two (k : ℕ) (x y : Word) := beginNode k ++ x ++ y ++ [true]
theorem one_eq (k : ℕ) (x : LeanCanny.Data) :
    one k x.toBits = (LeanCanny.Data.l [unary k,x]).toBits := by
  simp [one,beginNode,LeanCanny.Data.toBits_l]
theorem two_eq (k : ℕ) (x y : LeanCanny.Data) :
    two k x.toBits y.toBits = (LeanCanny.Data.l [unary k,x,y]).toBits := by
  simp [two,beginNode,LeanCanny.Data.toBits_l]

theorem one_poly (k : ℕ) {f : Word → Word} (h : PolyTime f) :
    PolyTime (fun w => one k (f w)) :=
  cat_poly (cat_poly (const_poly _) h) (const_poly _)
theorem two_poly (k : ℕ) {f g : Word → Word} (a : PolyTime f) (b : PolyTime g) :
    PolyTime (fun w => two k (f w) (g w)) :=
  cat_poly (cat_poly (cat_poly (const_poly _) a) b) (const_poly _)

def term (x : Poly V) := (emitTerm e x).toData.toBits
def form (p : QF V) := (emitFormula e p).toData.toBits
theorem lit (i : ℤ) : one 0 (integerBits (token i)) = term e (.lit i) := by
  rw [integer_ok,one_eq]; rfl
theorem var (x : V) : one 1 (emitUnary (ones (e x).val)) = term e (.var x) := by
  rw [unary_ok,one_eq]; rfl
theorem plus (x y : Poly V) : two 2 (term e x) (term e y) = term e (.add x y) := by
  unfold term
  rw [two_eq]; rfl
theorem prod (x y : Poly V) : two 3 (term e x) (term e y) = term e (.mul x y) := by
  unfold term
  rw [two_eq]; rfl
theorem atom (x : Poly V) (b : Bool) :
    one (if b then 1 else 2) (term e x) = form e (.atom x b) := by
  unfold term
  rw [one_eq]; cases b <;> rfl
theorem neg (p : QF V) : one 3 (form e p) = form e (.neg p) := by
  unfold form
  rw [one_eq]; rfl
theorem both (p q : QF V) : two 4 (form e p) (form e q) = form e (.both p q) := by
  unfold form
  rw [two_eq]; rfl
theorem either (p q : QF V) : two 5 (form e p) (form e q) = form e (.either p q) := by
  unfold form
  rw [two_eq]; rfl

def yes : Word := (Formula.not .falsum).toData.toBits
theorem conjunction {A : Type} (l : List A) (f : A → QF V) :
    l.flatMap (fun i => beginNode 4 ++ form e (f i)) ++ yes ++ List.replicate l.length true =
      form e (each l f) := by
  induction l with
  | nil => simp [each,form,emitFormula,trueF,yes]
  | cons a l ih =>
    change _ = form e (.both (f a) (each l f))
    rw [← both,← ih]
    simp [two,List.replicate_succ',List.append_assoc]

def loop (count emit : Word → Word) (w : Word) : Word :=
  blocks count (fun u => beginNode 4 ++ emit u) w ++ yes ++ List.replicate (count w).length true

theorem loop_poly {count emit : Word → Word} (c : PolyTime count) (b : PolyTime emit) :
    PolyTime (loop count emit) :=
  cat_poly (cat_poly (blocks_poly c (cat_poly (const_poly _) b)) (const_poly _)) (repeat_poly true c)

theorem loop_ok (count emit : Word → Word) (w : Word) {k : ℕ} (f : Fin k → QF V)
    (h : count w = ones k)
    (g : ∀ i : Fin k, emit (pairWords w (ones i.val)) = form e (f i)) :
    loop count emit w = form e (allFin k f) := by
  rw [loop,blocks_spec count (fun u => beginNode 4 ++ emit u) w k h (fun i => beginNode 4 ++ form e (f i))
    (fun i => congrArg (fun a => beginNode 4 ++ a) (g i)),h,ones_length]
  have u := conjunction e (List.finRange k) f
  rw [List.length_finRange] at u
  exact u

#print axioms loop_poly
#print axioms loop_ok
end FiniteDrawing.Compile.Serial
