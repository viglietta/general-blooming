import CompileLine
import CoordPointTest

namespace FiniteDrawing.Compile
open FreeNet.Physical
open _root_.Bridge.Controller (value)
open Register (count)
variable {V : Type}

def ratioGate (x y p : Poly V) : QF V :=
  .either (.both (eq y) (eq p)) (.both (ne y) (eq ((p.mul y).sub x)))

def sqrtGate (x p : Poly V) : QF V :=
  .either (.both (lt x) (eq p)) (.both (ge x) (.both (ge p) (eq ((p.mul p).sub x))))

def gatePow (x : Poly V) : ℕ → Poly V
  | 0 => .lit 1
  | k+1 => (gatePow x k).mul x

def opGate (x y p : Poly V) : Op → QF V
  | (false,false,false) => eq (p.sub (x.add y))
  | (false,false,true)  => eq (p.sub (x.sub y))
  | (false,true,false)  => eq (p.sub (x.mul y))
  | (false,true,true)   => ratioGate x y p
  | (true,false,false)  => sqrtGate x p
  | (true,false,true)   => eq (p.sub x.opp)
  | (true,true,false)   => eq (p.sub (gatePow x 2))
  | (true,true,true)    => eq (p.sub (gatePow x 10))

variable (z : V → ℝ)

theorem ratioGate_ok (x y p : Poly V) :
    holds (Poly.ev z) (ratioGate x y p) ↔ Poly.ev z p = Poly.ev z x / Poly.ev z y := by
  rw [← Register.ratio_iff]
  simp [Register.ratio,ratioGate,Poly.ev,sub_eq_zero]

theorem sqrtGate_ok (x p : Poly V) :
    holds (Poly.ev z) (sqrtGate x p) ↔ Poly.ev z p = Real.sqrt (Poly.ev z x) := by
  rw [← Register.root_iff]
  simp [Register.root,sqrtGate,Poly.ev,sub_eq_zero]

theorem gatePow_ok (x : Poly V) (k : ℕ) : Poly.ev z (gatePow x k) = (Poly.ev z x)^k := by
  induction k <;> simp [gatePow,Poly.ev,pow_succ, *]

theorem opGate_ok (x y p : Poly V) (o : Op) :
    holds (Poly.ev z) (opGate x y p o) ↔
      Poly.ev z p = applyOp (Poly.ev z x) (Poly.ev z y) o := by
  rw [← Register.step_iff]
  rcases o with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;>
    simp [opGate,Register.step,ratioGate_ok,sqrtGate_ok,Register.ratio_iff,
      Register.root_iff,Poly.ev,sub_eq_zero,gatePow_ok]
  constructor <;> intro h <;> linarith

def pinRoot : (e : Formula) → Fin (count e)
  | .literal .. => (0 : Fin 1)
  | .node _ l r => Fin.castAdd (count r) (Fin.castAdd (count l) (0 : Fin 1))

def pinOut (e : Formula) (w : Fin (count e) → V) : Poly V :=
  .var (w (pinRoot e))

def pinLeft (l r : Formula) (w : Fin (1 + count l + count r) → V) : Fin (count l) → V :=
  fun i => w (Fin.castAdd (count r) (Fin.natAdd 1 i))

def pinRight (l r : Formula) (w : Fin (1 + count l + count r) → V) : Fin (count r) → V :=
  fun i => w (Fin.natAdd (1 + count l) i)

def pinTest : (e : Formula) → (Fin (count e) → V) → QF V
  | .literal s a b, w =>
    ratioGate (.lit (if s then -(value a:ℤ) else value a)) (.lit (value b))
      (pinOut (.literal s a b) w)
  | .node o l r, w =>
    .both (pinTest l (pinLeft l r w)) (.both (pinTest r (pinRight l r w))
      (opGate (pinOut l (pinLeft l r w)) (pinOut r (pinRight l r w))
        (pinOut (.node o l r) w) o))

noncomputable def pinAssignment : (e : Formula) → Fin (count e) → ℝ
  | .literal s a b => fun _ => (Formula.literal s a b).eval
  | .node o l r =>
    Fin.append (Fin.append (fun _ : Fin 1 => (Formula.node o l r).eval)
      (pinAssignment l)) (pinAssignment r)

theorem pinRoot_val (e : Formula) : pinAssignment e (pinRoot e) = e.eval := by
  cases e <;> simp [pinAssignment,pinRoot,Fin.append_left]

theorem pin_read (e : Formula) (w : Fin (count e) → V)
    (h : ∀ i, z (w i) = pinAssignment e i) : Poly.ev z (pinOut e w) = e.eval := by
  rw [pinOut,Poly.ev,h,pinRoot_val]

theorem pin_split (o : Op) (l r : Formula) (w : Fin (count (.node o l r)) → V) :
    (∀ i, z (w i) = pinAssignment (.node o l r) i) ↔
      (∀ i, z (pinLeft l r w i) = pinAssignment l i) ∧
      (∀ i, z (pinRight l r w i) = pinAssignment r i) ∧
      Poly.ev z (pinOut (.node o l r) w) = applyOp l.eval r.eval o := by
  constructor
  · intro h
    refine ⟨fun i => ?_,fun i => ?_,pin_read z _ w h⟩
    · exact (h _).trans (by rw [pinAssignment,Fin.append_left,Fin.append_right])
    · exact (h _).trans (by rw [pinAssignment,Fin.append_right])
  · rintro ⟨hl,hr,hp⟩
    rw [pinAssignment]
    change ∀ i : Fin (1 + count l + count r), _
    intro i
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      induction i using Fin.addCases with
      | left j =>
        rw [Fin.append_left]
        have eq : j = 0 := Subsingleton.elim _ _
        subst j
        exact hp
      | right j => rw [Fin.append_right]; exact hl j
    | right j => rw [Fin.append_right]; exact hr j

theorem pin_ok (e : Formula) (w : Fin (count e) → V) :
    holds (Poly.ev z) (pinTest e w) ↔ ∀ i, z (w i) = pinAssignment e i := by
  induction e with
  | literal s a b =>
    rw [pinTest,ratioGate_ok,pinAssignment]
    change _ ↔ ∀ i : Fin 1, _
    cases s <;> simp [pinOut,pinRoot,Poly.ev,Formula.eval]
  | node o l r ihl ihr =>
    rw [pinTest,both_ok,both_ok,ihl,ihr,opGate_ok,pin_split]
    apply and_congr_right
    intro hl
    apply and_congr_right
    intro hr
    rw [pin_read z l _ hl,pin_read z r _ hr]

theorem pin_size (e : Formula) (w : Fin (count e) → V) :
    (pinTest e w).size ≤ 13 * count e := by
  induction e with
  | literal => simp [pinTest,ratioGate,eq,ne,Sweep.Test.size,count]
  | node o l r ihl ihr =>
    have hl := ihl (pinLeft l r w)
    have hr := ihr (pinRight l r w)
    rcases o with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;>
      simp only [pinTest,opGate,ratioGate,sqrtGate,eq,lt,ge,ne,Sweep.Test.size,count] <;> omega

#print axioms pin_ok
#print axioms pin_read
#print axioms pin_size
end FiniteDrawing.Compile
