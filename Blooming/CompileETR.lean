import CannyInterface
import CompileLine

namespace FiniteDrawing.Compile
open LeanCanny LeanCanny.Connectivity
variable {V : Type} {n : ℕ} (e : V ≃ Fin n)

def emitTerm : Poly V → ETR.Term
  | .lit i => .const i
  | .var v => .var (e v).val
  | .add p q => .add (emitTerm p) (emitTerm q)
  | .mul p q => .mul (emitTerm p) (emitTerm q)

theorem emitTerm_arity (p : Poly V) : (emitTerm e p).arity ≤ n := by
  induction p with
  | lit i => exact Nat.zero_le _
  | var v => exact (e v).isLt
  | add p q hp hq | mul p q hp hq => exact max_le hp hq

theorem emitTerm_ok (z : Env n) (p : Poly V) :
    (emitTerm e p).eval (ETR.Formula.extend z) = Poly.ev (z ∘ e) p := by
  induction p with
  | lit i => rfl
  | var v => simp [emitTerm, ETR.Term.eval, ETR.Formula.extend, Poly.ev]
  | add p q hp hq | mul p q hp hq =>
    simp only [emitTerm, ETR.Term.eval, Poly.ev, hp, hq]

def emitFormula : QF V → ETR.Formula
  | .bot => .falsum
  | .atom p true => .eqZero (emitTerm e p)
  | .atom p false => .ltZero (emitTerm e p)
  | .neg p => .not (emitFormula p)
  | .both p q => .and (emitFormula p) (emitFormula q)
  | .either p q => .or (emitFormula p) (emitFormula q)

theorem emitFormula_arity (p : QF V) : (emitFormula e p).arity ≤ n := by
  induction p with
  | bot => exact Nat.zero_le _
  | atom p k => cases k <;> exact emitTerm_arity e p
  | neg p hp => exact hp
  | both p q hp hq | either p q hp hq => exact max_le hp hq

theorem emitFormula_ok (z : Env n) (p : QF V) :
    (emitFormula e p).Holds (ETR.Formula.extend z) ↔ holds (Poly.ev (z ∘ e)) p := by
  induction p with
  | bot => exact Iff.rfl
  | atom p k =>
    cases k <;> simp only [emitFormula, ETR.Formula.Holds, emitTerm_ok] <;> exact Iff.rfl
  | neg p hp => exact not_congr hp
  | both p q hp hq => exact and_congr hp hq
  | either p q hp hq => exact or_congr hp hq

theorem emitDenotes (p : QF V) (a : V → ℝ)
    (ha : ∀ z : V → ℝ, holds (Poly.ev z) p ↔ z = a) :
    Denotes n (emitFormula e p) (a ∘ e.symm) := by
  refine ⟨emitFormula_arity e p, ?_⟩
  intro z
  rw [emitFormula_ok, ha]
  constructor
  · rintro rfl
    ext i
    simp
  · rintro rfl
    ext i
    simp

theorem emitJoined (p : QF V) (a b : V → ℝ) :
    JoinedIn {z : Env n | (emitFormula e p).Holds (ETR.Formula.extend z)}
      (a ∘ e.symm) (b ∘ e.symm) ↔
    JoinedIn {z : V → ℝ | holds (Poly.ev z) p} a b := by
  have pull : Continuous (fun z : Env n => z ∘ e) :=
    continuous_pi fun i => continuous_apply (e i)
  have push : Continuous (fun z : V → ℝ => z ∘ e.symm) :=
    continuous_pi fun i => continuous_apply (e.symm i)
  have cancel (z : V → ℝ) : (z ∘ e.symm) ∘ e = z := by
    ext i
    simp
  constructor
  · intro h
    have j := h.map pull.continuousOn
    rw [cancel, cancel] at j
    apply j.mono
    rintro _ ⟨z,hz,rfl⟩
    exact (emitFormula_ok e z p).mp hz
  · intro h
    apply (h.map push.continuousOn).mono
    rintro _ ⟨z,hz,rfl⟩
    exact (emitFormula_ok e (z ∘ e.symm) p).mpr (by rw [cancel]; exact hz)

def emitQuery (space start finish : QF V) : PointQuery :=
  ⟨⟨n, emitFormula e space⟩, emitFormula e start, emitFormula e finish⟩

variable (space start finish : QF V) (a b : V → ℝ)
  (ha : ∀ z : V → ℝ, holds (Poly.ev z) start ↔ z = a)
  (hb : ∀ z : V → ℝ, holds (Poly.ev z) finish ↔ z = b)

include ha hb in
theorem emitQuery_ok :
    (emitQuery e space start finish).Reachable ↔
      JoinedIn {z : V → ℝ | holds (Poly.ev z) space} a b := by
  rw [PointQuery.reachable_iff (q := emitQuery e space start finish)
    (emitDenotes e start a ha) (emitDenotes e finish b hb)]
  exact (and_iff_right (show (emitQuery e space start finish).space.WellFormed
    from emitFormula_arity e space)).trans (emitJoined e space a b)

def emitWord : List Bool := (Input.point (emitQuery e space start finish)).encode

include ha hb in
theorem emitWord_ok :
    pointLanguage (emitWord e space start finish) ↔
      JoinedIn {z : V → ℝ | holds (Poly.ev z) space} a b :=
  (point_encode_mem_iff _).trans (emitQuery_ok e space start finish a b ha hb)

#print axioms emitQuery_ok
#print axioms emitWord_ok
end FiniteDrawing.Compile
