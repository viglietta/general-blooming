import CompileOperator

namespace FiniteDrawing.Compile.Serial
open Complexity ConvexUnfolding Bridge.GateInit
open Bridge.Emit (ones tail_poly)
open TargetRuntime.BinaryArithmetic SectionF.SignedRationalField
open SectionE.RegisteredPairMaps
open FreeNet.Physical

theorem canonical_bits (a : Word) (h : Canonical a) : (value a).bits = a := by
  induction a with
  | nil => simp [value]
  | cons b a ih =>
    have ha : Canonical a := by
      rcases h with h|⟨l,h⟩
      · contradiction
      cases l with
      | nil => exact Or.inl (List.cons.inj h).2
      | cons i l => exact Or.inr ⟨l,(List.cons.inj h).2⟩
    have hb : value a = 0 → b = true := by
      intro z
      have hl := canonical_length_of_value_lt a 0 ha (by simp [z])
      have e : a = [] := List.length_eq_zero_iff.mp (by omega)
      subst a
      rcases h with h|⟨l,h⟩
      · contradiction
      cases l with
      | nil => exact (List.cons.inj h).1
      | cons i l => simp at h
    have eq : value (b::a) = Nat.bit b (value a) := by
      cases b <;> simp [value,bit,Nat.bit]; omega
    rw [eq,Nat.bits_append_bit _ _ hb,ih ha]

theorem trim_bits (a : Word) : trim a = (Bridge.Controller.value a).bits := by
  rw [conv,← trim_value a,canonical_bits _ (trim_canonical a)]

def posTok (a : Word) : Word := false :: trim a
def negTok (a : Word) : Word :=
  if decide (trim a = []) then [false] else true :: trim (subtract a [true])

variable {f g : Word → Word}
theorem posTok_poly (h : PolyTime f) : PolyTime (fun w => posTok (f w)) :=
  cat_poly (const_poly [false]) (trim_polyTime.comp h)

theorem negTok_poly (h : PolyTime f) : PolyTime (fun w => negTok (f w)) := by
  have d : PolyTime (fun w => subtract (f w) [true]) :=
    polyTime_congr (differenceOf_spec _ _) (differenceOf_polyTime _ _ h (const_poly [true]))
  exact cond_poly (eq_poly (trim_polyTime.comp h) (const_poly [])) (const_poly [false])
    (cat_poly (const_poly [true]) (trim_polyTime.comp d))

theorem posTok_ok (a : Word) : posTok a = token (Bridge.Controller.value a : ℤ) := by
  rw [posTok,trim_bits]; rfl

theorem negTok_ok (a : Word) : negTok a = token (-(Bridge.Controller.value a : ℤ)) := by
  simp only [negTok,decide_eq_true_eq,trim_eq_nil_iff]
  rw [trim_bits,conv,subtract_value,conv]
  have h : value [true] = 1 := by rfl
  rw [h]
  cases value a with
  | zero => rfl
  | succ n => rfl

def literal (f i : Word) : Word :=
  quotient (one 0 (integerBits (if f.tail.headD false then negTok (Scan.left f)
      else posTok (Scan.left f))))
    (one 0 (integerBits (posTok (Scan.right f)))) (one 1 (emitUnary i))

theorem literal_poly (x : PolyTime f) (y : PolyTime g) :
    PolyTime (fun w => literal (f w) (g w)) := by
  have l := firstWord_polyTime.comp (Scan.data_poly.comp x)
  have r := secondWord_polyTime.comp (Scan.data_poly.comp x)
  exact quotient_poly (one_poly 0 (integer_poly.comp
    (cond_poly (tail_poly x) (negTok_poly l) (posTok_poly l))))
    (one_poly 0 (integer_poly.comp (posTok_poly r))) (one_poly 1 (unary_poly.comp y))

theorem literal_ok {V : Type} {n : ℕ} (e : V ≃ Fin n)
    (s : Bool) (a b : Word) (w : Fin 1 → V) :
    literal (Formula.literal s a b).code (ones (e (w 0)).val) =
      form e (pinTest (.literal s a b) w) := by
  cases s <;> simp [literal,Scan.left,Scan.right,Scan.data,Formula.code,List.headD,
    negTok_ok,posTok_ok,lit e,var e,quotient_ok,pinTest,pinOut,pinRoot]

#print axioms literal_ok
#print axioms literal_poly
end FiniteDrawing.Compile.Serial
