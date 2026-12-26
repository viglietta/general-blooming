import CompileETR
import CompileBudget

namespace FiniteDrawing.Compile
open LeanCanny LeanCanny.Connectivity LeanCanny.ETR.Codec

private theorem empty_cost : (Data.l []).size = 2 := Data.size_empty

private theorem unary_cost (j : ℕ) : (unary j).size = 2*j + 2 := by
  unfold unary
  induction j with
  | zero => exact empty_cost
  | succ j ih =>
    rw [List.replicate_succ, Data.cons_size, empty_cost, ih]
    omega

private theorem bit_cost (v : Bool) : (bit v).size ≤ 4 := by
  cases v <;> simp [bit, Data.cons_size]

private theorem payload_cost (digits : List Bool) :
    (Data.l (digits.map bit)).size ≤ 4*digits.length + 2 := by
  induction digits with
  | nil => simp
  | cons v rest ih =>
    rw [List.map_cons, Data.cons_size, List.length_cons]
    have h := bit_cost v
    omega

private theorem bits_cost (x b : ℕ) (h : x < 2^b) : x.bits.length ≤ b := by
  induction x using Nat.binaryRec' generalizing b with
  | zero => simp
  | bit v x hn ih =>
    rw [Nat.bits_append_bit x v hn, List.length_cons]
    cases b with
    | zero =>
      have hne : Nat.bit v x ≠ 0 := Nat.bit_ne_zero_iff.mpr hn
      rw [Nat.pow_zero] at h
      omega
    | succ b =>
      apply Nat.succ_le_succ
      apply ih
      rw [Nat.pow_succ] at h
      cases v <;> simp [Nat.bit] at h <;> omega

private theorem natural_cost {x b : ℕ} (h : x ≤ 2^b) :
    (natural x).size ≤ 4*b + 6 := by
  have d := bits_cost x (b+1) (h.trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  unfold natural
  have c := payload_cost x.bits
  omega

private theorem integer_cost {z : ℤ} {b : ℕ} (h : z.natAbs ≤ 2^b) :
    (integer z).size ≤ 4*b + 12 := by
  cases z with
  | ofNat x =>
    have c := natural_cost (x:=x) h
    simp only [integer, Data.cons_size, empty_cost, unary_cost]
    omega
  | negSucc x =>
    change x+1 ≤ 2^b at h
    have c := natural_cost (x:=x) (b:=b) (by omega)
    simp only [integer, Data.cons_size, empty_cost, unary_cost]
    omega

variable {V : Type} {n : ℕ} (e : V ≃ Fin n) {b k : ℕ}

theorem emitTerm_length {p : Poly V} (h : small b p) :
    (emitTerm e p).toData.size ≤ (4*b + 2*n + 16)*nodes p := by
  induction p with
  | lit i =>
    have hcost := integer_cost (b:=b) (z:=i) h
    simp only [emitTerm, ETR.Term.toData, Data.cons_size, unary_cost, empty_cost,
      nodes, Nat.mul_one]
    omega
  | var v =>
    have hj := (e v).isLt
    simp only [emitTerm, ETR.Term.toData, Data.cons_size, unary_cost, empty_cost,
      nodes, Nat.mul_one]
    omega
  | add p q hp hq | mul p q hp hq =>
    obtain ⟨hl,hr⟩ := h
    specialize hp hl
    specialize hq hr
    simp only [emitTerm, ETR.Term.toData, Data.cons_size, unary_cost, empty_cost,
      nodes, Nat.mul_add, Nat.mul_one]
    omega

private theorem formula_cost {p : QF V} (h : bounded b k p) :
    (emitFormula e p).toData.size ≤ (14 + (4*b + 2*n + 16)*k) * p.size := by
  induction p with
  | bot =>
    simp only [emitFormula, ETR.Formula.toData, Data.cons_size, unary_cost, empty_cost,
      Sweep.Test.size, Nat.mul_one]
    omega
  | atom p s =>
    have hs : short b k p := h
    have hcost := (emitTerm_length e hs.1).trans (Nat.mul_le_mul_left _ hs.2)
    cases s <;>
      simp only [emitFormula, ETR.Formula.toData, Data.cons_size, unary_cost, empty_cost,
        Sweep.Test.size, Nat.mul_one] <;> omega
  | neg p hp =>
    specialize hp h
    simp only [emitFormula, ETR.Formula.toData, Data.cons_size, unary_cost, empty_cost,
      Sweep.Test.size, Nat.mul_add, Nat.mul_one]
    omega
  | both p q hp hq | either p q hp hq =>
    have hh : bounded b k p ∧ bounded b k q := h
    specialize hp hh.1
    specialize hq hh.2
    simp only [emitFormula, ETR.Formula.toData, Data.cons_size, unary_cost, empty_cost,
      Sweep.Test.size, Nat.mul_add, Nat.mul_one]
    omega

theorem emitFormula_length {p : QF V} (h : bounded b k p) :
    (emitFormula e p).encode.length ≤ (14 + (4*b + 2*n + 16)*k) * p.size := by
  rw [ETR.Formula.encode, Data.length_toBits]
  exact formula_cost e h

theorem emitWord_length_eq (space start finish : QF V) :
    (emitWord e space start finish).length =
      2*n + 6 + (emitFormula e space).encode.length +
        (emitFormula e start).encode.length + (emitFormula e finish).encode.length := by
  simp only [emitWord, emitQuery, Input.encode, Input.toData, ETR.Formula.encode,
    Data.length_toBits, Data.cons_size, unary_cost, empty_cost]
  omega

theorem emitWord_bound {space start finish : QF V} (hs : bounded b k space)
    (ha : bounded b k start) (hb : bounded b k finish) :
    (emitWord e space start finish).length ≤
      2*n + 6 + (14 + (4*b + 2*n + 16)*k) * (space.size + start.size + finish.size) := by
  have cs := emitFormula_length e hs
  have ca := emitFormula_length e ha
  have cb := emitFormula_length e hb
  rw [emitWord_length_eq, Nat.mul_add, Nat.mul_add]
  omega

#print axioms emitFormula_length
#print axioms emitWord_bound
end FiniteDrawing.Compile
