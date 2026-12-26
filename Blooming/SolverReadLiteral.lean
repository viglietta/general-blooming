import CannyEncoding
import SolverRadixSpace
import SolverWalkProduct
import SolverParse

namespace Bridge.Workspace
open Complexity LeanCanny LeanCanny.ETR.Codec

private def literalDigit (d : Data) (i : ℕ) : ℕ :=
  (decide ((d.asList[i]?.getD Data.empty).size = 4)).toNat

def natVal (d : Data) : ℕ :=
  Radix.pack 2 d.toBits.length (literalDigit d)

def intVal (d : Data) : ℤ :=
  let n := natVal (d.asList[1]?.getD Data.empty)
  if (d.asList[0]?.getD Data.empty).size = 4 then -((n : ℤ) + 1) else n

private theorem natural_room (l : List Bool) :
    l.length ≤ (Data.l (l.map bit)).size := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.length_cons,List.map_cons,Data.cons_size]
    have := @Data.size_pos (bit b)
    omega

private theorem literal_pack (l : List Bool) (k : ℕ) (h : l.length ≤ k) :
    Radix.pack 2 k (literalDigit (.l (l.map bit))) = Nat.fromBitsLE l := by
  induction l generalizing k with
  | nil => simp [Radix.pack,literalDigit,Data.empty,Nat.fromBitsLE,Nat.fromBits]
  | cons b l ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      have head : literalDigit (.l ((b::l).map bit)) 0 = if b then 1 else 0 := by
        cases b <;> simp [literalDigit,bit]
      have tail (i : ℕ) : literalDigit (.l ((b::l).map bit)) (i+1) =
          literalDigit (.l (l.map bit)) i := rfl
      rw [Nat.fromBitsLE_cons,← ih k (by simpa using h)]
      unfold Radix.pack
      rw [Finset.sum_range_succ',head,pow_zero,mul_one,Nat.add_comm,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [tail,pow_succ]
      ac_rfl

@[simp] theorem natVal_natural (n : ℕ) : natVal (natural n) = n := by
  rw [natVal,natural,Data.length_toBits,literal_pack _ _ (natural_room _),Nat.fromBitsLE_bits]

@[simp] theorem intVal_integer (z : ℤ) : intVal (integer z) = z := by
  cases z <;> simp [intVal,integer,unary,Int.negSucc_eq]

theorem natVal_lt (d : Data) : natVal d < 2^d.size := by
  rw [natVal,Data.length_toBits]
  exact Radix.pack_lt _ _ _ (by decide) fun _ _ => Nat.lt_succ_of_le (Bool.toNat_le _)

theorem intVal_lt (d : Data) : (intVal d).natAbs < 2^d.size := by
  obtain ⟨xs⟩ := d
  cases xs with
  | nil => simpa [intVal] using natVal_lt Data.empty
  | cons a xs =>
    let m := xs[0]?.getD Data.empty
    have small : m.size ≤ (Data.l xs).size := by
      cases xs with
      | nil => exact le_rfl
      | cons x xs =>
        rw [Data.cons_size]
        exact Nat.le_add_right _ _
    have lt : m.size < (Data.l (a :: xs)).size := by
      rw [Data.cons_size]
      have := @Data.size_pos a
      omega
    have bd := (natVal_lt m).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) lt.le)
    have bd' : natVal m + 1 < 2^(Data.l (a :: xs)).size :=
      (Nat.succ_le_of_lt (natVal_lt m)).trans_lt (Nat.pow_lt_pow_right (by decide) lt)
    change (if a.size = 4 then -((natVal m : ℤ) + 1) else (natVal m : ℤ)).natAbs < _
    split <;> omega

variable {X : Type} {s : X → Word} {p : X → Data}

private theorem size_short (h : Space s (fun x => (p x).toBits)) :
    Short s (fun x => (p x).size) :=
  (Short.ofUnary h.unaryLength).change fun x => Data.length_toBits (p x)

theorem Space.readNat (h : Space s (fun x => (p x).toBits)) :
    Short s (fun x => natVal (p x)) := by
  have digits : Columns s (fun x => literalDigit (p x)) := by
    intro Y u x i ctx hi
    have size := size_short ((h.lift x ctx).childDataAt hi)
    exact Short.of_bit (size.eq_bit (Short.const u 4))
  exact Short.pack (Short.const s 2) h.unaryLength digits (fun _ => by decide)
    (fun _ _ _ => Nat.lt_succ_of_le (Bool.toNat_le _))

theorem Space.readInt (h : Space s (fun x => (p x).toBits)) :
    ExactInt s (fun x => intVal (p x)) := by
  have sign := (size_short (h.childData 0)).eq_bit (Short.const s 4)
  have n := (h.childData 1).readNat
  apply (ExactInt.cond sign (n.exactInt.add (ExactInt.const s 1)).neg n.exactInt).change
  intro x
  simp [intVal]

#print axioms Space.readNat
#print axioms Space.readInt
end Bridge.Workspace
