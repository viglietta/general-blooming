import Mathlib.Data.Nat.Bits

private def sourceAttribution : String :=
  "Copyright (c) 2025 Samuel Schlesinger. All rights reserved. Released under Apache 2.0 license as described in the file licenses/CannyLICENSE. Authors: Samuel Schlesinger Modified for continuous blooming from LeanCanny/Encoding/NatBits.lean at 970f28a5ecefc1327402ade16c068aa4b1b2c183. See licenses/CannyNotice.md for changes."

def Nat.fromBits : List Bool → ℕ
  | [] => 0
  | b :: rest => (if b then 1 else 0) * 2 ^ rest.length + Nat.fromBits rest

def Nat.fromBitsLE (bits : List Bool) : ℕ :=
  Nat.fromBits bits.reverse

private theorem Nat.fromBits_append_singleton :
    ∀ (bits : List Bool) (bit : Bool),
      Nat.fromBits (bits ++ [bit]) =
        2 * Nat.fromBits bits + (if bit then 1 else 0)
  | [], bit => by cases bit <;> simp [Nat.fromBits]
  | first :: rest, bit => by
      rw [List.cons_append, Nat.fromBits,
        Nat.fromBits_append_singleton rest bit]
      simp only [List.length_append, List.length_singleton, Nat.pow_succ]
      cases first <;> simp [Nat.fromBits]
      omega

theorem Nat.fromBitsLE_cons (bit : Bool) (bits : List Bool) :
    Nat.fromBitsLE (bit :: bits) =
      (if bit then 1 else 0) + 2 * Nat.fromBitsLE bits := by
  simp only [Nat.fromBitsLE, List.reverse_cons]
  rw [Nat.fromBits_append_singleton]
  omega

theorem Nat.fromBitsLE_bits : ∀ value : ℕ,
    Nat.fromBitsLE value.bits = value := by
  intro value
  induction value using Nat.binaryRec' with
  | zero => simp [Nat.fromBitsLE, Nat.fromBits]
  | bit bit value hvalue ih =>
      rw [Nat.bits_append_bit value bit hvalue,
        Nat.fromBitsLE_cons, ih]
      cases bit <;> simp [Nat.bit]
      omega
