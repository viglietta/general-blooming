import CannyNatBits

private def sourceAttribution : String :=
  "Copyright (c) 2026 Samuel Schlesinger. All rights reserved. Released under Apache 2.0 license as described in the file licenses/CannyLICENSE. Authors: Samuel Schlesinger Modified for continuous blooming from LeanCanny/Encoding/BinaryNatCode.lean at 970f28a5ecefc1327402ade16c068aa4b1b2c183. See licenses/CannyNotice.md for changes."

namespace LeanCanny

namespace BinaryNatCode

def encode (value : ℕ) : List Bool :=
  value.bits

def decode? (bits : List Bool) : Option ℕ :=
  let value := Nat.fromBitsLE bits
  if value.bits = bits then some value else none

@[simp] theorem length_encode (value : ℕ) :
    (encode value).length = value.size := by
  unfold encode
  induction value using Nat.binaryRec' with
  | zero => rfl
  | bit b x hn ih =>
    have width : (Nat.bit b x).size = x.size.succ :=
      Nat.binaryRec_eq _ _ (.inr hn)
    rw [Nat.bits_append_bit x b hn, List.length_cons, ih, width]

@[simp] theorem decode?_encode (value : ℕ) :
    decode? (encode value) = some value := by
  simp [decode?, encode, Nat.fromBitsLE_bits]

theorem decode?_eq_some_iff (bits : List Bool) (value : ℕ) :
    decode? bits = some value ↔ bits = encode value := by
  constructor
  · intro h
    simp only [decode?] at h
    split at h
    next hcanonical =>
      cases h
      exact hcanonical.symm
    next => simp at h
  · rintro rfl
    exact decode?_encode value

theorem encode_injective : Function.Injective encode := by
  intro first second h
  have hfirst := decode?_encode first
  rw [h, decode?_encode second] at hfirst
  exact Option.some.inj hfirst.symm

end BinaryNatCode

end LeanCanny
