import SolverSampleLayoutFaces

noncomputable section
namespace TriangleTree.Book.Clear.Order
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount Crossing FanSample Deck Attach Balance.Zigzag
open scoped Classical
set_option maxHeartbeats 440000
set_option synthInstance.maxSize 512

namespace Layout
variable {n : ℕ} {d : Side}

abbrev Tags (n : ℕ) := Option (Cut n) ⊕ (Fin n ⊕ Bool)

def extra (d : Side) (n : ℕ) (b : Bool) : Tile d n :=
  match b with
  | true => .cap (2*n+2) ((limits d n).2.trans (Nat.le_succ _)) le_rfl
  | false => match d with
    | .left => .lip rfl
    | .right => .cap (2*n+1) (Nat.le_succ _) (Nat.le_succ _)

def decode (d : Side) : Tags n → Tile d n
  | .inl none => spine d n
  | .inl (some j) => .wing j
  | .inr (.inl i) => .bar i
  | .inr (.inr b) => extra d n b

def encode : Tile d n → Tags n
  | .cap i _ _ => if i = upper d n then .inl none else .inr (.inr (decide (i = 2*n+2)))
  | .wing j => .inl (some j)
  | .bar i => .inr (.inl i)
  | .lip _ => .inr (.inr false)

theorem decode_encode (u : Tile d n) : decode d (encode u) = u := by
  cases u with
  | wing _ | bar _ => rfl
  | lip e => subst d; rfl
  | cap i l h =>
    by_cases a : i = upper d n
    · subst i; simp [encode,decode,spine]
    by_cases b : i = 2*n+2
    · subst i; simp [encode,a,decode,extra]
    cases d with
    | left => simp only [upper] at a l; omega
    | right =>
      have : i = 2*n+1 := by simp only [upper] at a l; omega
      simp [encode,a,b]
      subst i; rfl

theorem encode_decode (d : Side) (t : Tags n) : encode (decode d t) = t := by
  rcases t with (_|j)|i|b
  · simp [decode,spine,encode]
  · rfl
  · rfl
  cases b <;> cases d <;> simp [decode,extra,encode,upper]

def equiv (d : Side) (n : ℕ) : Tile d n ≃ Tags n where
  toFun := encode
  invFun := decode d
  left_inv := decode_encode
  right_inv := encode_decode d

instance (d : Side) (n : ℕ) : Fintype (Tile d n) := Fintype.ofEquiv _ (equiv d n).symm

theorem card (d : Side) (h : 0 < n) : Fintype.card (Tile d n) = 2*n+2 := by
  rw [Fintype.card_congr (equiv d n)]
  simp [Tags,Cut]; omega

#print axioms equiv
#print axioms card
end Layout
end TriangleTree.Book.Clear.Order
