import SolverShellShiftAddressBook
import SolverTriangularSerialBoard

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge
open DividerTree (Support)
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

variable {A : Type}

def opt : Option A ≃ A ⊕ Fin 1 where
  toFun
    | some a => .inl a
    | none => .inr 0
  invFun
    | .inl a => some a
    | .inr _ => none
  left_inv := by intro a; cases a <;> rfl
  right_inv := by
    rintro (a|j)
    · rfl
    · fin_cases j; rfl

instance [Layout A] : Layout (Option A) := Layout.via opt

instance [SerialTag A] : SerialTag (Option A) where
  tag
    | none => 0
    | some a => 1 + SerialTag.tag a
  inj := by
    rintro (_|a) (_|b) h
    · rfl
    · change 0 = 1 + SerialTag.tag b at h; omega
    · change 1 + SerialTag.tag a = 0 at h; omega
    · change 1 + SerialTag.tag a = 1 + SerialTag.tag b at h
      exact congrArg some (SerialTag.inj (Nat.add_left_cancel h))

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

theorem Listed.option {J : Ω → Type} [∀ x, Layout (J x)] [∀ x, SerialTag (J x)]
    (h : Listed s J) : Listed s (fun x => Option (J x)) :=
  h.side (D:=fun x => Option (J x)) 1 (fun _ => opt) (by intro x i; cases i <;> rfl)

theorem supports (h : Count s n) : Listed s (fun x => Support (n x)) :=
  ((Listed.bool s).prod (Listed.fin h)).option

theorem groupsCost (h : Computes s (fun x => NCLWord.encode (I x))) :
    Count s (fun x => groups (I x)) :=
  Count.groupCount (I:=I) (innerBoard h).1.card

theorem blades (h : Computes s (fun x => NCLWord.encode (I x))) :
    Listed s (fun x => Blade (I x)) :=
  (board h).1.sum (board h).2.1

theorem tiles (h : Computes s (fun x => NCLWord.encode (I x))) :
    Listed s (fun x => Tile (I x)) :=
  (supports (groupsCost h)).sum (blades h)

theorem someCode {b : Ω → Bool} {i : ∀ x, Fin (n x)}
    (u : Computes s (fun x => [b x])) (v : Count s (fun x => (i x).val)) :
    Computes s (fun x => code (some (b x,i x))) :=
  (Computes.const s [false]).cat (u.pair v)

theorem noneCode (s : Ω → Word) :
    Computes s (fun x => code (none : Support (n x))) := Computes.const s [true]

#print axioms tiles
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
