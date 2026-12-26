import CompileMachine
import CompileOffsets

namespace FiniteDrawing.Compile.Indexed
open Occurrence Complexity SaddleShell
open Serial (keepPart safePart targetPart)
open Serial.Access (pairSpec)

structure Pairs where
  keep : Word → Word
  safe : Word → Word
  target : Word → Word

namespace Pairs
variable (A : Pairs)

structure Fast : Prop where
  keep : PolyTime A.keep
  safe : PolyTime A.safe
  target : PolyTime A.target

structure Correct (r : ContactPolicy) : Prop where
  keep : ∀ x, pairSpec x A.keep (keepPart x (pinned x false) (pinned x true) (moving x))
  safe : ∀ x, pairSpec x A.safe (safePart x (pinned x false) (moving x) r)
  target : ∀ x, pairSpec x A.target (targetPart x (pinned x false) (pinned x true) (moving x))

def fill (pin : Word → Word) : Serial.Access :=
  ⟨valid,faces,slots,dim,index,pin,A.keep,A.safe,A.target⟩

theorem machine {r : ContactPolicy} (s : Bool) (h : A.Fast) (v : A.Correct r)
    {pin : Word → Word} (hp : PolyTime pin)
    (ok : ∀ (x : Binary.File) (d : Face x) (j : Slot x d),
      pin (loc x d j) = Serial.form (number x) (Serial.pinPart x d j)) :
    PolyTime (compile r s) := by
  have fast : (A.fill pin).Fast := by
    constructor <;> simp only [fill]
    · exact valid_poly
    · exact faces_poly
    · exact slots_poly
    · exact dim_poly
    · exact index_poly
    · exact hp
    · exact h.keep
    · exact h.safe
    · exact h.target
  have spec : (A.fill pin).Correct r := by
    constructor <;> simp only [fill]
    · exact valid_ok
    · exact counts
    · exact dim_ok
    · exact fun x t k d j => index_ok x d j t k
    · exact ok
    · exact v.keep
    · exact v.safe
    · exact v.target
  exact (A.fill pin).machine spec s fast

#print axioms machine
end Pairs
end FiniteDrawing.Compile.Indexed
