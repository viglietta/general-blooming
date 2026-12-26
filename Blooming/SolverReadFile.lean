import CompileReduction
import SolverParse

namespace FiniteDrawing.Compile
open Complexity SaddleShell LeanCanny.Connectivity LeanCanny.ETR.Codec
open Bridge.Workspace Bridge.Emit
open FreeNet.Physical.Drawing (decodeFile round_trip)

variable (r : ContactPolicy) (t : Bool)

def wordInput (w : Word) : Input :=
  match decodeFile w with
  | none => .whole ⟨0,.falsum⟩
  | some x => .point (pointQuery x r t)

def wordSpace (w : Word) : Description :=
  match wordInput r t w with
  | .whole d => d
  | .point q => q.space

theorem wordInput_encode (w : Word) :
    (wordInput r t w).encode = compile r t w := by
  unfold wordInput compile
  cases decodeFile w <;> rfl

@[simp] theorem wordInput_code (x : Binary.File) :
    wordInput r t (Binary.code x) = .point (pointQuery x r t) := by
  rw [wordInput,round_trip]

@[simp] theorem wordSpace_code (x : Binary.File) :
    wordSpace r t (Binary.code x) = (pointQuery x r t).space := by
  rw [wordSpace,wordInput_code]

theorem wordSpace_wellFormed (w : Word) : (wordSpace r t w).WellFormed := by
  unfold wordSpace wordInput
  cases decodeFile w with
  | none => exact Nat.le_refl 0
  | some x => exact emitFormula_arity (number x) ((file x).space r t)

variable {X : Type} (s : X → Word)

theorem wordInput_space :
    Space s (fun x => (wordInput r t (s x)).toData.toBits) :=
  (Space.poly (compile_poly r t)).change fun x => (wordInput_encode r t (s x)).symm

theorem wordFormula_space :
    Space s (fun x => (wordSpace r t (s x)).formula.toData.toBits) := by
  apply ((wordInput_space r t s).childData 2).change
  intro x
  unfold wordSpace
  cases wordInput r t (s x) <;> rfl

theorem wordDimension_space :
    Space s (fun x => ones (wordSpace r t (s x)).dimension) := by
  apply ((wordInput_space r t s).childData 1).dataUnaryLength.change
  intro x
  unfold wordSpace
  cases wordInput r t (s x) <;> simp [Input.toData,unary]

theorem fileFormula_space :
    Space Binary.code (fun x => (pointQuery x r t).space.formula.toData.toBits) :=
  (wordFormula_space r t Binary.code).change fun x => by rw [wordSpace_code]

theorem fileDimension_space :
    Space Binary.code (fun x => ones (pointQuery x r t).space.dimension) :=
  (wordDimension_space r t Binary.code).change fun x => by rw [wordSpace_code]

theorem fileSource_space :
    Space Binary.code (fun x => (pointQuery x r t).source.toData.toBits) := by
  apply ((wordInput_space r t Binary.code).childData 3).change
  intro x
  rw [wordInput_code]
  rfl

theorem fileTarget_space :
    Space Binary.code (fun x => (pointQuery x r t).target.toData.toBits) := by
  apply ((wordInput_space r t Binary.code).childData 4).change
  intro x
  rw [wordInput_code]
  rfl

#print axioms wordFormula_space
#print axioms wordDimension_space
#print axioms fileSource_space
#print axioms fileTarget_space
end FiniteDrawing.Compile
