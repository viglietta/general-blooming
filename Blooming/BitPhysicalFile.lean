import BitPhysicalDecode
import FiniteDrawingBinary

namespace FreeNet.Physical.Drawing
open FiniteDrawing.Binary Complexity ConvexUnfolding
open SectionF.RegisteredListFold (encodeList pairWords_ne_nil)

def parseVec := readPair Formula.decode (readPair Formula.decode Formula.decode)
def parseSample := readPair parseVec parseVec

theorem vec_ok (v : Vec) : parseVec (encodeVec v) = some v :=
  readPair_ok (Formula.round_trip v.1)
    (readPair_ok (Formula.round_trip v.2.1) (Formula.round_trip v.2.2))

theorem sample_ok (s : Sample) : parseSample (encodeSample s) = some s :=
  readPair_ok (vec_ok s.1) (vec_ok s.2)

variable {α : Type} {f : α → Word} {g : Word → Option α}

def parseList (g : Word → Option α) : ℕ → Word → Option (List α)
  | 0, _ => none
  | k+1, w =>
    if w = [] then some [] else
      (readPair g (parseList g k) w).map fun p => p.1 :: p.2

theorem parseList_ok (h : ∀ x, g (f x) = some x) (xs : List α) {k : ℕ}
    (l : (pack f xs).length < k) : parseList g k (pack f xs) = some xs := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => omega
    | succ k => simp [parseList,pack,encodeList]
  | cons x xs ih =>
    change (pairWords (f x) (pack f xs)).length < k at l
    rw [pairWords_length] at l
    cases k with
    | zero => omega
    | succ k =>
      change parseList g (k+1) (pairWords (f x) (pack f xs)) = _
      rw [parseList,ite_eq_right (pairWords_ne_nil _ _),
        readPair_ok (h x) (ih (k:=k) (by omega))]
      rfl

def parsePack (g : Word → Option α) (w : Word) := parseList g (w.length+1) w

theorem pack_ok (h : ∀ x, g (f x) = some x) (xs : List α) :
    parsePack g (pack f xs) = some xs :=
  parseList_ok h xs (Nat.lt_succ_self _)

def parseFile := parsePack (parsePack parseSample)
def decodeFile := verify code parseFile

theorem decode_iff (w : Word) (file : File) : decodeFile w = some file ↔ code file = w :=
  verify_iff (print := code) (parse := parseFile) (pack_ok (pack_ok sample_ok)) w file

theorem round_trip (file : File) : decodeFile (code file) = some file :=
  (decode_iff _ _).mpr rfl

theorem rejects (w : Word) : decodeFile w = none ↔ ¬ ∃ file : File, code file = w := by
  constructor
  · rintro h ⟨file,rfl⟩
    rw [round_trip] at h
    contradiction
  · intro h
    cases e : decodeFile w with
    | none => rfl
    | some file => exact (h ⟨file,(decode_iff _ _).mp e⟩).elim

#print axioms FreeNet.Physical.Drawing.decode_iff
#print axioms FreeNet.Physical.Drawing.rejects
end FreeNet.Physical.Drawing
