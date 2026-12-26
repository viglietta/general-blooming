import LiteralCode
import SolverCoordinateMotion

namespace ContinuousBlooming.Drawings.Integer
open Complexity ConvexUnfolding FiniteDrawing FreeNet.Physical
open SaddleShell Bridge.TapeSpace Bridge.GateInit

def language (r : ContactPolicy) (s : Bool) : Language :=
  fun w => ∃ f : File, code f = w ∧ ∃ M : Motion (Binary.data (embed f)) r, s = true → M.Strict

theorem on_code (f : File) (r : ContactPolicy) (s : Bool) :
    language r s (code f) ↔ blooms r s (code f) := by
  constructor
  · rintro ⟨g,h,m⟩
    exact ⟨embed g,(Drawing.decode_iff _ _).mpr h,m⟩
  · rintro ⟨g,h,m⟩
    have q : g = embed f := Binary.injective ((Drawing.decode_iff _ _).mp h)
    subst g
    exact ⟨f,rfl,m⟩

theorem make_iff (x : ExplicitFile.Mesh) (r : ContactPolicy) (s : Bool) :
    language r s (Binary.code (ExplicitFile.make x)) ↔ blooms r s (Binary.code (ExplicitFile.make x)) := by
  rw [← code_ofMesh]
  exact on_code _ r s

theorem syntax_iff (w : Word) (r : ContactPolicy) (s : Bool) :
    language r s w ↔ (check w).headD false = true ∧ blooms r s w := by
  rw [check_spec w]
  constructor
  · rintro ⟨f,rfl,m⟩
    exact ⟨⟨f,rfl⟩,(on_code f r s).mp ⟨f,rfl,m⟩⟩
  · rintro ⟨⟨f,rfl⟩,h⟩
    exact (on_code f r s).mpr h

theorem reject (r : ContactPolicy) (s : Bool) : ¬ blooms r s [true] := by
  rintro ⟨f,h,_⟩
  have k := (Drawing.decode_iff _ _).mp h
  cases f with
  | nil => contradiction
  | cons row rest =>
    change pairWords (Binary.pack Binary.encodeSample row)
      (Binary.code rest) = [true] at k
    have m : false ∈ pairWords (Binary.pack Binary.encodeSample row) (Binary.code rest) := by
      simp [pairWords]
    rw [k] at m
    simp at m

def filterWord (w : Word) : Word := if (check w).headD false then w else [true]

theorem filter_poly : PolyTime filterWord := cond_poly check_poly polyTime_id (const_poly [true])

theorem reduction (r : ContactPolicy) (s : Bool) : PolyRed (language r s) (blooms r s) := by
  refine ⟨filterWord,filter_poly,fun w => ?_⟩
  rw [syntax_iff,filterWord]
  split <;> simp_all [reject]

theorem membership (r : ContactPolicy) (s : Bool) : InPSPACE (language r s) :=
  of_reduction (pspace_complete r s).1 (reduction r s)

#print axioms make_iff
#print axioms syntax_iff
#print axioms membership
end ContinuousBlooming.Drawings.Integer
