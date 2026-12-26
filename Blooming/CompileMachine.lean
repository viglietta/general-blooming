import CompileAccess
import CompileSpace

namespace FiniteDrawing.Compile.Serial
open Occurrence Complexity SaddleShell Bridge.Emit Bridge.GateInit
open FreeNet.Physical.Drawing (decodeFile)
open LeanCanny.Connectivity LeanCanny.ETR.Codec

def query (d space start finish : Word) :=
  wrap ((unary 0).toBits ++ emitUnary d ++ space ++ start ++ finish)
theorem query_poly {d p a b : Word → Word} (m : PolyTime d) (h : PolyTime p) (i : PolyTime a)
    (j : PolyTime b) : PolyTime (fun w => query (d w) (p w) (a w) (b w)) :=
  wrap_poly (cat_poly (cat_poly (cat_poly (cat_poly (const_poly _) (unary_poly.comp m)) h) i) j)
theorem query_ok {V : Type} {n : ℕ} (e : V ≃ Fin n) (p a b : QF V) :
    query (ones n) (form e p) (form e a) (form e b) =
      (Input.point (emitQuery e p a b)).encode := by
  rw [query,unary_ok]
  simp [wrap,Input.encode,Input.toData,LeanCanny.Data.toBits_l,form,emitQuery]

namespace Access
variable (A : Access) {r : ContactPolicy}
def pinRows := bySlot A.faces A.slots A.pin
def same (t : Bool) := equalRows A.faces A.slots (A.point none) (A.point (some t))
def rig (t : Option Bool) := rigidRows A.faces A.slots (A.point t) (A.point (some false))
def ends (t : Bool) (w : Word) := two 4 (A.pinRows w) (A.same t w)
def test (s : Bool) (w : Word) :=
  let k := byPair A.faces A.keep w
  let a := byPair A.faces A.safe w
  let t := byPair A.faces A.target w
  if s then two 5 (A.same false w) (two 4 k (two 4 a t)) else two 4 k a
def space (s : Bool) (w : Word) := two 4 (A.pinRows w)
  (two 4 (A.rig (some true) w) (two 4 (A.rig none w) (A.test s w)))
def write (s : Bool) (w : Word) :=
  if (A.valid w).headD false then
    query (A.dimension w) (A.space s w) (A.ends false w) (A.ends true w)
  else (Input.whole ⟨0,.falsum⟩).encode

theorem write_poly (s : Bool) (h : A.Fast) : PolyTime (A.write s) := by
  have pin : PolyTime A.pinRows := slot_poly h.faces h.slots h.pin
  have same (t) : PolyTime (A.same t) :=
    eq_rows_poly h.faces h.slots (A.point_poly h _) (A.point_poly h _)
  have rigid (t) : PolyTime (A.rig t) :=
    rig_rows_poly h.faces h.slots (A.point_poly h _) (A.point_poly h _)
  have ends (t) : PolyTime (A.ends t) := two_poly 4 pin (same t)
  have rest : PolyTime (A.test s) := by
    have k := pair_polytime h.faces h.keep
    have a := pair_polytime h.faces h.safe
    have t := pair_polytime h.faces h.target
    cases s
    · exact two_poly 4 k a
    · exact two_poly 5 (same false) (two_poly 4 k (two_poly 4 a t))
  have sp : PolyTime (A.space s) :=
    two_poly 4 pin (two_poly 4 (rigid _) (two_poly 4 (rigid _) rest))
  exact cond_poly h.valid (query_poly h.dimension sp (ends _) (ends _)) (const_poly _)

variable (x : Binary.File) (h : A.Correct r)
include h
theorem pin_ok :
    A.pinRows (Binary.code x) = form (number x) (pins x) :=
  bySlot_ok (h.counts x) (pinPart x) (h.pin x)

theorem end_ok (t : Bool) :
    A.ends t (Binary.code x) = form (number x) ((file x).ends t) := by
  rw [ends,A.pin_ok x h,same,eq_rows (h.counts x) (read_move x A h) (read_pin x A h t),both]
  cases t <;> rfl

theorem space_ok (s : Bool) :
    A.space s (Binary.code x) = form (number x) ((file x).space r s) := by
  have k := byPair_ok (h.counts x).1 _ (h.keep x)
  have a := byPair_ok (h.counts x).1 _ (h.safe x)
  have t := byPair_ok (h.counts x).1 _ (h.target x)
  have u := read_pin x A h false
  have v := read_move x A h
  have c := h.counts x
  rw [space,A.pin_ok x h,rig,rig,rig_rows c (read_pin x A h true) u,rig_rows c v u]
  cases s
  · simp only [test,k,a,Bool.false_eq_true,ite_false,both]
    rfl
  · simp only [test,k,a,t,ite_true,same,eq_rows c v u,both,either]
    rfl

theorem write_ok (s : Bool) (w : Word) : A.write s w = compile r s w := by
  rw [write,h.valid,compile]
  cases e : decodeFile w with
  | none => rfl
  | some f =>
    rw [← (FreeNet.Physical.Drawing.decode_iff _ _).mp e]
    simp only [Option.isSome_some,ite_true,h.dim,A.space_ok _ h,A.end_ok _ h,query_ok]
    rfl

theorem machine (s : Bool) (p : A.Fast) : PolyTime (compile r s) :=
  polyTime_congr (A.write_ok h s) (A.write_poly s p)

#print axioms write_poly
#print axioms write_ok
#print axioms machine
end Access
end FiniteDrawing.Compile.Serial
