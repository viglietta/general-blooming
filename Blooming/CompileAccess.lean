import CompileRows

namespace FiniteDrawing.Compile.Serial
open Occurrence Complexity SaddleShell Bridge.Emit FreeNet.Physical
open FreeNet.Physical.Drawing (decodeFile)

variable (x : Binary.File)
def pinPart (d : Face x) (j : Slot x d) : QF (Wire x) :=
  each [Axis.x,Axis.y,Axis.z] fun k =>
    each [false,true] fun t => pinTest (expr x d j t k) (fixedWire x d j k t)
variable {V : Type} (a b y : Corners (V:=V) x)
def keepPart (d e : Face x) : QF V :=
  bindSix fun p _ u v t _ =>
    imp (graphTest (a d) (b d) p t) (imp (graphTest (a e) (b e) p t)
      (imp (graphTest (a d) (y d) p u) (imp (graphTest (a e) (y e) p v) (agree u v))))
def safePart (r : ContactPolicy) (d e : Face x) : QF V :=
  bindSix fun p q u _ _ _ =>
    imp (graphTest (a d) (y d) p u) (imp (graphTest (a e) (y e) q u) (legalAt x a r d e p q))
def targetPart (d e : Face x) : QF V :=
  bindSix fun p q u v t s =>
    imp (graphTest (a d) (y d) p u) (imp (graphTest (a e) (y e) q v)
      (imp (graphTest (a d) (b d) p t) (imp (graphTest (a e) (b e) q s)
        (iffF (agree u v) (agree t s)))))

def link (t : Option Bool) (d : Face x) (i : Slot x d) (k : Axis) : Wire x :=
  match t with
  | none => moveWire x d i k
  | some b => fixedWire x d i k b (pinRoot (expr x d i b k))

structure Access where
  valid : Word → Word
  faces : Word → Word
  slots : Word → Word
  dimension : Word → Word
  index : Option Bool → Axis → Word → Word
  pin : Word → Word
  keep : Word → Word
  safe : Word → Word
  target : Word → Word

namespace Access
variable (A : Access)
structure Fast : Prop where
  valid : PolyTime A.valid
  faces : PolyTime A.faces
  slots : PolyTime A.slots
  dimension : PolyTime A.dimension
  index : ∀ t k, PolyTime (A.index t k)
  pin : PolyTime A.pin
  keep : PolyTime A.keep
  safe : PolyTime A.safe
  target : PolyTime A.target

def pairSpec (x : Binary.File) (f : Word → Word) (g : Face x → Face x → QF (Wire x)) :=
  ∀ d j, f (addr (addr (Binary.code x) d.val) j.val) = form (number x) (g d j)

structure Correct (r : ContactPolicy) : Prop where
  valid : ∀ w, (A.valid w).headD false = (decodeFile w).isSome
  counts : ∀ x, Counts A.faces A.slots (Binary.code x) x
  dim : ∀ x, A.dimension (Binary.code x) = ones (Compile.dimension x)
  index : ∀ x t k (d : Face x) (i : Slot x d),
    A.index t k (addr (addr (Binary.code x) d.val) i.val) = ones ((number x) (link x t d i k)).val
  pin : ∀ x (d : Face x) (i : Slot x d),
    A.pin (addr (addr (Binary.code x) d.val) i.val) = form (number x) (pinPart x d i)
  keep : ∀ x, pairSpec x A.keep (keepPart x (pinned x false) (pinned x true) (moving x))
  safe : ∀ x, pairSpec x A.safe (safePart x (pinned x false) (moving x) r)
  target : ∀ x, pairSpec x A.target (targetPart x (pinned x false) (pinned x true) (moving x))

def point (t : Option Bool) (w : Word) : Tri Word :=
  triple (fun k => one 1 (emitUnary (A.index t k w)))
theorem point_poly (h : A.Fast) (t) : Fast3 (A.point t) :=
  ⟨one_poly 1 (unary_poly.comp (h.index t .x)),one_poly 1 (unary_poly.comp (h.index t .y)),
    one_poly 1 (unary_poly.comp (h.index t .z))⟩

variable {r : ContactPolicy}
theorem point_ok (h : A.Correct r) (t : Option Bool) :
    Reads (A.point t) (Binary.code x) x (fun d i => triple (fun k => .var (link x t d i k))) := by
  intro d i
  simp only [point,triple,h.index,tripleBits,var]
theorem read_pin (h : A.Correct r) (t : Bool) :
    Reads (A.point (some t)) (Binary.code x) x (pinned x t) := point_ok x A h (some t)
theorem read_move (h : A.Correct r) :
    Reads (A.point none) (Binary.code x) x (moving x) := point_ok x A h none

end Access
end FiniteDrawing.Compile.Serial
