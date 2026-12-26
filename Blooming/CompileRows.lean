import CompileLocal
namespace FiniteDrawing.Compile.Serial
open Complexity ConvexUnfolding SectionE.RegisteredPairMaps
open Occurrence Bridge.Emit

def bySlot (faces slots chunk : Word → Word) := loop faces (loop slots chunk)
def byPair (faces chunk : Word → Word) := loop faces (loop (fun w => faces (firstWord w)) chunk)
def equalRows (faces slots : Word → Word) (u v : Word → Tri Word) :=
  bySlot faces slots (fun w => compare3 (u w) (v w))
def rigidRows (faces slots : Word → Word) (u v : Word → Tri Word) :=
  bySlot faces slots (loop (fun w => slots (firstWord w)) (rigid u v))

variable {faces slots chunk : Word → Word} {u v : Word → Tri Word}
theorem slot_poly (h : PolyTime faces) (s : PolyTime slots) (c : PolyTime chunk) :
    PolyTime (bySlot faces slots chunk) := loop_poly h (loop_poly s c)
theorem pair_polytime (h : PolyTime faces) (c : PolyTime chunk) :
    PolyTime (byPair faces chunk) := loop_poly h (loop_poly (h.comp firstWord_polyTime) c)
theorem eq_rows_poly (h : PolyTime faces) (s : PolyTime slots) (a : Fast3 u) (b : Fast3 v) :
    PolyTime (equalRows faces slots u v) := slot_poly h s (compare_poly a b)
theorem rig_rows_poly (h : PolyTime faces) (s : PolyTime slots) (a : Fast3 u) (b : Fast3 v) :
    PolyTime (rigidRows faces slots u v) :=
  slot_poly h s (loop_poly (s.comp firstWord_polyTime) (rigid_poly a b))

variable {w : Word} {x : Binary.File}
def Counts (faces slots : Word → Word) (w : Word) (x : Binary.File) :=
  faces w = ones x.length ∧ ∀ d : Face x, slots (addr w d.val) = ones (x.get d).length

def Reads (u : Word → Tri Word) (w : Word) (x : Binary.File) (a : Corners (V:=Wire x) x) :=
  ∀ (d : Face x) (i : Slot x d), u (addr (addr w d.val) i.val) = tripleBits (number x) (a d i)

theorem bySlot_ok (k : Counts faces slots w x) (g : ∀ d : Face x, Slot x d → QF (Wire x))
    (p : ∀ d i, chunk (addr (addr w d.val) i.val) = form (number x) (g d i)) :
    bySlot faces slots chunk w =
      form (number x) (allFin x.length fun d => allFin (x.get d).length (g d)) := by
  apply loop_ok _ _ _ _ _ k.1
  intro d
  exact loop_ok _ _ _ _ _ (k.2 d) (p d)

theorem byPair_ok (k : faces w = ones x.length) (g : Face x → Face x → QF (Wire x))
    (p : ∀ d i, chunk (addr (addr w d.val) i.val) = form (number x) (g d i)) :
    byPair faces chunk w = form (number x) (allFin x.length fun d => allFin x.length (g d)) := by
  apply loop_ok _ _ _ _ _ k
  intro d
  apply loop_ok _ _ _ _ _ _ (p d)
  simpa [addr] using k

variable {a b : Corners (V:=Wire x) x}
theorem eq_rows (k : Counts faces slots w x) (ha : Reads u w x a) (hb : Reads v w x b) :
    equalRows faces slots u v w = form (number x) (equalTest x b a) := by
  apply bySlot_ok k
  intro d i
  rw [ha d i,hb d i,compare_ok]

theorem rig_rows (k : Counts faces slots w x) (ha : Reads u w x a) (hb : Reads v w x b) :
    rigidRows faces slots u v w = form (number x) (rigidTest x b a) := by
  apply bySlot_ok k
  intro d i
  apply loop_ok (number x)
  · simpa [addr] using k.2 d
  intro j
  exact rigid_ok (number x) (ha d) (hb d) i j

#print axioms eq_rows
#print axioms rig_rows
#print axioms byPair_ok
#print axioms rig_rows_poly
end FiniteDrawing.Compile.Serial
