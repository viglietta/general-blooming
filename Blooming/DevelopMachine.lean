import DevelopPresentation
import Bridge.EmitRows

namespace ExplicitFile.Assembly
open Complexity ConvexUnfolding Bridge Bridge.GateInit
open Bridge.Emit (ones across across_poly range_spec head_poly tail_poly)
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg (mapWith_spec rangeW rangeW_polyTime)
open FiniteDrawing.Binary

def address (w : Word) (i : ℕ) := pairWords w (ones i)
def many (count emit : Word → Word) :=
  across emit (fun w => w) (fun w => rangeW (count w))

theorem many_poly {count emit : Word → Word} (c : PolyTime count) (e : PolyTime emit) :
    PolyTime (many count emit) :=
  across_poly e polyTime_id (rangeW_polyTime.comp c)

theorem many_spec {α : Type} (l : List α) (f : α → Word) (count emit : Word → Word) (w : Word)
    (c : count w = ones l.length)
    (e : ∀ i : Fin l.length, emit (address w i.val) = f (l.get i)) :
    many count emit w = encodeList (l.map f) := by
  rw [many,across,c,range_spec,mapWith_spec,List.map_map]
  apply congrArg encodeList
  apply List.ext_get
  · simp
  intro i h g
  have hi : i < l.length := by simpa using g
  simpa [List.get_eq_getElem,address] using e ⟨i,hi⟩

def signed (a : ℤ) : Word := decide (a < 0) :: Controller.field (a.natAbs.log2+1) a.natAbs
def cell (w : Word) : Word := [false] ++ [w.headD false] ++ pairWords w.tail (Controller.field 1 1)
theorem cell_ok (a : ℤ) : cell (signed a) = (literal a).code := rfl
theorem cell_poly : PolyTime cell :=
  cat_poly (cat_poly (const_poly [false]) (head_poly polyTime_id))
    (pair_poly (tail_poly polyTime_id) (const_poly _))

def tuple (a b c : Word) := pairWords (cell a) (pairWords (cell b) (cell c))

structure Access where
  faces : Word → Word
  samples : Word → Word
  get : Bool → Fin 3 → Word → Word

def Access.fast (A : Access) :=
  PolyTime A.faces ∧ PolyTime A.samples ∧ ∀ t j, PolyTime (A.get t j)

def Access.point (A : Access) (t : Bool) (w : Word) :=
  tuple (A.get t 0 w) (A.get t 1 w) (A.get t 2 w)
def Access.item (A : Access) (w : Word) := pairWords (A.point false w) (A.point true w)
def Access.run (A : Access) := many A.faces (many A.samples A.item)

variable (A : Access)
theorem point_poly (h : A.fast) (t : Bool) : PolyTime (A.point t) :=
  pair_poly (cell_poly.comp (h.2.2 t 0))
    (pair_poly (cell_poly.comp (h.2.2 t 1)) (cell_poly.comp (h.2.2 t 2)))

theorem run_poly (h : A.fast) : PolyTime A.run :=
  many_poly h.1 (many_poly h.2.1 (pair_poly (point_poly A h false) (point_poly A h true)))

def Access.reads (A : Access) (d : ℕ) (w : Word) (t : Bool) (p : Triple) :=
  A.get t 0 w = signed (scaled d p.1) ∧ A.get t 1 w = signed (scaled d p.2.1) ∧
  A.get t 2 w = signed (scaled d p.2.2)

def Access.correct (A : Access) (w : Word) (f : Mesh) :=
  A.faces w = ones f.length ∧ ∀ i : Fin f.length,
    A.samples (address w i.val) = ones (f.get i).length ∧
    ∀ j : Fin (f.get i).length,
    let u := address (address w i.val) j.val
    A.reads (common f) u false ((f.get i).get j).1 ∧
    A.reads (common f) u true ((f.get i).get j).2

theorem point_ok {w : Word} {t : Bool} {d : ℕ} {p : Triple} (h : A.reads d w t p) :
    A.point t w = encodeVec (vec d p) := by
  rw [Access.point,h.1,h.2.1,h.2.2]
  rfl

theorem run_ok {w : Word} {f : Mesh} (h : A.correct w f) :
    A.run w = code (make f) := by
  simp only [Access.run,FiniteDrawing.Binary.code,pack,make,List.map_map,Function.comp_def]
  apply many_spec f _ _ _ _ h.1
  intro i
  apply many_spec (f.get i) (fun e => encodeSample (pair (common f) e)) _ _ _ (h.2 i).1
  intro j
  obtain ⟨x,y⟩ := (h.2 i).2 j
  rw [Access.item,point_ok A x,point_ok A y]
  rfl

theorem writer_poly {f : Word → Mesh} (p : A.fast) (h : ∀ w, A.correct w (f w)) :
    PolyTime (fun w => code (make (f w))) :=
  polyTime_congr (fun w => run_ok A (h w)) (run_poly A p)

#print axioms many_poly
#print axioms cell_poly
#print axioms run_ok
#print axioms writer_poly
end ExplicitFile.Assembly
