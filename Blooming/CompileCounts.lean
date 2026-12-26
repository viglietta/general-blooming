import CompileAccess
import Bridge.EmitTarget

namespace FiniteDrawing.Compile.Indexed
open Complexity ConvexUnfolding Occurrence
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (nthWord nthWord_polyTime nthWord_spec)
open Bridge.GateInit
open Bridge.Emit (ones_length size size_poly size_spec)
open Serial (Counts addr)

def faces : Word → Word := size
def slots (w : Word) : Word := size (nthWord w)
theorem faces_poly : PolyTime faces := size_poly
theorem slots_poly : PolyTime slots := size_poly.comp nthWord_polyTime

theorem lookup {α : Type} (f : α → Word) (l : List α) (i : Fin l.length) :
    nthWord (addr (Binary.pack f l) i.val) = f (l.get i) := by
  rw [addr,Binary.pack,nthWord_spec,ones_length,List.getD_eq_getElem?_getD,
    List.getElem?_map,List.getElem?_eq_getElem i.isLt]
  rfl

theorem row (x : Binary.File) (d : Face x) :
    nthWord (addr (Binary.code x) d.val) = Binary.pack Binary.encodeSample (x.get d) :=
  lookup _ _ d

theorem counts (x : Binary.File) : Counts faces slots (Binary.code x) x := by
  constructor
  · rw [faces,Binary.code,Binary.pack,size_spec,List.length_map]
  intro d
  rw [slots,row,Binary.pack,size_spec,List.length_map]

def sample (w : Word) := nthWord (pairWords (nthWord (firstWord w)) (secondWord w))
theorem sample_poly : PolyTime sample :=
  nthWord_polyTime.comp (pair_poly (nthWord_polyTime.comp firstWord_polyTime) secondWord_polyTime)

theorem sample_ok (x : Binary.File) (d : Face x) (i : Slot x d) :
    sample (addr (addr (Binary.code x) d.val) i.val) =
      Binary.encodeSample ((x.get d).get i) := by
  rw [sample,addr,firstWord_pair,secondWord_pair,row]
  exact lookup _ _ i

def endpoint (t : Bool) (w : Word) :=
  if t then secondWord (sample w) else firstWord (sample w)
theorem endpoint_poly (t : Bool) : PolyTime (endpoint t) := by
  cases t
  · exact firstWord_polyTime.comp sample_poly
  · exact secondWord_polyTime.comp sample_poly

theorem endpoint_ok (x : Binary.File) (d : Face x) (i : Slot x d) (t : Bool) :
    endpoint t (addr (addr (Binary.code x) d.val) i.val) =
      Binary.encodeVec (entry x d i t) := by
  cases t <;> simp [endpoint,sample_ok,Binary.encodeSample,entry]

def coordinate (t : Bool) (k : Axis) (w : Word) :=
  let v := endpoint t w
  match k with
  | .x => firstWord v
  | .y => firstWord (secondWord v)
  | .z => secondWord (secondWord v)

theorem coordinate_poly (t : Bool) (k : Axis) : PolyTime (coordinate t k) := by
  cases k
  · exact firstWord_polyTime.comp (endpoint_poly t)
  · exact firstWord_polyTime.comp (secondWord_polyTime.comp (endpoint_poly t))
  · exact secondWord_polyTime.comp (secondWord_polyTime.comp (endpoint_poly t))

theorem coordinate_ok (x : Binary.File) (d : Face x) (i : Slot x d) (t : Bool) (k : Axis) :
    coordinate t k (addr (addr (Binary.code x) d.val) i.val) = (expr x d i t k).code := by
  cases k <;> simp [coordinate,endpoint_ok,Binary.encodeVec,expr]

#print axioms counts
#print axioms faces_poly
#print axioms slots_poly
#print axioms coordinate_ok
#print axioms coordinate_poly
end FiniteDrawing.Compile.Indexed
