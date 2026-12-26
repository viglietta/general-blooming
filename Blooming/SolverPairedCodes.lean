import SolverPairedOrdinal
import SolverShellShiftRawHead
import DividerSpineBlueprint

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Scheme.Joints (parentEdge childEdge)
open DividerSpine (Sheet)
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  (Z : Scheme I) (S : Scale I r D)

abbrev faceAt (i : Tile I) := Z.sheet S (Front.finish Z S) i
abbrev originAt (i : Tile I) := Z.rawHead S (Front.finish Z S) i

def codesAt {i j : Tile I} (e : Z.link i j) : ℕ × ℕ :=
  (raw (faceAt Z S i) (originAt Z S i) (parentEdge Z S e),
   raw (faceAt Z S j) (originAt Z S j) (childEdge Z S e))

def codes (j : Tile I) :=
  if e : j ≠ Scheme.root I then codesAt Z S (Z.predecessor _ e).choose_spec else (0,0)

theorem codes_eq {i j : Tile I} (e : Z.link i j) :
    codes Z S j = codesAt Z S e := by
  have a := Z.child_ne e
  rw [codes,dite_eq_left a]
  obtain rfl := Z.link_unique e (Z.predecessor _ a).choose_spec
  rfl

theorem codes_root : codes Z S (.inl none) = (0,0) :=
  dite_eq_right (not_not.mpr rfl)

theorem codes_read {i j : Tile I} (e : Z.link i j)
    (a : (faceAt Z S i).outline.Vertex)
    (b : (faceAt Z S j).outline.Vertex)
    (l : parentEdge Z S e = (faceAt Z S i).number a)
    (m : childEdge Z S e = (faceAt Z S j).number b) :
    codes Z S j =
      ((faceAt Z S i).outline.ordinal (originAt Z S i) a,
       (faceAt Z S j).outline.ordinal (originAt Z S j) b) := by
  rw [codes_eq Z S e,codesAt,l,m,raw_number,raw_number]

#print axioms codes_eq
#print axioms codes_read
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
