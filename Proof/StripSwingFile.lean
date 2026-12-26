import StripSwingEntry
import StripTopologyLabels
import PanelTime
noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open FreeNet.Distributed.Twelve.Hinge
open SaddleMount.Strip.Source (explicit_scale wire sourceBits sourceRadius)
open SaddleShell SaddleShell.DividerMotion
open SaddleMount.Strip.Positive (Setup)
open ShellScale (tiny tiny_pos tiny_anti tiny_le_one)
open scoped Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {j k : ℕ} {ε M : ℝ}

abbrev Name (J : SingleCut.Instance m) := (Bool × Tile J) ⊕ FreeSlot J

def names (J : SingleCut.Instance m) := Serial.list (Name J)

def dangling (i : Tile J) (e : Fin (sideCount J i)) :=
  decide (¬(i = Scheme.root J ∧ e.val = 0))

namespace Pattern.Coating
variable {P : Pattern J} (H : P.Coating k)

def face (b : Bool) (i : Tile J) :=
  List.ofFn (fun v : Fin (sideCount J i) => H.emit i (zeroSlot i) v false b)

def border (i : Tile J) (e : Fin (sideCount J i)) :=
  let f := H.emit i e
  let s := dangling i e
  [f e s false, f (step e) s false, f (step e) s true, f e s true]

def record : Name J → List ExplicitFile.Entry
  | .inl (b,i) => H.face b i
  | .inr ⟨i,e⟩ => H.border i e.val

def file := (names J).map H.record
def output := ContinuousBlooming.Drawings.Integer.ofMesh H.file

theorem count : H.output.length = (names J).length := by
  simp only [output,ContinuousBlooming.Drawings.Integer.ofMesh,file,List.length_map]

theorem sizes_bound (x : Name J) : 3 ≤ (H.record x).length ∧ (H.record x).length ≤ 12 := by
  rcases x with ⟨b,i⟩|⟨i,e⟩
  · simpa only [record,face,List.length_ofFn] using sizes J i
  simp [record,border]

#print axioms sizes_bound
end Pattern.Coating
end PairedInteger.Strip.Topology
end
