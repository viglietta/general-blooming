import SolverPairedKeys
import SolverPairedWriter

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open SaddleShell SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

namespace Key
variable {μ t : ℝ} {A : Plate μ t}

def enum : (l : A.Face) → List (Key l)
  | .front => List.ofFn (fun j : A.Edge => .front j)
  | .back => List.ofFn (fun j : A.Edge => .back j)
  | .strip j h => [.strip j h false false,.strip j h false true,
                    .strip j h true false,.strip j h true true]

theorem listed {l : A.Face} (K : Key l) : K ∈ enum l := by
  cases K with
  | front j => exact List.mem_ofFn.mpr ⟨j,rfl⟩
  | back j => exact List.mem_ofFn.mpr ⟨j,rfl⟩
  | strip j h u p => cases u <;> cases p <;> simp [enum]

end Key

variable {n : ℕ} {I : SingleCut.Instance n} (B : Model I)
abbrev Label := Σ i, (B.g.tree.plate i).Face
abbrev Address (a : Label B) := Key a.2

def mark (a : Label B) (j : Address B a) : (B.g.tree.plate a.1).Mark :=
  j.material (B.g.corners a.1)
def start (a : Label B) (j : Address B a) := (mark B a j).openAt 1
def stop (a : Label B) (j : Address B a) := B.X.dock.net (i:=a.1) (mark B a j)

theorem address_count (a : Label B) : (Key.enum a.2).length ≤ 12 := by
  rcases a with ⟨i,l⟩
  cases l with
  | front => simpa only [Key.enum,List.length_ofFn] using B.counted i
  | back => simpa only [Key.enum,List.length_ofFn] using B.counted i
  | strip _ _ => simp [Key.enum]

theorem paired (a : Label B) (j : Address B a) :
    stop B a j = B.X.net (B.X.names a) (start B a j) :=
  (B.X.read_net (i:=a.1) (l:=a.2) (p:=mark B a j) (j.on (B.g.corners a.1))).symm

theorem positions (a : Label B) :
    vertices (B.X.polygon (B.X.names a)) = Set.range (start B a) := by
  change vertices (B.X.polygon (B.X.name a.1 a.2)) = _
  rw [B.X.polygon_name]
  exact Key.vertices_eq (B.g.corners a.1) (B.g.sized a.1) (fun _ => rfl)
    (fun _ => rfl) a.2

theorem coordinates (a : Label B) :
    ((Key.enum a.2).map (fun j => (start B a j,stop B a j))).toFinset =
      B.corners (B.X.names a) := by
  ext v
  rw [List.mem_toFinset,List.mem_map,B.pair,positions]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact ⟨⟨j,rfl⟩,paired B a j⟩
  · rintro ⟨⟨j,hj⟩,e⟩
    exact ⟨j,j.listed,Prod.ext hj ((paired B a j).trans (by rw [hj,e]))⟩

#print axioms address_count
#print axioms coordinates
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
