import SolverFanBallIDs
import SolverSampleLayoutPairs

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Fill
open Clear.Order.Layout (Outside separate Tile)
open Casing (node)
open TriangleTree.Blade.Joint (Corner)
variable {n : ℕ} {ι : Type}

def Mesh.orderedSides (D : Mesh ι n) : Prop :=
  ∀ i j, i = j ∨ Outside (D.tile i) (D.tile j) ∨ Outside (D.tile j) (D.tile i)

theorem hubs_good (d : SaddleKin.Side) (h : 0 < n) : (hubs d h).orderedSides :=
  fun _ _ => separate _ _

theorem rays_good (h : 2 ≤ n) : (rays h).orderedSides := by
  intro i j
  simp only [Outside,rays]
  omega

theorem index_le {a b : ℕ} (h : a ≤ b) (v : b ≤ n) : index n a ≤ index n b := by
  rw [Fin.le_def,index_value (h.trans v),index_value v]
  exact h

theorem index_lt {a b : ℕ} (h : a < b) (v : b ≤ n) : index n a < index n b := by
  rw [Fin.lt_def,index_value (h.le.trans v),index_value v]
  exact h

namespace Mesh
variable (D : Mesh ι n) {i j : ι}

theorem arc_lt (i : ι) : node D i .apex < node D i .hi := by
  obtain ⟨a,b,c⟩ := D.ordered i
  exact index_lt (a.trans b) c

theorem in_arc (i : ι) (k : Corner) :
    node D i .apex ≤ node D i k ∧ node D i k ≤ node D i .hi := by
  obtain ⟨a,b,c⟩ := D.ordered i
  cases k
  · exact ⟨le_rfl,(D.arc_lt i).le⟩
  · exact ⟨index_le a.le (b.le.trans c),index_le b.le c⟩
  exact ⟨(D.arc_lt i).le,le_rfl⟩

theorem outside (e : Outside (D.tile i) (D.tile j)) (k : Corner) :
    node D i k ≤ node D j .apex ∨ node D j .hi ≤ node D i k := by
  obtain ⟨u,v,w⟩ := D.ordered j
  obtain ⟨a,b,c⟩ := D.ordered i
  have m := u.le.trans (v.le.trans w)
  cases k
  · exact e.1.imp (fun h => index_le h m) (fun h => index_le h (a.le.trans (b.le.trans c)))
  · exact e.2.1.imp (fun h => index_le h m) (fun h => index_le h (b.le.trans c))
  exact e.2.2.imp (fun h => index_le h m) (fun h => index_le h c)

#print axioms rays_good
#print axioms outside
end Mesh
end Fill
end TriangleTree.Book.Jacket
