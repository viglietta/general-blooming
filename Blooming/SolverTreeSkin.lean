import SolverTreePorts
import SolverTreeJacket
import SolverTreeRear

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

open Book Book.Clear.Order.Layout Book.Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096

namespace Cover
variable {k : ℕ} (I : SingleCut.Instance k)

abbrev Skin := Rim.Panel (Tag I) (Outer I)

def hinges : Rooted (Skin I) := Rim.jacket (drawing I) (rear I) (select I)

theorem size : Fintype.card (Skin I) = 4 * Fintype.card (Tag I) + 4 := by
  unfold Skin
  rw [Rim.count,extra_count]
  omega

theorem spanning :
    (∀ i j, ReflTransGen (hinges I).adj i j) ∧
    (∀ f : ℕ → Skin I, (∀ i, (hinges I).adj (f i) (f (i+1))) →
      ∃ i, f i = f (i+2)) := ⟨(hinges I).connected,(hinges I).acyclic⟩

theorem mirrored (i j : Tag I) :
    (hinges I).adj (Rim.bottom i) (Rim.bottom j) ↔
      (hinges I).adj (Rim.top i) (Rim.top j) := by
  simp only [Rooted.adj,hinges,Rim.top_step,Rim.bottom_step]
  exact identical I i j

theorem positions (p : Outer I) :
    (hinges I).step (Rim.strip p 1) (Rim.strip p 0) ∧
    (hinges I).step (Rim.strip p 0) (.inl (Rim.port (select I p))) :=
  Rim.branch (drawing I) (rear I) (select I) p

#print axioms spanning
#print axioms size
#print axioms mirrored
#print axioms positions
end Cover
end
end TriangleTree.Growth
