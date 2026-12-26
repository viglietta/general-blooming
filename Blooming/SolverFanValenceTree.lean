import SolverFanValenceColors
import SolverFanValenceAssign

noncomputable section
namespace TriangleTree.Growth.Valence
open Set
open scoped Classical
set_option maxHeartbeats 325000
set_option maxRecDepth 4096
variable {α β κ ι : Type}

open Book.Jacket Book.Jacket.Casing Book.Clear.Order.Layout
open Blade.Joint (Corner)
open Fill (hubs rays)
variable {n : ℕ}

open Book Book.Output Cover Ports
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {k : ℕ} (I : SingleCut.Instance k)

theorem links (d e : Block I) (w : d ≠ e) : (sector I d).touch (sector I e) := by
  rcases d with (_|i)|(_|j) <;> rcases e with (_|p)|(_|colT)
  · exact (w rfl).elim
  · exact row_overlap I p
  · exact spine_overlap I
  · exact fun _ h => (col_disjoint I colT h.2 h.1).elim
  · exact (row_overlap I i).symm
  · exact fun _ h => (w (congrArg Sum.inl (congrArg some (row_unique I h.1 h.2)))).elim
  · exact fun _ h => (row_disjoint I i h.1 h.2).elim
  · exact fun _ h => (blade_disjoint I i colT h.1 h.2).elim
  · exact (spine_overlap I).symm
  · exact fun _ h => (row_disjoint I p h.2 h.1).elim
  · exact (w rfl).elim
  · exact col_overlap I colT
  · exact fun _ h => (col_disjoint I j h.1 h.2).elim
  · exact fun _ h => (blade_disjoint I p j h.2 h.1).elim
  · exact (col_overlap I j).symm
  exact fun _ h => (w (congrArg Sum.inr (congrArg some (col_unique I h.1 h.2)))).elim

theorem complete : Clean (inventory I) :=
  Panel.install (sector I) (inventory I) (two_zones I) (links I) (assigned I)

theorem no_third : (net I).Unbranched := by
  have t : Clean (net I).corners := clean (complete I) (select I)
  intro i j k x y e p q r s l
  exact (t x y e i j k ⟨p.1,q.1⟩ ⟨p.2,q.2⟩ ⟨r,s⟩).resolve_left l

theorem induced {i j : Skin I} :
    (hinges I).adj i j ↔ i ≠ j ∧ edge (range (cutIDs I i)) (range (cutIDs I j)) := by
  rw [← Cover.actual I i,← Cover.actual I j]
  exact (net I).adjacency (no_third I)

theorem tree :
    let A := fun i j => i ≠ j ∧ edge (range (cutIDs I i)) (range (cutIDs I j))
    (∀ i j, Relation.ReflTransGen A i j) ∧
    (∀ f : ℕ → Skin I, (∀ i, A (f i) (f (i+1))) → ∃ i, f i = f (i+2)) := by
  have e : (fun i j => i ≠ j ∧ edge (range (cutIDs I i)) (range (cutIDs I j))) =
      (hinges I).adj := funext fun _ => funext fun _ => propext (induced I).symm
  dsimp only
  rw [e]
  exact ⟨(spanning I).1,fun f g => (spanning I).2 f (fun i => (induced I).mpr (g i))⟩

#print axioms no_third
#print axioms induced
#print axioms tree
end TriangleTree.Growth.Valence
