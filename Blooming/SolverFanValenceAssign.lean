import SolverFanValenceNames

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

theorem assignment (t : Record I) :
    ∃ p, ∃ j : (sector I p).Entry,
      (sector I p).ids j = inventory I t ∧ (sector I p).label j = t := by
  rcases t with t|(_|p)
  · obtain ⟨z,rfl⟩ : ∃ z, t = tag I z := ⟨piece I t,((numbering I).left_inv t).symm⟩
    rw [inventory,boundary,on_tag]
    rcases z with (⟨i,c⟩|⟨j,c⟩)|(i|j)
    · refine ⟨.inl (some i),show (row I i).Entry from Sum.inl c,?_,rfl⟩
      exact (range_comp (rowID I i) (Node.ray c)).symm
    · refine ⟨.inr (some j),show (col I j).Entry from Sum.inl c,?_,rfl⟩
      exact (range_comp (colID I j) (Node.ray c)).symm
    · refine ⟨.inl none,show (left I).Entry from Sum.inl i,?_,rfl⟩
      exact (range_comp (leftID I) (node (hubs .left (left_size I)) i)).symm
    refine ⟨.inr none,show (right I).Entry from Sum.inl j,?_,rfl⟩
    exact (range_comp (rightID I) (node (hubs .right (right_size I)) j)).symm
  · refine ⟨.inr none,show (right I).Entry from Sum.inr none,?_,rfl⟩
    exact (range_comp (rightID I) (endpoint (Border.bridge _))).symm
  rw [inventory,boundary,edge_range]
  rcases p with ((⟨i,c⟩|⟨j,c⟩)|(i|j))|(i|j)
  · refine ⟨.inl (some i),show (row I i).Entry from Sum.inr (some c),?_,rfl⟩
    exact (range_comp (rowID I i) (endpoint (Border.turn c))).symm
  · refine ⟨.inr (some j),show (col I j).Entry from Sum.inr (some c),?_,rfl⟩
    exact (range_comp (colID I j) (endpoint (Border.turn c))).symm
  · refine ⟨.inl (some i),show (row I i).Entry from Sum.inr none,?_,rfl⟩
    exact (range_comp (rowID I i) (endpoint (Fin.last _))).symm
  · refine ⟨.inr (some j),show (col I j).Entry from Sum.inr none,?_,rfl⟩
    exact (range_comp (colID I j) (endpoint (Fin.last _))).symm
  · refine ⟨.inl none,show (left I).Entry from Sum.inr i,?_,rfl⟩
    exact (range_comp (leftID I) (endpoint (Border.left i))).symm
  refine ⟨.inr none,show (right I).Entry from Sum.inr (some j),?_,rfl⟩
  exact (range_comp (rightID I) (endpoint (Border.right j))).symm

theorem assigned (x y : Identifier I) (t : Record I) (h : hits (inventory I) x y t) :
    ∃ p, (sector I p).has x y t := by
  obtain ⟨p,j,e,k⟩ := assignment I t
  refine ⟨p,j,?_,k⟩
  unfold hits
  rwa [e]

#print axioms assigned
end TriangleTree.Growth.Valence
