import SolverFanValenceZones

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

def color : Block I → Bool
  | .inl none | .inr (some _) => false
  | .inr none | .inl (some _) => true

theorem monochrome {x : Identifier I} (u v : Block I)
    (a : x ∈ (sector I u).Zone) (b : x ∈ (sector I v).Zone)
    (e : color I u = color I v) : u = v := by
  rcases u with (_|i)|(_|j) <;> rcases v with (_|p)|(_|colT) <;>
    first | rfl | cases e
  · exact (col_disjoint I colT b a).elim
  · exact congrArg _ (congrArg some (row_unique I a b))
  · exact (row_disjoint I i a b).elim
  · exact (row_disjoint I p b a).elim
  · exact (col_disjoint I j a b).elim
  exact congrArg _ (congrArg some (col_unique I a b))

theorem two_zones (x : Identifier I) : Two (fun d => x ∈ (sector I d).Zone) := by
  intro i j k a b c
  have h (l r t : Bool) : l = r ∨ t = l ∨ t = r := by
    cases l <;> cases r <;> cases t <;> decide
  exact (h _ _ _).imp (monochrome I i j a b)
    (Or.imp (monochrome I k i c a) (monochrome I k j c b))

theorem row_overlap (i : A I) : (left I).touch (row I i) := by
  apply Panel.overlap (even (orderL I i)) 0 (no_even_left _) (gapB _)
  intro x m
  obtain ⟨j,rfl⟩ := m.2
  have a : rowID I i j ∈ range (leftID I) := m.1
  let k := (orderL I i).val
  have h : k < Fintype.card (A I) := (orderL I i).isLt
  have z : j.val = 0 ∨ j.val = 1 := by
    obtain ⟨_,t⟩ := a
    unfold rowID at t
    split_ifs at t <;> first | omega | cases t
  have v : j ∈ range (endpoint 0) := side_member (m:=rowTurns i+2) (a:=0) (by omega) z
  refine ⟨?_,?_⟩
  · rw [range_comp]
    unfold rowID
    split
    · exact mem_image_of_mem _ (side_member (i:=(⟨2*k,by omega⟩:LeftIndex I)) (a:=2*k) (by omega) (.inl rfl))
    split
    · exact mem_image_of_mem _ (side_member (i:=(⟨2*k+1,by omega⟩:LeftIndex I)) (a:=2*k) (by omega) (.inr rfl))
    omega
  rw [range_comp]
  exact mem_image_of_mem _ v

theorem col_overlap (i : B I) : (right I).touch (col I i) := by
  apply Panel.overlap (even (orderR I i)) 0 (no_even_right _) (gapB _)
  intro x m
  obtain ⟨j,rfl⟩ := m.2
  have a : colID I i j ∈ range (rightID I) := m.1
  let k := (orderR I i).val
  have h : k < Fintype.card (B I) := (orderR I i).isLt
  have z : j.val = 0 ∨ j.val = 1 := by
    obtain ⟨p,t⟩ := a
    unfold colID at t
    split_ifs at t <;> first | omega | exact (right_not_sample I _ _ t).elim
  have v : j ∈ range (endpoint 0) := side_member (m:=colTurns i+2) (a:=0) (by omega) z
  refine ⟨?_,?_⟩
  · rw [range_comp]
    unfold colID
    split
    · exact mem_image_of_mem _ (side_member (i:=(⟨2*k+1,by omega⟩:RightIndex I)) (a:=2*k) (by omega) (.inr rfl))
    split
    · exact mem_image_of_mem _ (side_member (i:=(⟨2*k,by omega⟩:RightIndex I)) (a:=2*k) (by omega) (.inl rfl))
    omega
  rw [range_comp]
  exact mem_image_of_mem _ v

theorem spine_overlap : (left I).touch (right I) := by
  apply Panel.overlap (spineL _) (spineR _) (gapL _) (gapR _)
  intro x m
  obtain ⟨i,rfl⟩ := m.1
  obtain ⟨j,e⟩ := m.2
  obtain ⟨a,b⟩ := spinal I e.symm
  rw [range_comp,range_comp]
  refine ⟨mem_image_of_mem _ (side_member (i:=i) (a:=2*Fintype.card (A I)+1) (by omega) a),?_⟩
  rw [← e]
  exact mem_image_of_mem _ (side_member (i:=j) (a:=2*Fintype.card (B I)) (by omega) b)

#print axioms two_zones
#print axioms spine_overlap
end TriangleTree.Growth.Valence
