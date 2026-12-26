import GridIndexedLabels

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open Set Relation Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open Clear.Order.Layout (Tile)
open Blade.Joint (Corner)
open scoped Classical
set_option maxHeartbeats 640000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} (I : SingleCut.Instance k)

open SaddleMount SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open SaddleMount.TrianglePair SaddleMount.TrianglePair.Approx
open SaddleMount.TrianglePair.Wing (Hub)
open TriangleTree.Deform

open SaddleMount.TrianglePair.Wing.Zig (Panel)

theorem cross_rail (c d : Bool) (i j : ℕ) :
    rail I false c i ≠ rail I true d j := by
  let n := Fintype.card (A I)
  let m := Fintype.card (B I)
  have a : Clear.Order.Layout.rep .left n i ≤ 2*n+1 := Clear.Order.Layout.bound .left n i
  have b : Clear.Order.Layout.rep .right m j ≤ 2*m := Clear.Order.Layout.bound .right m j
  let x : LeftIndex I := Fill.index (2*n+3) (Clear.Order.Layout.rep .left n i)
  let y : RightIndex I := Fill.index (2*m+3) (Clear.Order.Layout.rep .right m j)
  have v : x.val ≤ 2*n+1 := (Fill.index_value (by omega)).trans_le a
  have w : y.val ≤ 2*m := (Fill.index_value (by omega)).trans_le b
  intro eq
  have f : leftID I x = rightID I y := (Prod.mk.inj eq).2
  unfold rightID at f
  dsimp only at f
  by_cases j : y.val < 2*m
  · rw [dite_eq_left j] at f
    cases f
  rw [dite_eq_right j,ite_eq_left (show y.val = 2*m by omega)] at f
  have e := congrArg Fin.val (leftID_inj I f)
  change x.val = 2*n+2 at e
  omega

theorem rail_eq {b d c u : Bool} {i j : ℕ} (hi : i ≤ count I b) (hj : j ≤ count I d)
    (h : rail I b c i = rail I d u j) :
    b = d ∧ c = u ∧ i = j := by
  cases b <;> cases d
  · exact ⟨rfl,unique_rail I _ hi hj h⟩
  · exact (cross_rail I _ _ _ _ h).elim
  · exact (cross_rail I _ _ _ _ h.symm).elim
  exact ⟨rfl,unique_rail I _ hi hj h⟩

variable {g : Points I} {K : ℕ} {n m : V}

def panels (g : Points I) (K : ℕ) (n m : V) (b : Bool) :=
  Wing.Zig.batch g K ((hub I).port g K n m b b) (paths I b)

def changes (g : Points I) (K : ℕ) (n m : V) (b : Bool) :=
  (panels I g K n m b).flatMap Panel.points

def merged (g : Points I) (K : ℕ) (n m : V) :=
  changes I g K n m false ++ changes I g K n m true

def skeleton (g : Points I) (K : ℕ) (n m : V) :=
  assign (eight I g K n) (merged I g K n m)

theorem from_rail {x : Site I} {b : Bool} (h : x ∈ (changes I g K n m b).map Prod.fst) :
    ∃ c j, 0 < j ∧ j < count I b ∧ x = rail I b c j :=
  Wing.Zig.key (n:=count I b) (r:=rail I b) h

theorem no_overwrite (g : Points I) (K : ℕ) (n m : V) :
    ((merged I g K n m).map Prod.fst).Nodup := by
  rw [merged,List.map_append,List.nodup_append]
  refine ⟨Wing.Zig.fresh _ _ _ (unique_rail I false),Wing.Zig.fresh _ _ _ (unique_rail I true),?_⟩
  intro x h y k
  obtain ⟨c,i,_,_,rfl⟩ := from_rail I h
  obtain ⟨d,j,_,_,rfl⟩ := from_rail I k
  exact cross_rail I _ _ _ _

theorem merge_points (g : Points I) (K : ℕ) (n m : V) (b : Bool) :
    ∀ x ∈ changes I g K n m b, x.2 = skeleton I g K n m x.1 := by
  intro x h
  apply assign_points _ (no_overwrite I g K n m)
  cases b
  · exact List.mem_append_left _ h
  exact List.mem_append_right _ h

theorem no_end {b c : Bool} {i : ℕ} (h : i = 0 ∨ i = count I b) :
    rail I b c i ∉ (merged I g K n m).map Prod.fst := by
  have u : i ≤ count I b := by omega
  have v (d : Bool) : rail I b c i ∉ (changes I g K n m d).map Prod.fst := by
    intro w
    obtain ⟨t,j,r,s,z⟩ := from_rail I w
    obtain ⟨rfl,_,rfl⟩ := rail_eq I u s.le z
    omega
  rw [merged,List.map_append,List.mem_append]
  exact not_or.mpr ⟨v false,v true⟩

theorem unchanged_end (g : Points I) (K : ℕ) (n m : V) {b c : Bool} {i : ℕ}
    (h : i = 0 ∨ i = count I b) :
    skeleton I g K n m (rail I b c i) = eight I g K n (rail I b c i) := by
  rcases assign_mem (g:=eight I g K n) (ps:=merged I g K n m) (rail I b c i) with v|v
  · exact v
  exact (no_end I (g:=g) (K:=K) (n:=n) (m:=m) h (List.mem_map_of_mem (f:=Prod.fst) v)).elim

theorem unchanged_marked (g : Points I) (K : ℕ) (n m : V) (x : Identifier I)
    (h : marked I x) (c : Bool) :
    skeleton I g K n m (c,x) = eight I g K n (c,x) := by
  have v (b : Bool) := unchanged_end I g K n m (b:=b) (c:=c) (.inr rfl)
  have w (b : Bool) := unchanged_end I g K n m (b:=b) (c:=c) (.inl rfl)
  simp only [(rail_ends I _ _).1] at v
  simp only [(rail_ends I _ _).2] at w
  obtain ⟨b,t⟩ := h
  have e : x = lowID I ∨ x = highID I ∨ x = westID I ∨ x = eastID I := by
    cases b
    · rw [left_labels] at t
      rcases t with rfl|rfl|rfl <;> simp
    rw [right_labels] at t
    rcases t with rfl|rfl|rfl <;> simp
  rcases e with rfl|rfl|rfl|rfl
  · exact v false
  · exact v true
  · exact w false
  exact w true

#print axioms unchanged_marked
end TriangleTree.Book.Jacket.Repaired
end
