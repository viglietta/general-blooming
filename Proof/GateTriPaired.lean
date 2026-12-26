import GateTriEach

noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate.Tri
open TriangleTree TriangleTree.SmallTest
open TriangleTree.Book TriangleTree.Book.Jacket TriangleTree.Book.Jacket.Repaired
open TriangleTree.Growth TriangleTree.Growth.Cover TriangleTree.Growth.Valence
open Set Relation Output Casing
open SaddleShell FiniteDrawing
open scoped Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
variable {k : ℕ} (I : SingleCut.Instance k)

theorem same_cap (r : Bool) (x y : Identifier I) (a : Tag I) :
    (if hits (faceSet I) (r,x) (r,y) (cap I false a) then 1 else 0) +
    (if hits (faceSet I) (r,x) (r,y) (cap I true a) then 1 else 0) =
      if hits (ids I) x y a then 1 else 0 := by
  cases r <;> simp only [hits,at_cap,Bool.false_eq_true,Bool.true_eq_false,
    true_and,false_and,↓reduceIte,zero_add,add_zero] <;> congr 1

theorem same_level (r : Bool) {x y : Identifier I} (d : x ≠ y) :
    (group (faceSet I) (r,x) (r,y)).card = (group (Sum.elim (ids I) (rims I)) x y).card := by
  rw [bisum,group,group,group,Finset.card_filter,Finset.card_filter,Finset.card_filter,sums]
  congr 1
  · exact Finset.sum_congr rfl (fun a _ => same_cap I r x y a)
  exact Finset.sum_congr rfl (fun p _ => flat_each I p r d)

theorem other_cap (r : Bool) (x y : Identifier I) (a : Tag I) :
    (if hits (faceSet I) (r,x) (!r,y) (cap I false a) then 1 else 0) +
    (if hits (faceSet I) (r,x) (!r,y) (cap I true a) then 1 else 0) = 0 := by
  cases r <;> simp [hits,at_cap]

theorem cross_level (r : Bool) (x y : Identifier I) :
    (group (faceSet I) (r,x) (!r,y)).card =
      ∑ p : Wall I, ((if hits (faceSet I) (r,x) (!r,y) (wall I p 0) then 1 else 0) +
        (if hits (faceSet I) (r,x) (!r,y) (wall I p 1) then 1 else 0)) := by
  rw [group,Finset.card_filter,sums]
  exact (add_eq_right.mpr (Finset.sum_eq_zero (fun a _ => other_cap I r x y a)))

theorem upright (r : Bool) (x : Identifier I) :
    (group (faceSet I) (r,x) (!r,x)).card = 2 := by
  refine Eq.trans ?_ ((census_sheet I).double x)
  rw [cross_level,block,Finset.card_filter]
  exact Finset.sum_congr rfl (fun p _ => upright_each I p r x)

theorem incl_iff {x y : Identifier I} (d : x ≠ y) {p : Wall I}
    (h : hits (rims I) x y p) : rims I p = {x,y} := by
  have w : ({x,y} : Set (Identifier I)) ⊆ rims I p := by
    rintro _ (rfl|rfl)
    · exact h.1
    exact h.2
  apply Set.toFinset_inj.mp
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a h₁; exact Set.mem_toFinset.mpr (w (Set.mem_toFinset.mp h₁))
  rw [(census_sheet I).ends]
  simp [d]

theorem diagonal (r : Bool) {x y : Identifier I} (d : x ≠ y) :
    (group (faceSet I) (r,x) (!r,y)).card = 0 ∨
      (group (faceSet I) (r,x) (!r,y)).card = 2 := by
  let P := fun p : Wall I => hits (faceSet I) (r,x) (!r,y) (wall I p 0)
  let S := Finset.univ.filter P
  have z : S.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    have m := incl_iff I d (projected I a r (Finset.mem_filter.mp ha).2)
    have n := incl_iff I d (projected I b r (Finset.mem_filter.mp hb).2)
    exact only_side I (m.trans n.symm).le
  have w : (group (faceSet I) (r,x) (!r,y)).card = S.card + S.card := by
    unfold S
    rw [cross_level,Finset.card_filter,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro p _
    rw [←across_each I p r d]
  omega

theorem parallel (r : Bool) {x y : Identifier I} (d : x ≠ y) :
    (group (faceSet I) (r,x) (r,y)).card = 0 ∨
      (group (faceSet I) (r,x) (r,y)).card = 2 := by
  rw [same_level I r d]
  by_cases z : ∃ i, hits (ids I) x y i
  · obtain ⟨i,h⟩ := z
    exact .inr ((census_sheet I).saturated d h)
  left
  rw [Finset.card_eq_zero]
  refine Finset.eq_empty_of_forall_notMem ?_
  intro v hv
  have e := mem_group.mp hv
  apply z
  cases v with
  | inl a => exact ⟨a,e⟩
  | inr p =>
    obtain ⟨a,g⟩ := (census_sheet I).seats p
    exact ⟨a,g e.1,g e.2⟩

theorem paired {p q : Site I} (d : p ≠ q) {i : Skin I} (h : hits (faceSet I) p q i) :
    (group (faceSet I) p q).card = 2 := by
  have w : 0 < (group (faceSet I) p q).card := Finset.card_pos.mpr ⟨i,mem_group.mpr h⟩
  rcases p with ⟨r,x⟩
  rcases q with ⟨s,y⟩
  by_cases a : s = r
  · subst s
    exact (parallel I r (x:=x) (y:=y) (by grind)).resolve_left w.ne'
  obtain rfl : s = !r := by cases s <;> cases r <;> simp_all
  by_cases e : x = y
  · subst y; exact upright I r x
  exact (diagonal I r e).resolve_left w.ne'

#print axioms paired
end ContinuousBlooming.Drawings.Integer.Gate.Tri
end
