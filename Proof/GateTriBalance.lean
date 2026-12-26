import GateTriTally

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
variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] {s : ι → Set α} {b : κ → Set α}
    {T : Rooted ι}

structure Outline (T : Rooted ι) (s : ι → Set α) (b : κ → Set α) : Prop where
  mesh : Growth.Frame T s
  count : Fintype.card α = Fintype.card ι + 2
  total : Fintype.card κ = Fintype.card α
  ends : ∀ i, (b i).toFinset.card = 2
  seats : ∀ i, ∃ j, b i ⊆ s j
  two : Clean (Sum.elim s b)

namespace Outline
variable (o : Outline T s b)
include o

theorem local_bound (x y : α) :
    (if y = x then 0 else (group (Sum.elim s b) x y).card) ≤ if y ∈ nbr s x then 2 else 0 := by
  by_cases e : y = x
  · simp [e]
  have a := count_two (o.two x y (Ne.symm e))
  rw [ite_eq_right e]
  split
  · exact a
  rename_i z
  suffices group (Sum.elim s b) x y = ∅ by simp [this]
  apply Finset.eq_empty_of_forall_notMem
  intro i h
  apply z
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,?_⟩
  have g := mem_group.mp h
  cases i with
  | inl i => exact ⟨i,g⟩
  | inr i =>
    obtain ⟨j,f⟩ := o.seats i
    exact ⟨j,f g.1,f g.2⟩

theorem local_count (x : α) :
    (∑ y, if y = x then 0 else (group (Sum.elim s b) x y).card) =
      (block s x).card * 2 + (block b x).card := by
  have t := tally_group (s:=s) x 2 (fun i => by rw [Set.toFinset_card,(o.mesh.three i).size])
  have u := tally_group (s:=b) x 1 o.ends
  rw [mul_one] at u
  rw [←t,←u,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro y _
  by_cases e : y = x <;> simp [e,bisum]

theorem local_limit (x : α) :
    (∑ y, if y ∈ nbr s x then 2 else 0) ≤ (block s x).card * 2 + 2 := by
  have u := nbr_bound o.mesh o.count x
  rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
  omega

theorem at_most (x : α) : (block b x).card ≤ 2 := by
  have p := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => o.local_bound x y)
  rw [o.local_count] at p
  have g := o.local_limit x
  omega

theorem double (x : α) : (block b x).card = 2 := by
  refine (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ) (fun y _ => o.at_most y)).mp ?_ x (Finset.mem_univ _)
  rw [tally_block _ o.ends,o.total,Finset.sum_const,Finset.card_univ,smul_eq_mul]

theorem saturated {x y : α} (d : x ≠ y) {i : ι} (v : hits s x y i) :
    (group (Sum.elim s b) x y).card = 2 := by
  have a : y ∈ nbr s x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm d,i,v⟩
  have g := o.local_limit x
  have e := (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ) (fun y _ => o.local_bound x y)).mp
    (le_antisymm (Finset.sum_le_sum (fun y _ => o.local_bound x y))
      (by rw [o.local_count,o.double]; exact g)) y (Finset.mem_univ _)
  rwa [ite_eq_right (Ne.symm d),ite_eq_left a] at e

#print axioms saturated
end Outline
end ContinuousBlooming.Drawings.Integer.Gate.Tri
end
