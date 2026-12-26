import GateTable
import GateLinks
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open SaddleShell FiniteDrawing
open Triangles (solid)
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

theorem small_links {α : Type} [Fintype α] {D : Data α}
    (h : Sphere D) (d : ∀ i, ∀ p ∈ corners D i, degree D p ≤ 5) : Links D := by
  intro i j p hi hj
  let V := Finset.univ.filter (fun i => p ∈ corners D i)
  let N := fun k => insert k (star D k p)
  have size (k) (hk : p ∈ corners D k) : (N k).card = 3 := by
    have t : k ∉ star D k p := fun e => (Finset.mem_filter.mp e).2.1.1 rfl
    rw [show N k = insert k (star D k p) from rfl,Finset.card_insert_of_notMem t,h.twice k p hk]
  have sub (k) (hk : p ∈ corners D k) : N k ⊆ V := by
    intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp hu with rfl|e
    · exact hk
    exact (Finset.mem_filter.mp e).2.2
  have cap : (N i ∪ N j).card ≤ 5 :=
    (Finset.card_le_card (Finset.union_subset (sub i hi) (sub j hj))).trans (d i p hi)
  have pos : 0 < (N i ∩ N j).card := by
    have c := Finset.card_union_add_card_inter (N i) (N j)
    rw [size i hi,size j hj] at c
    omega
  obtain ⟨k,hk⟩ := Finset.card_pos.mp pos
  obtain ⟨u,v⟩ := Finset.mem_inter.mp hk
  apply Relation.ReflTransGen.trans (b:=k)
  · rcases Finset.mem_insert.mp u with rfl|e
    · exact .refl
    obtain ⟨a,b⟩ := (Finset.mem_filter.mp e).2
    exact .single ⟨a,hi,b⟩
  rcases Finset.mem_insert.mp v with rfl|e
  · exact .refl
  obtain ⟨a,b⟩ := (Finset.mem_filter.mp e).2
  have eq : common D k j = common D j k := Finset.inter_comm _ _
  exact .single ⟨⟨a.1.symm,by rw [eq]; exact a.2⟩,b,hj⟩

theorem ConstructionData.bounded_links {f : File} (a : ConstructionData .bounded f) : Links (solid f) := by
  apply small_links a.closed
  intro i p hp
  have k := (a.listed i).2.2.2.2 p hp
  omega

#print axioms ConstructionData.bounded_links
end ContinuousBlooming.Drawings.Integer.Gate
end
