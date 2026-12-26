import SolverFanGapPacket

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Quilt
open FanSample.Deck (LinearTest constrained nonneg negative)
variable {α β : Type} {p : α → Point} {s t : Set α} {x y : Point}

def Exposed (p : α → Point) : Prop :=
  ∀ i, ∃ g, LinearTest g ∧ (∀ j, 0 ≤ g (p j)) ∧ (∀ j, g (p j) = 0 ↔ j = i)

def Share (s t : Set α) := ∃ i, i ∈ s ∧ i ∈ t

theorem Share.symm (a : Share s t) : Share t s := by
  obtain ⟨i,u,v⟩ := a
  exact ⟨i,v,u⟩

namespace Packet

theorem singleton (a : Packet p x s) (b : Packet p x t) (g : Exposed p)
    (u : s.Subsingleton) : Share s t := by
  obtain ⟨i,h⟩ := a.some
  obtain ⟨j,k⟩ := b.some
  obtain ⟨f,l,r,e⟩ := g i
  have w := b.split a l (fun j _ => r j) (fun v m => ((e v).mpr (u m h)).le)
  exact ⟨j,((e j).mp (w.1 j k)).symm ▸ h,k⟩

theorem three (a : Packet p x s) (b : Packet p x t) (g : Exposed p)
    (i j k : α) (u : s ⊆ {i,j,k}) (v : t ⊆ {i,j,k}) : Share s t := by
  by_cases r : s.Subsingleton
  · exact a.singleton b g r
  by_contra e
  apply e
  apply Share.symm
  apply b.singleton a g
  obtain ⟨x,hx,y,hy,ne⟩ := Set.not_subsingleton_iff.mp r
  intro d hd f hf
  have f1 : x ≠ d := fun eq => e ⟨x,hx,eq.symm ▸ hd⟩
  have f2 : x ≠ f := fun eq => e ⟨x,hx,eq.symm ▸ hf⟩
  have g1 : y ≠ d := fun eq => e ⟨y,hy,eq.symm ▸ hd⟩
  have g2 : y ≠ f := fun eq => e ⟨y,hy,eq.symm ▸ hf⟩
  have mx := u hx
  have my := u hy
  have md := v hd
  have mf := v hf
  simp only [mem_insert_iff,mem_singleton_iff] at mx my md mf
  grind

#print axioms three
end Packet
end Quilt
end TriangleTree.Book.Jacket
