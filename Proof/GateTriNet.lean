import GateShape

noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open TriangleTree TriangleTree.SmallTest SaddleShell FiniteDrawing
open scoped Classical
set_option maxHeartbeats 200000
variable {α : Type} {D : Data α}

theorem hinge_of_genuine (g : Drawing.Genuine D) (i j : α) :
    hinge D i j ↔ Drawing.adjacent D i j := by
  constructor
  · rintro ⟨h,w⟩
    obtain ⟨p,u,q,v,e⟩ := Finset.one_lt_card.mp w
    have m {x} (f : x ∈ targets D i ∩ targets D j) :
        x ∈ Drawing.outline D i ∩ Drawing.outline D j := by
      obtain ⟨a,b⟩ := Finset.mem_inter.mp f
      obtain ⟨r,t,rfl⟩ := Finset.mem_image.mp a
      obtain ⟨s,y,z⟩ := Finset.mem_image.mp b
      exact ⟨Drawing.to_outline t,z ▸ Drawing.to_outline y⟩
    exact ⟨h,p,q,e,m u,m v⟩
  intro h
  obtain ⟨n,p,q,d,⟨v,w⟩,⟨a,b⟩⟩ := g.hinge_iff.mp h
  refine ⟨n,Finset.one_lt_card.mpr ⟨p.2,?_,q.2,?_,?_⟩⟩
  · exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ v,Finset.mem_image_of_mem _ w⟩
  · exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ a,Finset.mem_image_of_mem _ b⟩
  exact fun e => d (g.pins i j p v q b e).1

theorem net_of_genuine (g : Drawing.Genuine D) : Net D := by
  have a : hinge D = Drawing.adjacent D :=
    funext fun i => funext fun j => propext (hinge_of_genuine g i j)
  refine ⟨by rw [a]; exact g.connected,by rw [a];exact g.acyclic,?_⟩
  intro i j p h q k e
  unfold held
  rw [a]
  exact g.pins i j p h q k e

#print axioms net_of_genuine
end ContinuousBlooming.Drawings.Integer.Gate
end
