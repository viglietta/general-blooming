import GateTransportShape
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate.Transport
open SaddleShell SaddleShell.ActualFaces SaddleShell.DividerMotion FiniteDrawing
open TriangleTree.Book.Jacket.Repaired (Frame)
open scoped Classical
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
variable {α β : Type} {D : Data α} {E : Data β}
    (U : Frame) (q : Same D (U.rows E))


theorem path {r : α → α → Prop} {s : β → β → Prop}
    (e : α ≃ β) (h : ∀ i j, s (e i) (e j) → r i j) {i j : α}
    (a : Relation.ReflTransGen s (e i) (e j)) : Relation.ReflTransGen r i j := by
  have u := TriangleTree.SmallTest.Drawing.walk (T:=r) e.symm
    (fun {m n} b => h (e.symm m) (e.symm n) (by simpa using b)) a
  simpa using u

include q in
theorem net (a : Net E) : Net D := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    exact path q.labels (fun u v => (hinge_iff U q u v).mpr) (a.connected _ _)
  · intro h f
    obtain ⟨i,g⟩ := a.tree (q.labels ∘ h) (fun i => (hinge_iff U q _ _).mp (f i))
    exact ⟨i,q.labels.injective g⟩
  intro i j p h w k e
  rw [q.records,Frame.rows] at h k
  obtain ⟨x,l,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨y,m,rfl⟩ := Finset.mem_image.mp k
  obtain ⟨rfl,g⟩ := a.pins _ _ _ l _ m (U.f.injective e)
  refine ⟨rfl,path q.labels ?_ g⟩
  intro u v a
  refine ⟨(hinge_iff U q _ _).mpr a.1,?_,?_⟩
  · rw [q.records,Frame.rows]
    exact Finset.mem_image_of_mem _ a.2.1
  rw [q.records,Frame.rows]
  exact Finset.mem_image_of_mem _ a.2.2

#print axioms net
end ContinuousBlooming.Drawings.Integer.Gate.Transport
end
