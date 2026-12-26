import GateShellFan
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate.Shell
open SaddleShell SaddleShell.DividerMotion FiniteDrawing
open FreeNet.Distributed.DividerTree (Panel Support)
open FreeNet.Distributed.DividerTree.Slabs (Edges Actual)
open scoped Classical
set_option maxHeartbeats 380000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {q : ℕ} {B : Type} {μ t η δ : ℝ} {m : B → Support q}

variable {A : Plate μ t} {j k : A.Edge} {r : Bool} {P : Point}

theorem long (S : SaddleShell.Panel.Sized A.K μ t) (j : A.Edge) (r : Bool) :
    ¬(A.line j (level r)).Subsingleton := by
  obtain ⟨P,Q,n,e⟩ := A.line_segment S j (level_in r)
  rw [e]
  exact fun h => n (h ⟨0,level_in false,by simp [mix3]⟩ ⟨1,level_in true,by simp [mix3]⟩)

theorem at_base (h : P ∈ A.line j (level r)) : P ∈ (A.base r).polygon := by
  rw [Plate.Face.polygon,A.base_region]
  obtain ⟨Q,⟨u,v⟩,rfl⟩ := h
  exact ⟨Q,⟨u.1,v⟩,rfl⟩

theorem crossing (n : j ≠ k)
    (hk : 0 < (A.K k).shift) (r : Bool) :
    (A.line j (level r) ∩ (Plate.Face.strip (A:=A) k hk).polygon).Subsingleton := by
  rintro _ ⟨⟨P,⟨u,m⟩,rfl⟩,⟨P',v,e⟩⟩ _ ⟨⟨Q,⟨w,l⟩,rfl⟩,⟨Q',z,f⟩⟩
  obtain rfl := A.physical_inj e
  obtain rfl := A.physical_inj f
  let C := A.F.corners
  have hd : (A.K j).det (A.K k) ≠ 0 := by
    rcases A.F.side_contact (C.l j) (C.r j) (C.distinct j) n u v with h|h
    · rw [h.1]
      exact abs_pos.mp (A.F.small.1.trans_le (C.l j).angle)
    rw [h.1]
    exact abs_pos.mp (A.F.small.1.trans_le (C.r j).angle)
  have eq := m.trans l.symm
  have a := u.2
  have b := v.2
  rw [eq] at a b
  obtain ⟨x,y⟩ := Side.unique hd (a.trans w.2.symm) (b.trans z.2.symm)
  exact congrArg A.physical (Prod.ext x (Prod.ext y eq))

theorem combined (n : j ≠ k) (a : P ∈ A.line j (level r)) (b : P ∈ A.line k (level r))
    (hj : 0 < (A.K j).shift) (hk : 0 < (A.K k).shift) :
    ¬((Plate.Face.strip (A:=A) j hj).polygon ∩ (Plate.Face.strip (A:=A) k hk).polygon).Subsingleton := by
  obtain ⟨Q,⟨u,_⟩,rfl⟩ := a
  obtain ⟨Q',⟨v,_⟩,e⟩ := b
  obtain rfl := A.physical_inj e
  let C := A.F.corners
  have ex : ∃ z : Bool, C.endpoint j k (level z) := by
    rcases A.F.side_contact (C.l j) (C.r j) (C.distinct j) n u v with h|h
    · exact ⟨false,.inl ⟨h.1,rfl⟩⟩
    exact ⟨true,.inr ⟨h.1,rfl⟩⟩
  obtain ⟨z,h⟩ := ex
  have both (w : Bool) : A.physical (C.edge j (level z) (level w)) ∈
      (Plate.Face.strip (A:=A) j hj).polygon ∩ (Plate.Face.strip (A:=A) k hk).polygon := by
    have m := C.edge_on A.F j (level_in z) (level_in w)
    have l := C.edge_endpoint A.F h (level_in w)
    exact ⟨⟨_,m,rfl⟩,⟨_,⟨m.1,l.2⟩,rfl⟩⟩
  intro d
  have l := A.physical_inj (d (both false) (both true))
  exact zero_ne_one (congrArg (fun x : Point => x.2.2) l)

end ContinuousBlooming.Drawings.Integer.Gate.Shell
end
