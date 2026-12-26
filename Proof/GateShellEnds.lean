import GateShellSingle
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

variable {A : Plate μ t} {e : A.Edge} (E : A.Ends e)

def other (b : Bool) := if b then E.j else E.i

theorem other_ne (b : Bool) : e ≠ other E b := by
  cases b
  · exact E.a.different
  exact E.b.different

theorem other_on (b r : Bool) : OnSide A.K (other E b)
    (E.atP (level b) (level r)).1 (E.atP (level b) (level r)).2.1 (level r) := by
  refine ⟨(E.side (level_in b) (level_in r)).1,?_⟩
  cases b
  · simpa [other,level,Plate.Ends.atP] using (A.F.transported E.a (level_in r)).2.1
  simpa [other,level,Plate.Ends.atP] using (A.F.transported E.b (level_in r)).2.1

theorem other_strip (b r : Bool) (h : 0 < (A.K (other E b)).shift) :
    E.atWorld (level b) (level r) ∈ (Plate.Face.strip (A:=A) (other E b) h).polygon :=
  ⟨E.atP _ _,other_on E b r,rfl⟩

theorem on_line (b r : Bool) : E.atWorld (level b) (level r) ∈ A.line e (level r) :=
  ⟨E.atP _ _,⟨E.side (level_in b) (level_in r),rfl⟩,rfl⟩

theorem is_end {P : Point} {r : Bool} (a : P ∈ A.line e (level r))
    (c : IsCorner (A.base r).polygon P) :
    ∃ b : Bool, E.atWorld (level b) (level r) = P := by
  obtain ⟨Q,⟨u,v⟩,rfl⟩ := a
  obtain ⟨z,hz,w⟩ := E.covers u
  rw [v] at w
  have eq : E.atWorld z (level r) = A.physical Q := congrArg A.physical w.symm
  rcases hz.1.eq_or_lt with f|f
  · subst z
    exact ⟨false,eq⟩
  rcases hz.2.eq_or_lt with y|y
  · subst z
    exact ⟨true,eq⟩
  refine ⟨false,(c.2 _ (at_base (on_line E false r)) _ (at_base (on_line E true r)) z ⟨f,y⟩ ?_).1⟩
  rw [← eq, E.interpolate (level false), E.interpolate (level true),E.interpolate z]
  simp [mix3,level]

variable {M : Plate μ t} {J : Joint} (F : J.Fit A M)

theorem separate_parent (r : Bool) {k : M.Edge} (n : F.child ≠ k)
    (h : 0 < (M.K k).shift) :
    ((A.base r).polygon ∩ (Plate.Face.strip (A:=M) k h).polygon).Subsingleton := by
  apply FaceRing.shrink (crossing n h r)
  rw [Plate.Face.polygon,A.base_region]
  rintro _ ⟨⟨P,⟨u,v⟩,rfl⟩,⟨Q,w,h⟩⟩
  obtain ⟨_,d,l⟩ := F.closed u w.1 h.symm
  exact ⟨⟨Q,⟨d,l.symm.trans v⟩,h⟩,⟨Q,w,h⟩⟩

theorem separate_child (r : Bool) {k : A.Edge} (n : F.parent ≠ k)
    (h : 0 < (A.K k).shift) :
    ((M.base r).polygon ∩ (Plate.Face.strip (A:=A) k h).polygon).Subsingleton := by
  apply FaceRing.shrink (crossing n h r)
  rw [Plate.Face.polygon,M.base_region]
  rintro _ ⟨⟨P,⟨u,v⟩,rfl⟩,⟨Q,w,h⟩⟩
  obtain ⟨d,_,l⟩ := F.closed w.1 u h
  exact ⟨⟨Q,⟨d,l.trans v⟩,h⟩,⟨Q,w,h⟩⟩

end ContinuousBlooming.Drawings.Integer.Gate.Shell
end
