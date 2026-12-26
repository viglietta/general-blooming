import GateShellSeam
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

variable {R : Blueprint (Panel q B)} (g : R.Good μ η δ) (C : R.Complete)
    (s : g.tree.Safe 0) (X : Actual m g.tree)
    {i j : Panel q B} {r : Bool} {p : Point}
include s
theorem attached_at (e : R.edge i j) (h : ∃ d, IsCorner (X.polygon d) p)
    (l : p ∈ (g.tree.plate i).line (g.fit e).parent (level r)) : At X p := by
  apply seam X g.physical s (except e).2 (g.seam e) _ _ h l
  · intro b
    cases b
    · exact (g.positive _ _).mpr (R.pFree i j e false)
    exact (g.positive _ _).mpr (R.pFree i j e true)
  intro b
  cases b
  · exact (g.positive _ _).mpr (R.cFree i j e false)
  exact (g.positive _ _).mpr (R.cFree i j e true)

include C
theorem nonfree {k : (g.tree.plate i).Edge} (n : ¬0 < ((g.tree.plate i).K k).shift)
    (h : ∃ d, IsCorner (X.polygon d) p)
    (l : p ∈ (g.tree.plate i).line k (level r)) : At X p := by
  rcases g.matched C i k n with ⟨j,e,rfl⟩|⟨j,e,rfl⟩
  · exact attached_at g s X e h l
  apply attached_at g s X e h (r:=r)
  change p ∈ (g.plate i).line (g.fit e).child (level r) at l
  rw [←(g.seam e).common_reverse,Set.inter_comm,(g.seam e).common] at l
  exact l

theorem classified (p : Point) (h : ∃ d, IsCorner (X.polygon d) p) : At X p := by
  obtain ⟨d,u⟩ := h
  obtain ⟨r,j,k,n,hj,hk⟩ := Plate.Face.baseCorner (l:=(X.unpack d).2) (g.physical.sized _) u
  by_cases a : 0 < ((g.tree.plate (X.unpack d).1).K j).shift
  · by_cases b : 0 < ((g.tree.plate (X.unpack d).1).K k).shift
    · exact single X g.physical s n hj hk a b
    exact nonfree g C s X b ⟨d,u⟩ hk
  exact nonfree g C s X a ⟨d,u⟩ hj

theorem sphere [Fintype B] (D : Data X.layout.Face)
    (v : ∀ i p, p ∈ corners D i ↔ IsCorner (X.polygon i) p) : Sphere D := by
  have a := classified g C s X
  exact ⟨twice X g.physical s v a,pairs X v a,euler g X D C v (double X g.physical s v a)⟩

#print axioms sphere
end ContinuousBlooming.Drawings.Integer.Gate.Shell
end
