import DividerSpineBlueprint

noncomputable section
namespace FreeNet.Distributed.Twelve.Scheme.Joints
open SaddleShell SaddleShell.DividerMotion Build
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512
variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  {Z : Scheme I} {S : Scale I r D}

theorem complete (A : Z.Joints S) (i : Tile I) (e : (A.build.panel i).Edge)
    (h : A.build.hinge i e ≠ none) :
    (∃ j, ∃ a : A.build.edge i j, e = (A.build.pair i j a).i) ∨
    (∃ j, ∃ a : A.build.edge j i, e = (A.build.pair j i a).j) := by
  change Z.tag S (Front.finish Z S) i e ≠ none at h
  have hit : ∃ j, Z.hit S (Front.finish Z S) i e j := by
    by_contra no
    exact h (dite_eq_right no)
  obtain ⟨j,adj,f⟩ := hit
  rcases adj with a|a
  · refine .inl ⟨j,a,?_⟩
    rw [target,ite_eq_left a] at f
    exact Matched.foot_inj (Z.panelAt S (Front.finish Z S) i)
      (f.trans (Z.matched S (Front.finish Z S) a).1.choose_spec.symm)
  · refine .inr ⟨j,a,?_⟩
    rw [target,ite_eq_right (Z.link_asymm a)] at f
    exact Matched.foot_inj (Z.panelAt S (Front.finish Z S) i)
      (f.trans (Z.matched S (Front.finish Z S) a).2.choose_spec.symm)

#print axioms complete
end FreeNet.Distributed.Twelve.Scheme.Joints
