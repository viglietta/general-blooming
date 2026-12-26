import DividerSpineBlueprint

noncomputable section
namespace FreeNet.Distributed.Twelve.Scheme
open SaddleShell SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} (Z : Scheme I) (J : Tile I → Joint)

theorem support_list (p : DividerTree.Support (groups I)) :
    (Z.list J (.inl p)).length = Z.grade (.inl p) ∧
      ∀ k ∈ Z.list J (.inl p), ∃ y, k = Z.ready J (.inl y) := by
  cases p with
  | none =>
    change (Z.list J (root I)).length = _ ∧ ∀ k ∈ Z.list J (root I), _
    rw [list,Z.walk_root]
    exact ⟨rfl,by simp⟩
  | some g =>
    obtain ⟨s,i⟩ := g
    let w := DividerSpine.before s i
    have e : Z.link (.inl w) (.inl (some (s,i))) := ⟨s,i,rfl,rfl⟩
    have r := support_list w
    rw [Z.list_edge J e,List.length_cons,r.1,Z.rank e]
    constructor
    · rfl
    intro k hk
    rcases List.mem_cons.mp hk with a|a
    · exact ⟨_,a⟩
    exact r.2 k a
termination_by DividerTree.supportDepth p
decreasing_by exact (Z.rank e).le

theorem shallow_path {u σ : ℝ} (sm : ∀ i, 60 * (Z.grade i : ℝ) * σ ≤ 1)
    (s : σ ∈ UnitRange) (e : ∀ p, |(J (.inl p)).angle u-(J (.inl p)).start| ≤ σ)
    (i j : Tile I) (h : Z.link i j) : Shallow (Z.list J i) u := by
  rcases i with p|p
  · obtain ⟨hl,v⟩ := Z.support_list J p
    refine ⟨σ,s,by rw [hl]; exact sm _,?_⟩
    intro k hk
    obtain ⟨y,rfl⟩ := v k hk
    exact e y
  · exact False.elim h

#print axioms shallow_path
end FreeNet.Distributed.Twelve.Scheme
