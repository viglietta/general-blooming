import DividerPhaseCorner
import DividerMotionIncidenceComplete

noncomputable section
namespace FreeNet.Distributed.DividerTree.Slabs.Actual
open SaddleShell SaddleShell.DividerMotion Set
open scoped Classical

variable {q : ℕ} {B : Type} {μ t : ℝ} {m : B → Support q}
  {T : Tree (Panel q B) μ t} (X : Actual m T) (G : T.Physical)
  (h0 : T.Safe 0) (h1 : T.Safe 1) {d e : X.layout.Face}

def edge2 (p q : ℝ × ℝ) :=
  (fun u : ℝ => (1-u) • p + u • q) '' UnitRange

theorem edge_endpoints (p q : Point) :
    p ∈ (fun u => mix3 p q u) '' UnitRange ∧ q ∈ (fun u => mix3 p q u) '' UnitRange :=
  ⟨⟨0,⟨le_rfl,zero_le_one⟩,by simp [mix3]⟩,⟨1,⟨zero_le_one,le_rfl⟩,by simp [mix3]⟩⟩

include G h0 h1 in
theorem strict_edge (adj : X.layout.Adj d e) :
    ∃ x y, x ≠ y ∧ X.patch d ∩ X.patch e = edge2 x y ∧
      Convex ℝ (X.patch d \ {x}) ∧ Convex ℝ (X.patch e \ {x}) ∧
      Convex ℝ (X.patch d \ {y}) ∧ Convex ℝ (X.patch e \ {y}) := by
  have ne : d ≠ e := by
    rintro rfl
    exact X.layout.loopless _ adj
  have large : ¬(X.polygon d ∩ X.polygon e).Subsingleton := by
    obtain ⟨p,q,n,eq⟩ := (X.retained G h0 adj).1
    rw [eq]
    exact fun f => n (f (edge_endpoints p q).1 (edge_endpoints p q).2)
  rcases (X.incidence G h0 ne).2.2 with empty|⟨p,eq,_⟩|⟨p,q,n,eq,a,b,c,f,_⟩
  · exact (large (by rw [empty]; exact Set.subsingleton_empty)).elim
  · exact (large (by rw [eq]; exact Set.subsingleton_singleton)).elim
  have same {w} (hw : w ∈ X.polygon d) (hw' : w ∈ X.polygon e) : X.draw d w = X.draw e w :=
    (X.planar_exact h0 h1 hw hw').mpr
      ⟨rfl,.single ⟨adj,(X.contains w d).mp hw,(X.contains w e).mp hw'⟩⟩
  refine ⟨X.draw d p,X.draw d q,fun h => n (X.planar_injective h1 a.1 b.1 h),?_,
    X.extreme_draw h1 a,?_,X.extreme_draw h1 b,?_⟩
  · ext z
    constructor
    · rintro ⟨⟨w,hw,rfl⟩,⟨v,hv,g⟩⟩
      obtain ⟨rfl,_⟩ := (X.planar_exact h0 h1 hw hv).mp g.symm
      obtain ⟨u,hu,rfl⟩ := (show w ∈ (fun u => mix3 p q u) '' UnitRange by rw [← eq]; exact ⟨hw,hv⟩)
      exact ⟨u,hu,(X.planar_segment h1 a.1 b.1 hu).symm⟩
    rintro ⟨u,hu,rfl⟩
    have v : mix3 p q u ∈ X.polygon d ∩ X.polygon e := by rw [eq]; exact ⟨u,hu,rfl⟩
    have h := X.planar_segment h1 a.1 b.1 hu
    exact ⟨⟨_,v.1,h⟩,⟨_,v.2,(same v.1 v.2).symm.trans h⟩⟩
  · rw [same a.1 c.1]; exact X.extreme_draw h1 c
  · rw [same b.1 f.1]; exact X.extreme_draw h1 f

#print axioms strict_edge
end FreeNet.Distributed.DividerTree.Slabs.Actual
