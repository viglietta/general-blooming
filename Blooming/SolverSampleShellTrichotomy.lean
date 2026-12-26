import SolverSampleShellEndpoints

noncomputable section
namespace TriangleTree.SmallTest.Drawing
open SaddleShell (Point)
open FiniteDrawing Relation Set
open Blade.Joint (starts)
open scoped Classical
set_option maxHeartbeats 240000

variable {D : Type} {F : FiniteDrawing.Data D} {i j : D} {p q : Point × Point}

def Contact (F : FiniteDrawing.Data D) (i j : D) :=
  Disjoint (outline F i) (outline F j) ∨
  (∃ p : Point × Point, p ∈ F i ∧ p ∈ F j ∧
    outline F i ∩ outline F j = {p.2} ∧ ReflTransGen (attached F p) i j) ∨
  (∃ p q : Point × Point, p ∈ F i ∧ p ∈ F j ∧ q ∈ F i ∧ q ∈ F j ∧
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧
    polygon F i ∩ polygon F j = segment ℝ p.1 q.1 ∧
    outline F i ∩ outline F j = segment ℝ p.2 q.2 ∧ adjacent F i j)

theorem Genuine.contact (w : Genuine F) (d : i ≠ j) : Contact F i j := by
  by_cases b : adjacent F i j
  · obtain ⟨_,p,q,e,⟨a,z⟩,⟨c,k⟩⟩ := w.hinge_iff.mp b
    obtain ⟨x,y,l,r⟩ := w.segment_pair d e a z c k
    exact .inr (.inr ⟨p,q,a,z,c,k,x,y,l,r,b⟩)
  rcases (outline F i ∩ outline F j).eq_empty_or_nonempty with h|⟨z,h⟩
  · exact .inl (Set.disjoint_iff_inter_eq_empty.mpr h)
  obtain ⟨p,rfl,l,r,t⟩ := w.off_edge d b h
  refine .inr (.inl ⟨p,l,r,?_,t⟩)
  exact Subset.antisymm (fun x a => Classical.byContradiction (fun m =>
    b ⟨d,x,p.2,m,a,h⟩)) (singleton_subset_iff.mpr h)

#print axioms Genuine.contact
end TriangleTree.SmallTest.Drawing
