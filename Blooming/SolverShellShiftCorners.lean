import SolverShellShiftSupports

noncomputable section
namespace FreeNet.Distributed.Twelve.Strip
open SaddlePolygon SaddlePolygon.Boundary
set_option maxHeartbeats 350000

variable {J : Type} {r : ℝ} (D : Strip r J)

theorem sample_on_outline {P : D.Polygon} (e : P.G = D.samples)
    {x : Point} (hx : x ∈ P.G) : x ∈ P.poly.verts := by
  rcases P.original x hx with rfl|rfl|⟨j,hj,t,_,_,rfl⟩
  · exact P.left ▸ P.edge.property
  · exact P.right ▸ (P.poly.next P.edge).property
  obtain ⟨a,b,h,s⟩ := D.sampled_support hj
  have ne : D.dot j a ≠ D.dot j b := fun u => h.ne (congrArg Prod.fst u)
  have ok : ∀ i : P.poly.Vertex, D.OnLine j a b i.val := fun i =>
    s _ (e ▸ P.subset i.property)
  have mem := subset_convexHull ℝ (P.G : Set Point) (show D.dot j t ∈ (P.G : Set Point) from hx)
  rcases s _ (e ▸ hx) with u|u|u
  · rw [u] at mem ⊢
    exact P.poly.recover mem ne (D.residual j) (D.residual_on _ _) (D.residual_on _ _)
      (D.residual_mix j) ok
  · rw [u] at mem ⊢
    exact P.poly.recover mem ne.symm (D.residual j) (D.residual_on _ _) (D.residual_on _ _)
      (D.residual_mix j) (fun i => by rw [or_left_comm]; exact ok i)
  · exact (u.ne' (D.residual_on _ _)).elim

theorem all_corners {P : D.Polygon} (e : P.G = D.samples) :
    P.poly.verts = D.samples := by
  rw [← e]
  exact Finset.Subset.antisymm P.subset (fun _ hx => D.sample_on_outline e hx)

theorem sampled_corners : D.sampledPolygon.poly.verts = D.samples :=
  D.all_corners D.sampled_exact

#print axioms sampled_corners
end FreeNet.Distributed.Twelve.Strip
