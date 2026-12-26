import PolygonBoundaryOrder

noncomputable section
namespace SaddlePolygon.Boundary.Outline
variable {K : Set Point} (P : Outline K)

def Inside (z : Point) := ∀ i : P.Vertex, 0 ≤ turn i.val (P.next i).val z

theorem support {z : Point} (hz : z ∈ K) : P.Inside z := by
  rw [← P.hull] at hz
  intro i
  let S := {p : Point | 0 ≤ turn i.val (P.next i).val p}
  have inc : (P.verts : Set Point) ⊆ S := by
    intro p hp
    let k : P.Vertex := ⟨p,hp⟩
    change 0 ≤ turn i.val (P.next i).val k.val
    by_cases h : i = k
    · rw [← h,turn1]
    by_cases g : P.next i = k
    · rw [← g,turn2]
    exact ((P.edge_next i).support k h g).le
  have cv : Convex ℝ S := by
    intro x hx y hy u v hu hv h
    change 0 ≤ turn i.val (P.next i).val (u • x + v • y)
    rw [turn_mix h]
    exact add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)
  exact convexHull_min inc cv hz

theorem fan (i : P.Vertex) {z : Point} (hz : P.Inside z) :
    ∃ b : P.Vertex, (∃ n : ℕ, P.next^[n] i = b) ∧ b ≠ i ∧ P.next b ≠ i ∧
      z ∈ convexHull ℝ ({i.val,b.val,(P.next b).val} : Set Point) := by
  classical
  let s := Finset.univ.filter fun b : P.Vertex =>
    (∃ n : ℕ, P.next^[n] i = b) ∧ b ≠ i ∧ b ≠ P.prev i ∧ 0 ≤ turn i.val b.val z
  have ne : s.Nonempty := ⟨P.next i,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,⟨1,rfl⟩,(P.edge_next i).diff.symm,(P.distinct i).symm,hz i⟩⟩
  have avoid : i ∉ s := fun h => (Finset.mem_filter.mp h).2.2.1 rfl
  obtain ⟨b,hb,last⟩ := P.lastOf i s ne avoid
  obtain ⟨⟨n,hn⟩,bi,bp,lo⟩ := (Finset.mem_filter.mp hb).2
  have ci : P.next b ≠ i := by
    intro eq
    exact bp (by rw [← eq,P.prev_next])
  have pos : 0 < turn i.val b.val (P.next b).val := by
    rw [cycle]
    exact (P.edge_next b).support i bi ci
  have hi : 0 ≤ turn (P.next b).val i.val z := by
    by_contra! bad
    have cp : P.next b ≠ P.prev i := by
      intro eq
      rw [eq] at bad
      have u := hz (P.prev i)
      rw [P.next_prev] at u
      exact not_lt_of_ge u bad
    have hc : P.next b ∈ s := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨n+1,?_⟩,ci,cp,?_⟩
      · rw [Function.iterate_succ_apply',hn]
      · rw [cycle,flip] at bad
        linarith
    have rev := last _ hc (P.edge_next b).diff
    unfold before at rev
    rw [flip] at rev
    linarith
  refine ⟨b,⟨n,hn⟩,bi,ci,?_⟩
  let S := ({i.val,b.val,(P.next b).val} : Set Point)
  exact triangle (convex_convexHull ℝ S)
    (subset_convexHull ℝ S (by simp [S] : i.val ∈ S))
    (subset_convexHull ℝ S (by simp [S] : b.val ∈ S))
    (subset_convexHull ℝ S (by simp [S] : (P.next b).val ∈ S))
    pos (hz b) hi lo

theorem hull_iff (z : Point) : z ∈ K ↔ P.Inside z := by
  refine ⟨P.support,fun h => ?_⟩
  obtain ⟨i⟩ := P.inhabited
  obtain ⟨b,_,_,_,tri⟩ := P.fan i h
  have cv : Convex ℝ K := P.hull ▸ convex_convexHull ℝ (P.verts : Set Point)
  apply convexHull_min _ cv tri
  simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
  exact ⟨P.mem i,P.mem b,P.mem _⟩

theorem cyclic (i k : P.Vertex) : ∃ n : ℕ, P.next^[n] i = k := by
  obtain ⟨b,⟨n,hn⟩,_,_,tri⟩ := P.fan i (P.support (P.mem k))
  by_cases eq : i = k
  · exact ⟨0,eq⟩
  by_cases eq' : b = k
  · exact ⟨n,hn.trans eq'⟩
  by_cases eq'' : P.next b = k
  · exact ⟨n+1,by rw [Function.iterate_succ_apply',hn,eq'']⟩
  exfalso
  apply P.needed k.val k.property
  refine convexHull_mono ?_ tri
  simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
  exact ⟨⟨i.property,fun h => eq (Subtype.ext h)⟩,⟨b.property,fun h => eq' (Subtype.ext h)⟩,
    (P.next b).property,fun h => eq'' (Subtype.ext h)⟩

#print axioms SaddlePolygon.Boundary.Outline.hull_iff
#print axioms SaddlePolygon.Boundary.Outline.cyclic

end SaddlePolygon.Boundary.Outline
