import SolverFanMeshMass
import SolverDeformRealize

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open Set
open scoped Classical
set_option maxHeartbeats 285000
variable {α : Type} [Fintype α] {K : Set (Set α)} {p : α → Point}
    {u : α → ℝ} {s : Set α}

omit [Fintype α] in
private theorem average (p : α → Point) (h : ∀ i, 0 ≤ u i) (m : ∀ i ∉ s, u i = 0)
    (b : s.Nonempty) (F : Finset α) :
    ∃ x ∈ convexHull ℝ (p '' s), ∑ i ∈ F, u i • p i = (∑ i ∈ F, u i) • x := by
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨i,a⟩ := b
    exact ⟨_,subset_convexHull ℝ _ (mem_image_of_mem p a),by simp⟩
  | @insert i F hi ih =>
    obtain ⟨x,a,e⟩ := ih
    rw [Finset.sum_insert hi,Finset.sum_insert hi,e]
    rcases (h i).eq_or_lt with z|z
    · exact ⟨x,a,by rw [← z,zero_smul,zero_add,zero_add]⟩
    have y := subset_convexHull ℝ _ (mem_image_of_mem p
      (show i ∈ s from Classical.byContradiction (fun k => z.ne' (m i k))))
    let t := ∑ j ∈ F, u j
    have pos : 0 ≤ t := Finset.sum_nonneg fun j _ => h j
    have k := add_pos_of_pos_of_nonneg z pos
    have w := convex_convexHull ℝ (p '' s) y a (div_nonneg z.le k.le)
      (div_nonneg pos k.le) (by rw [← add_div,div_self k.ne'])
    exact ⟨_,w,by rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ k.ne',
      mul_div_cancel₀ _ k.ne']⟩

theorem hull_of_mass (h : ∀ i, 0 ≤ u i) (m : ∀ i ∉ s, u i = 0) (e : total u = 1) :
    place p u ∈ convexHull ℝ (p '' s) := by
  have b : s.Nonempty := by
    by_contra a
    have f (i : α) : u i = 0 := m i (fun t => a ⟨i,t⟩)
    simp [total,f] at e
  obtain ⟨x,w,t⟩ := average p h m b Finset.univ
  change place p u = total u • x at t
  rwa [t,e,one_smul]

theorem mesh_union {β : Type} (L : β → Set α) (p : α → Point) :
    mesh (range L) p = ⋃ i, convexHull ℝ (p '' L i) := by
  ext x
  constructor
  · rintro ⟨u,a,e,rfl⟩
    obtain ⟨_,⟨i,rfl⟩,z⟩ := a.localize
    exact mem_iUnion.mpr ⟨i,hull_of_mass a.pos z e⟩
  intro h
  obtain ⟨i,b⟩ := mem_iUnion.mp h
  obtain ⟨u,a,w,e,_⟩ := of_hull (show L i ∈ range L from ⟨i,rfl⟩) b
  exact ⟨u,a,w,e⟩

#print axioms mesh_union
end TriangleTree.Deform
