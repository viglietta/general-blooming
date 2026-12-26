import SurfaceSeam
import SurfaceTour
import DiskTour

noncomputable section
namespace SurfaceExact.Chart
open scoped Classical
set_option maxHeartbeats 700000

variable {V E F X : Type} [TopologicalSpace X]
  {ends : E → Finset V} {sides : E → Finset F} {W : Set X}
  {P I : Finset E} {S : Finset V}

private theorem fixed_arc {U : Set X} {J : DiskI → X} (cj : Continuous J) (ij : Function.Injective J)
    (arc : DiskArc U (J 0) (J 1)) (meet : ∀ z ∈ Set.range J, z ∈ U → z = J 0 ∨ z = J 1) :
    ∃ K, DiskRim (Set.range J ∪ U) J K ∧ Set.range K = U := by
  obtain ⟨K, ck, ik, k0, k1, image⟩ := arc
  refine ⟨K, ⟨cj, ck, ij, ik, by rw [image], ?_⟩, image⟩
  intro s t
  constructor
  · intro eq
    have kt : J s ∈ U := eq.symm ▸ (image ▸ Set.mem_range_self t)
    rcases meet _ (Set.mem_range_self s) kt with m | m
    · exact ⟨(ij m).trans (ik (eq.symm.trans (m.trans k0.symm))).symm, .inl (ij m)⟩
    · exact ⟨(ij m).trans (ik (eq.symm.trans (m.trans k1.symm))).symm, .inr (ij m)⟩
  · rintro ⟨rfl, eq | eq⟩
    · rw [eq, k0]
    · rw [eq, k1]

variable [Fintype V] [Fintype E] [Fintype F]

theorem closed_rim (c : Chart ends sides W) (H : Atlas ends sides)
    (g : Grown ends S I) (sat : Saturated ends P S I) :
    ∃ J K, DiskRim (c.rim P S I) J K := by
  have n := g.count
  obtain ⟨v, mv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨f, e, h, k⟩ := H.everyV v
  let a : Flag ends sides := ⟨v,e,f,h,k⟩
  have ne := (H.cross I).ne a
  have ab := (H.cross I).pair a
  obtain ⟨l, t⟩ := H.tour g mv ne ab
  have seg := c.segments H.ends2 sat (Finset.Subset.refl I) sat.sub
    (fun _ => True) (fun _ _ => ⟨fun _ => id, fun _ => trivial⟩)
  rw [rim_eq]
  exact seg.rim H t ne ab

theorem cut_arc (c : Chart ends sides W) (H : Atlas ends sides)
    (g : Grown ends S I) (sat : Saturated ends P S I)
    {a b : Flag ends sides} (ha : a.x ∈ S) (ax : a.x = b.x) (edge : a.e = b.e)
    (diff : a.f ≠ b.f) (p : a.e ∈ P) (out : a.e ∉ I) :
    DiskArc (c.rim P S (insert a.e I)) (c.top a) (c.top b) := by
  have ij : I ⊆ insert a.e I := Finset.subset_insert _ _
  have jp := Finset.insert_subset p sat.sub
  have ab : Flag.across I a b := ⟨edge, .inr ⟨out, ax⟩⟩
  have ne : a ≠ b := fun e => diff (congrArg Flag.f e)
  obtain ⟨l, t⟩ := H.tour g ha ne ab
  have match_link : ∀ z : Flag ends sides, z.x ∈ S →
      ((z ≠ a ∧ z ≠ b) ↔ (z.e ∈ insert a.e I → z.e ∈ I)) := by
    intro z hz
    constructor
    · rintro ⟨za, zb⟩ m
      rcases Finset.mem_insert.mp m with ze | zi
      · have zx := sat.same H.ends2 ha hz ze.symm p out
        have pair := pair_of_mem (H.sides2 a.e) a.hf
          (show b.f ∈ sides a.e by rw [edge]; exact b.hf) diff
        have zf : z.f ∈ ({a.f,b.f} : Finset F) := by rw [← pair, ← ze]; exact z.hf
        rcases Finset.mem_insert.mp zf with j | j
        · exact False.elim (za (Flag.ext zx.symm ze j))
        · exact False.elim (zb (Flag.ext (zx.symm.trans ax) (ze.trans edge) (Finset.mem_singleton.mp j)))
      exact zi
    intro ok
    constructor
    · rintro rfl
      exact out (ok (Finset.mem_insert_self _ _))
    · rintro rfl
      exact out (edge.symm ▸ ok (Finset.mem_insert.mpr (.inl edge.symm)))
  have seg := c.segments H.ends2 sat ij jp (fun z => z ≠ a ∧ z ≠ b) match_link
  have arc := seg.arc H t
  rw [c.seg_end jp a (Finset.mem_insert_self _ _),
    c.seg_end jp b (Finset.mem_insert.mpr (.inl edge.symm))] at arc
  rw [rim_eq]
  exact arc

theorem cut_rim (c : Chart ends sides W) (H : Atlas ends sides)
    (g : Grown ends S I) (sat : Saturated ends P S I)
    {a b : Flag ends sides} (ha : a.x ∈ S) (ax : a.x = b.x) (edge : a.e = b.e)
    (diff : a.f ≠ b.f) (p : a.e ∈ P) (out : a.e ∉ I)
    {J : DiskI → X} (cj : Continuous J) (ij : Function.Injective J)
    (j0 : J 0 = c.top a) (j1 : J 1 = c.top b) (image : Set.range J = c.seam a.e) :
    ∃ K, DiskRim (c.rim P S I) J K ∧ Set.range K = c.rim P S (insert a.e I) := by
  rw [c.seam_cover p out ha a.hx, ← image]
  apply fixed_arc cj ij
  · rw [j0,j1]
    exact c.cut_arc H g sat ha ax edge diff p out
  rw [image, j0, j1]
  exact c.seam_meet S I edge p diff (H.sides2 _)

end SurfaceExact.Chart
end
