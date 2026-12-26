import SolverCompact
import SolverBoxed
import SolverMesh

namespace FiniteDrawing.FiniteZero
open Set Metric
variable {ι : Type} [Fintype ι] {d : ℕ} {P : (ι → ℝ) → ℝ}

theorem box_cover (hp : Degree d P) (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ T : Set (Set (ι → ℝ)), T.Finite ∧
      T.ncard ≤ (2*(2*d+4)+1)^Fintype.card (ι ⊕ ι) ∧
      (∀ C ∈ T, C ⊆ {x | P x = 0} ∩ closedBall c r ∧ IsCompact C ∧ IsPreconnected C) ∧
      ∀ x ∈ {z | P z = 0} ∩ closedBall c r, ∃ C ∈ T, x ∈ C := by
  obtain ⟨F,hf,pos,comp,eq⟩ := boxed hp c hr
  obtain ⟨T,fin,b,sub,cov⟩ := compact_cover_bound hf hf.continuous pos comp
  let proj (x : ι ⊕ ι → ℝ) := fun i : ι => x (.inl i)
  have cont : Continuous proj := continuous_pi (fun i => continuous_apply _)
  rw [← eq]
  refine ⟨(fun C => proj '' C) '' T,fin.image _,(Set.ncard_image_le fin).trans b,?_,?_⟩
  · rintro _ ⟨C,hC,rfl⟩
    obtain ⟨s,k,p⟩ := sub C hC
    exact ⟨Set.image_mono s,k.image cont,p.image _ cont.continuousOn⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨C,hC,v⟩ := cov x hx
    exact ⟨_,⟨C,hC,rfl⟩,x,v,rfl⟩

theorem mesh_exists (hp : Degree d P) (comp : IsCompact {x | P x = 0}) (δ : ℝ) (hd : 0 < δ) :
    Mesh {x | P x = 0} δ := by
  have half := half_pos hd
  obtain ⟨s,_,fin,sub⟩ := finite_cover_balls_of_compact comp half
  choose T small _ good cover using fun c => box_cover hp c half
  refine ⟨⋃ c ∈ s, T c,fin.biUnion (fun c _ => small c),?_,?_⟩
  · intro U hU
    obtain ⟨c,_,h⟩ := Set.mem_iUnion₂.mp hU
    obtain ⟨incl,k,conn⟩ := good c U h
    refine ⟨fun _ hu => (incl hu).1,k.isClosed,conn,?_⟩
    intro a ha b hb
    have l := mem_closedBall.mp (incl ha).2
    have r := mem_closedBall.mp (incl hb).2
    exact (dist_triangle_right a b c).trans ((add_le_add l r).trans_eq (add_halves δ))
  · intro z hz
    obtain ⟨c,hc,h⟩ := Set.mem_iUnion₂.mp (sub hz)
    obtain ⟨U,hU,u⟩ := cover c z ⟨hz,ball_subset_closedBall h⟩
    exact ⟨U,Set.mem_iUnion₂.mpr ⟨c,hc,hU⟩,u⟩

#print axioms box_cover
#print axioms mesh_exists
end FiniteDrawing.FiniteZero
