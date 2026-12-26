import SolverFanBallVisible

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Layout
variable {ι : Type} [Fintype ι] {n : ℕ} (D : Layout ι n) {μ : ℝ}
    (M : Profile n μ) {p : Point}

theorem visible_root (h : p ∈ box3) (e : p.2.1 = D.H.roof p.1) :
    ∃ j, D.free j ∧ p ∈ Block.band (D.root M) j := by
  have y : p.2.1 = 1 := le_antisymm h.2.1.2 ((D.H.roof_ge _).trans e.ge)
  obtain ⟨j,k,u,a,b⟩ := Square.partition D.large h.1
  let t := D.shift.symm j
  have eq : (D.root M).edge t u p.2.2 = p := by
    rw [root_edge,show D.shift t = j from D.shift.apply_symm_apply _,
      Square.edge,ite_eq_right k,b]
    exact Prod.ext rfl (Prod.ext y.symm rfl)
  by_cases f : D.free t
  · exact ⟨t,f,u,a,_,h.2.2,eq.symm⟩
  unfold free at f
  obtain ⟨i,v⟩ := not_forall.mp f
  have v := Classical.byContradiction v
  rcases i with _|i
  · have m : D.shift t = 0 := by rw [← v]; exact D.zero
    exact (k ((D.shift.apply_symm_apply j).symm.trans m)).elim
  rw [← v,D.port] at eq
  have r : D.H.roof (D.H.attach i u p.2.2).1 = 1 := by rw [eq,← e,y]
  simpa only [eq] using D.closed_port M a h.2.2 r

theorem exposed_root : exposed D.H none = Block.includeSides (D.root M) D.free := by
  ext p
  have dom (p : Point) (h : p ∈ box3) : p ∈ D.H.body := by
    rw [D.H.cover]
    exact mem_iUnion.mpr ⟨none,h⟩
  constructor
  · rintro ⟨h,_,e|e⟩
    · exact .inr (D.visible_root M h e)
    exact .inl ⟨h,e⟩
  rintro (⟨h,k⟩|⟨j,f,u,a,z,b,rfl⟩)
  · exact ⟨h,dom p h,.inr k⟩
  have h := ((D.root M).boundary j u z a b).1
  exact ⟨h,dom _ h,.inl (D.free_height M f a).symm⟩

theorem root_skin :
    (D.root M).f '' exposed D.H none = Block.skin M D.free := by
  rw [D.exposed_root M]
  exact Block.image _ _

#print axioms root_skin
end Layout
end TriangleTree.Book.Jacket
