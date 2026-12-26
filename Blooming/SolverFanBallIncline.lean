import SolverFanBallTip
import SolverFanBallRoof

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Tip
open LeafRef
variable {ι : Type} [Fintype ι] (H : Ports ι) (i : ι) {n : ℕ} {μ : ℝ}
    (large : 2 ≤ n) (d : Bool) (M : Profile n μ) {p : Point} {u z : ℝ}

theorem inclined {j : Fin (n+1)} (a : j ≠ 0) (b : u ∈ UnitRange) (k : z ∈ UnitRange) :
    let p := (chart H i large d M).edge j u z
    p.2.1 = H.roof p.1 := by
  have w := ((chart H i large d M).boundary j u z b k).1
  have x := H.roof_on_port (i:=i) (x:=((chart H i large d M).edge j u z).1) w.1
  dsimp only
  rw [x]
  simp only [on_edge,outline,ite_eq_right a]
  cases d
  · rfl
  simp [orient,reflect,top,reflect_tent]

omit [Fintype ι] in
theorem over {x : ℝ} (h : x ∈ Icc (H.a i) (H.b i)) (k : z ∈ UnitRange) :
    ∃ j : Fin (n+1), j ≠ 0 ∧
      orient H i d (x,1+H.tent i x,z) ∈ Block.band (chart H i large d M) j := by
  obtain ⟨q,b,e⟩ := topX_onto H i large h
  obtain ⟨j,a,u,v,r⟩ := run_surj (show 0 < n by omega) b
  refine ⟨j,a,u,v,z,k,?_⟩
  simp only [on_edge,outline,ite_eq_right a,top,r,e]

theorem ridge (a : p ∈ H.block (some i)) (w : p.2.1 = H.roof p.1) :
    ∃ j, j ≠ 0 ∧ p ∈ Block.band (chart H i large d M) j := by
  rw [H.roof_on_port (i:=i) a.1] at w
  cases d
  · have e : p = (p.1,1+H.tent i p.1,p.2.2) := Prod.ext rfl (Prod.ext w rfl)
    exact e.symm ▸ over H i large false M a.1 a.2.2
  have g := reflect_domain H i a
  have k := over H i large true M g.1 g.2.2
  have e : orient H i true ((reflect H i p).1,1+H.tent i (reflect H i p).1,
      (reflect H i p).2.2) = p := by
    simp [orient,reflect,reflect_tent,← w]
  rwa [e] at k

theorem tip_skin : (chart H i large d M).f '' exposed H (some i) =
    Block.skin M (fun j => j ≠ 0) := by
  rw [← Block.image (chart H i large d M)]
  apply congrArg (Set.image _)
  ext p
  have dom (p : Point) (h : p ∈ H.block (some i)) : p ∈ H.body := by
    rw [H.cover]
    exact mem_iUnion.mpr ⟨_,h⟩
  constructor
  · rintro ⟨h,_,e|e⟩
    · exact .inr (ridge H i large d M h e)
    exact .inl ⟨h,e⟩
  rintro (⟨h,k⟩|⟨j,f,u,a,z,b,rfl⟩)
  · exact ⟨h,dom p h,.inr k⟩
  have h := ((chart H i large d M).boundary j u z a b).1
  exact ⟨h,dom _ h,.inl (inclined H i large d M f a b)⟩

#print axioms tip_skin
end Tip
end TriangleTree.Book.Jacket
