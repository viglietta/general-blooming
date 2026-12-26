import SolverFanBallPage
import SolverFanBallSolid

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Page
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n m : ℕ} {μ ν : ℝ}
    (W : Page ι n μ) (V : Page κ m ν)

omit [Fintype ι] in
private theorem join_option (f : Option ι → Set Point) :
    (⋃ i, f i) = f none ∪ ⋃ i, f (some i) := by
  ext p
  simp only [mem_iUnion,mem_union]
  constructor
  · rintro ⟨_|i,h⟩
    · exact .inl h
    exact .inr ⟨i,h⟩
  rintro (h|⟨i,h⟩)
  · exact ⟨none,h⟩
  exact ⟨some i,h⟩

theorem fills (a : W.Fits) : (W.star a).page.solid = W.solid := by
  change (⋃ i, W.chart i '' W.layout.H.block i) = _
  rw [join_option,solid]
  exact congrArg₂ (· ∪ ·) W.rootMap.onto (congrArg iUnion (funext fun i => (W.tipMap i).onto))

theorem covers (a : W.Fits) : (W.star a).page.skin = W.skin := by
  change (⋃ i, W.chart i '' exposed W.layout.H i) = _
  rw [join_option,skin]
  exact congrArg₂ (· ∪ ·) (W.layout.root_skin W.root) (congrArg iUnion (funext fun i =>
    Tip.tip_skin W.layout.H i (W.large i) W.reverse (W.tip i)))

theorem spine (a : W.Fits) {u z : ℝ} (h : u ∈ UnitRange) (k : z ∈ UnitRange) :
    (W.star a).page.seam u z = Block.mark W.root W.base u z := by
  change W.rootMap.f (Square.arc (3*u) z) = _
  rw [← W.layout.spine W.root]
  exact (W.rootMap.boundary _ _ _ h k).2

theorem ball (a : W.Fits) (b : V.Fits)
    (seam : ∀ u z, u ∈ UnitRange → z ∈ UnitRange →
      Block.mark W.root W.base u z = Block.mark V.root V.base (1-u) z)
    (contact : W.solid ∩ V.solid ⊆ Block.wall W.root W.base) :
    Deform.BoundsBall (W.skin ∪ V.skin) := by
  have h : Joined (W.star a).page (V.star b).page := by
    constructor
    · intro u z h k
      exact (W.spine a h k).trans ((seam u z h k).trans
        (V.spine b (interval true h) k).symm)
    intro p t
    rw [W.fills,V.fills] at t
    obtain ⟨u,h,z,k,e⟩ := contact t
    exact ⟨u,h,z,k,e.trans (W.spine a h k).symm⟩
  rw [← W.covers a,← V.covers b]
  exact h.ball

#print axioms ball
end Page
end TriangleTree.Book.Jacket
