import SolverFanBallSkin
import ShellReferenceMirror

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

def parameter (d : Bool) (x : ℝ) := if d then 1-x else x

theorem interval (d : Bool) {x : ℝ} (h : x ∈ UnitRange) :
    parameter d x ∈ UnitRange := by
  cases d
  · exact h
  exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩

namespace Tip
open LeafRef
variable {ι : Type} (H : Ports ι) (i : ι) {n : ℕ} {μ : ℝ}
    (large : 2 ≤ n) (d : Bool) (M : Profile n μ)

def orient (d : Bool) (p : Point) := if d then reflect H i p else p

theorem injective : Function.Injective (orient H i d) := by
  cases d
  · exact Function.injective_id
  exact (involution H i).injective

def rim (large : 2 ≤ n) (d : Bool) : Rim (L H i) (Fin (n+1)) :=
  if d then mirror H i (outline H i large) else outline H i large

theorem edge (j : Fin (n+1)) (u z : ℝ) :
    (rim H i large d).edge j u z =
      orient H i d ((outline H i large).edge j u z) := by
  cases d <;> rfl

theorem cyclic (j k : Fin (n+1)) (u v z : ℝ) (a : u ∈ UnitRange) (b : v ∈ UnitRange) :
    (rim H i large d).edge j u z = (rim H i large d).edge k v z ↔
      LeafRef.Cyclic j k u v := by
  rw [edge,edge,(injective H i d).eq_iff]
  exact outline_eq H i large j k a b

def chart := Block.chart M (reference H i) (domain H i) (rim H i large d)
  (cyclic H i large d)

theorem on_edge (j : Fin (n+1)) (u z : ℝ) :
    (chart H i large d M).edge j u z =
      orient H i d ((outline H i large).edge j u z) := by
  rw [chart,Block.chart_edge,edge]

theorem base (u z : ℝ) :
    (chart H i large d M).edge 0 (parameter d u) z = H.attach i u z := by
  rw [on_edge,bottom]
  cases d
  · rfl
  simp only [orient,parameter,ite_true,reflect_attach,sub_sub_cancel]

theorem seam {u z : ℝ} (a : u ∈ UnitRange) (b : z ∈ UnitRange) :
    (chart H i large d M).f (H.attach i u z) =
      Block.mark M 0 (parameter d u) z := by
  rw [← base H i large d M]
  exact ((chart H i large d M).boundary _ _ _ (interval d a) b).2

#print axioms seam
end Tip
end TriangleTree.Book.Jacket
