import SolverBookTurn
import SolverWingVertex

noncomputable section
namespace TriangleTree.Book.Attach
open SaddleKin
open Balance.Zigzag
set_option maxHeartbeats 300000

def projected (a b c : V) := (cross (sub b a) (sub c a)).z

variable {n i j k : ℕ} (C : Balance.Chain n) (d : Side) {r : ℝ}

theorem projected_eq :
    d.base (projected (vertex C d r i) (vertex C d r j) (vertex C d r k)) =
      reach r * C.area i j k := by
  cases d <;>
    simp only [Side.base,projected,vertex,lift,cross,sub,travel,Balance.Chain.area] <;> ring

theorem turns (p : 0 < r) (a : i < j) (b : j < k) (t : k ≤ n) :
    d.base (projected (vertex C d r i) (vertex C d r j) (vertex C d r k)) < 0 := by
  rw [projected_eq]
  exact mul_neg_of_pos_of_neg (by unfold reach; positivity) (C.area_neg a b t)

theorem triangle (p : 0 < r) (j : Cut n) :
    d.base (projected (vertex C d r (start j)) (vertex C d r (tip j))
      (vertex C d r (stop j))) < 0 := by
  obtain ⟨l,h,b⟩ := order j
  exact turns C d p l h b

#print axioms triangle
end TriangleTree.Book.Attach
