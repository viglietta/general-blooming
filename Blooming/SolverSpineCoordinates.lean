import AcyclicBook

noncomputable section
namespace TriangleTree.Book.Spine
open SaddleShell (Point)

def ip (x y : Point) : ℝ := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2

def wedge (x y : Point) : Point :=
  (x.2.1*y.2.2-x.2.2*y.2.1, x.2.2*y.1-x.1*y.2.2, x.1*y.2.1-x.2.1*y.1)

def sq (x : Point) := ip x x

def area (e r : Point) := sq (wedge e r)

def side (e r l : Point) := ip (wedge e r) (wedge e l)

def turn (e r l : Point) := ip (wedge e r) l

theorem sq_smul (a : ℝ) (x : Point) : sq (a • x) = a^2 * sq x := by
  simp [sq,ip,Prod.smul_fst,Prod.smul_snd]
  ring

theorem lagrange (x y : Point) : area x y = sq x * sq y - (ip x y)^2 := by
  unfold area sq ip wedge
  ring

theorem normal_cross (e r l : Point) :
    wedge (wedge e r) (wedge e l) = turn e r l • e := by
  ext <;> simp [turn,ip,wedge,Prod.smul_fst,Prod.smul_snd] <;> ring

theorem circle (e r l : Point) :
    (side e r l)^2 + (turn e r l)^2 * sq e = area e r * area e l := by
  have g := lagrange (wedge e r) (wedge e l)
  unfold area at g
  rw [normal_cross,sq_smul] at g
  unfold side area
  linarith only [g]

theorem resolve (e r n l : Point) :
    ip n (wedge e r) • l = ip n (wedge e l) • r + ip n (wedge l r) • e +
      ip (wedge e r) l • n := by
  ext <;> simp [ip,wedge,Prod.smul_fst,Prod.smul_snd] <;> ring

theorem positive_coordinates {e r l : Point} (ha : 0 < area e r)
    (hs : 0 < side e r l) (ht : turn e r l = 0) :
    ∃ a b : ℝ, 0 < a ∧ l = a • r + b • e := by
  let b := ip (wedge e r) (wedge l r)
  have g : area e r • l = side e r l • r + b • e + turn e r l • wedge e r :=
    resolve e r (wedge e r) l
  rw [ht,zero_smul,add_zero] at g
  refine ⟨(area e r)⁻¹ * side e r l, (area e r)⁻¹ * b,
    mul_pos (inv_pos.mpr ha) hs, ?_⟩
  rw [← smul_smul,← smul_smul,← smul_add,← g,inv_smul_smul₀ ha.ne']

end TriangleTree.Book.Spine
