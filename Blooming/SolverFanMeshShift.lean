import SolverFanShiftFrame
import SolverDeformPerturb

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open TriangleTree.Blade.Joint (Corner Shift)
open TriangleTree.Blade.Joint.Error (Close norm_coords)
set_option maxHeartbeats 260000
variable {α ι : Type} {p q : α → Point} {r ε : ℝ} {x y : Point}
    {a b A B : ι → Face} {L : ι → Corner → α}

theorem euclidean (v : dist x y ≤ ε/2) : Close (x-y) ε := by
  have g : 0 ≤ ε := by linarith only [show 0 ≤ dist x y from dist_nonneg,v]
  simp only [dist_eq_norm,Prod.norm_def,max_le_iff,Real.norm_eq_abs] at v
  have sq {w : ℝ} (u : |w| ≤ ε/2) : w^2 ≤ (ε/2)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg w) u 2
  refine ⟨g,?_⟩
  rw [norm_coords]
  linarith only [sq v.1,sq v.2.1,sq v.2.2,sq_nonneg ε]

theorem assigned_shift (small : ∀ i, dist (q i) (p i) ≤ r^100/2)
    (before : ∀ i (c : Corner), c.get (a i) = p (L i c))
    (after : ∀ i (c : Corner), c.get (A i) = q (L i c))
    (retained : ∀ i j (c k : Corner), c.get (a i) = k.get (a j) →
      c.get (b i) = k.get (b j) → L i c = L j k ∧ c.get (B i) = k.get (B j)) :
    Shift a b A B r := by
  constructor
  · intro i c
    rw [before,after]
    exact euclidean (small _)
  intro i j c k x y
  obtain ⟨h,l⟩ := retained i j c k x y
  rw [after,after,h]
  exact ⟨rfl,l⟩

theorem Marks.fixed_face {M : Marks α} (h : M.Same p q) {i : ι}
    (before : ∀ c : Corner, c.get (a i) = p (L i c))
    (after : ∀ c : Corner, c.get (A i) = q (L i c))
    (marked : ∀ c, L i c = M.a ∨ L i c = M.b ∨ L i c = M.c ∨ L i c = M.d) :
    A i = a i := by
  have e (c : Corner) : c.get (A i) = c.get (a i) := by
    rw [before,after]
    rcases marked c with l|l|l|l <;> rw [l]
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    exact h.2.2.2
  change Face.mk (Corner.apex.get (A i)) (Corner.lo.get (A i)) (Corner.hi.get (A i)) = a i
  rw [e,e,e]
  rfl

#print axioms assigned_shift
#print axioms Marks.fixed_face
end TriangleTree.Deform
