import SolverFanJointWorld

noncomputable section
namespace TriangleTree.Blade.Joint
open FiniteDrawing
open SaddleShell (Point ContactPolicy)
open Book.Spine (size)

variable {ι α : Type} {D : Data α} {r : ContactPolicy}
    {j : ι → α} {a b : ι → Face}

def PrivateInteriors (D : Data α) (j : ι → α) (a : ι → Face) : Prop :=
  ∀ i w, Weights.middle w → 0 < w.a → single D ((a i).atPoint w) (j i)

private theorem two_steps (v : Face) (w : Weights) (s : 0 < w.a+w.b) :
    (w.a+w.b) • ((w.a/(w.a+w.b)) • v.apex + (w.b/(w.a+w.b)) • v.lo)
      + (1-(w.a+w.b)) • v.hi = v.atPoint w := by
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ s.ne',mul_div_cancel₀ _ s.ne',
    ← sub_sub]
  rfl

namespace Corners
variable (h : Corners D j a b) (M : Motion D r)
include h

theorem interior (x : Time) (i : ι) (w : Weights) (u : w.middle) (v : 0 < w.a) :
    (a i).atPoint w ∈ polygon D (j i) ∧
    M.send (j i) ((a i).atPoint w) x = (World M j a x i).atPoint w := by
  have g : IsRigid (polygon D (j i)) (fun p => M.send (j i) p x) :=
    fun p hp q hq => M.rigid _ p hp q hq x x.property
  have pa := in_polygon (h.apex i)
  have pb := in_polygon (h.lo i)
  have pc := in_polygon (h.hi i)
  have cv : Convex ℝ (polygon D (j i)) := convex_convexHull _ _
  have s := add_pos v u.1
  have c : w.a/(w.a+w.b) + w.b/(w.a+w.b) = 1 := by
    rw [← add_div,div_self s.ne']
  have q : w.a + w.b + (1-(w.a+w.b)) = 1 := by ring
  have hz := cv pa pb (div_nonneg v.le s.le) (div_nonneg u.1.le s.le) c
  have hr := cv hz pc s.le (sub_nonneg.mpr u.2.le) q
  rw [← two_steps _ w s,← two_steps (World M j a x i) w s]
  refine ⟨hr,?_⟩
  have A := weighted g hz pc q hr
  have B := weighted g pa pb c hz
  rw [B] at A
  exact A

theorem safe (privatePts : PrivateInteriors D j a) (x : Time) :
    Safe (World M j a x) := by
  intro i l ne u v hu pu hv pv eq
  obtain ⟨a₁,a₂⟩ := h.interior M x i u hu pu
  obtain ⟨b₁,b₂⟩ := h.interior M x l v hv pv
  have meet := M.safe _ _ _ a₁ _ b₁ x x.property (a₂.trans (eq.trans b₂.symm))
  apply ne
  apply h.distinct
  cases r with
  | original =>
    change (a i).atPoint u = (a l).atPoint v at meet
    exact (privatePts i u hu pu _ (by rw [meet]; exact b₁)).symm
  | openFaces => exact meet (privatePts i u hu pu) (privatePts l v hv pv)

#print axioms safe
end Corners
end TriangleTree.Blade.Joint
