import SolverWingApply
import ShellChart

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open SaddleShell (Point Placement mix3)
open Scale

def transport (P : Placement) (f : Face) : Face := ⟨P.f f.apex,P.f f.lo,P.f f.hi⟩

theorem barycentric (f : Face) (w : Weights) :
    f.atPoint w =
      mix3 (mix3 f.hi f.apex (2*w.a)) (mix3 f.hi f.lo (2*w.b)) (1/2) := by
  ext <;> simp [Face.atPoint,mix3,Prod.smul_fst,Prod.smul_snd] <;> ring

theorem placed (P : Placement) (f : Face) (w : Weights) :
    (transport P f).atPoint w = P.f (f.atPoint w) := by
  rw [barycentric,barycentric,P.affine,P.affine,P.affine]
  rfl

theorem evaluate (P : Placement) (f : Face) (s : Sample) (z : Vec) :
    s.point z (transport P f) = P.f (s.point z f) := placed P f _

theorem evaluate_fan {r H w F G : ℝ} {x y : SaddleKin.V}
    (P : Placement) (f : Face) (b : Bool) (s : Sample) (z : Vec)
    (d : Blend r H (s.weights z).b (1-(s.weights z).a-(s.weights z).b) w)
    (p : 0 ≤ r) (q : r ≤ 1)
    (u : Deflection r H F x) (v : Deflection r H G y)
    (l : Bound r 44 (2*10000) F) (t : Bound r 44 (2*10000) G) :
    ∃ D, Ribbon r H (mean w F G) D ∧
      s.point z (transport P (moved f b x y)) = P.f (s.point z f + orient b D) := by
  obtain ⟨D,e,k⟩ := sample_shift f b s z d p q u v l t
  exact ⟨D,e,(evaluate _ _ _ _).trans (congrArg P.f k)⟩

#print axioms evaluate_fan
end TriangleTree.Crossing
