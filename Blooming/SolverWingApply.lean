import SolverWingBlend
import SolverWingPoint

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open SaddleKin Scale

def orient (right : Bool) (v : V) : SaddleShell.Point :=
  if right then (v.y,v.x,-v.z) else (v.x,v.y,v.z)

def moved (f : Face) (right : Bool) (x y : V) : Face :=
  ⟨f.apex,f.lo + orient right x,f.hi + orient right y⟩

variable {r H F G w : ℝ} {x y : V}

theorem point_shift (f : Face) (b : Bool) (a : Weights) :
    (moved f b x y).atPoint a =
      f.atPoint a + orient b (chord a.b (1-a.a-a.b) x y) := by
  cases b <;> ext <;> simp [Face.atPoint,moved,orient,chord,SaddleKin.add,sm,
    Prod.smul_fst,Prod.smul_snd] <;> ring

theorem sample_shift (f : Face) (b : Bool) (s : Sample) (z : Vec)
    (d : Blend r H (s.weights z).b (1-(s.weights z).a-(s.weights z).b) w)
    (p : 0 ≤ r) (q : r ≤ 1)
    (u : Deflection r H F x) (v : Deflection r H G y)
    (l : Bound r 44 (2*10000) F) (t : Bound r 44 (2*10000) G) :
    ∃ D, Ribbon r H (mean w F G) D ∧
      s.point z (moved f b x y) = s.point z f + orient b D :=
  ⟨_,d.interpolate p q u v l t,point_shift f b _⟩

#print axioms sample_shift
end TriangleTree.Crossing
