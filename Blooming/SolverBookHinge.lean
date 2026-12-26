import SolverBookDrive
import SolverBookKick
import SolverBookScaled

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleMount SaddleMount.DividerPose SaddleKin SupportGuard
open Pair (abs_prod)
variable {r a t s c i j m σ : ℝ}

theorem Chord.pass (h : Chord r a t) (d : Side) (b : Range r i j σ)
    (u : |m-d.X ⟨i,j,0⟩| ≤ 6*r^16) (hs : |s| ≤ 1)
    (circle : (2*σ*s)^2+c^2=1) (cos : 0 ≤ c) :
    Pass r i j σ (drive d r a t (2*σ*s) c) (2*(d.base 1*(s*(t-m)))) := by
  have q := b.nonneg
  have w := abs_prod (abs_of_nonneg (show 0 ≤ 2*σ by positivity)).le hs
  rw [mul_one] at w
  refine ⟨h.valid d b.x b.y circle cos w,?_⟩
  have g := abs_prod w (h.model_arm d (2*σ*s) c b.x b.y u)
  rw [(drive_circle _ _ _ _ _ _).1]
  have eq : d.base (t-m) = d.base 1*(t-m) := by cases d <;> simp [Side.base]
  rw [eq,mul_sub] at g
  rw [show 2*σ*s*(d.base 1*(t-m)) = σ*(2*(d.base 1*(s*(t-m)))) by ring] at g
  exact g

open Balance.Zigzag

variable {E : Type} [Fintype E] {n : ℕ} (G : Incidence E n) (S : Space r n)
    (d : Side) (k : Cut n)

def hingeTurn (C : Balance.Chain n) (d : Side) (r σ : ℝ)
    (α c : Cut n → ℝ) (k : Cut n) : Pivot :=
  drive d r (C.chordSlope (start k) (stop k) / reach r)
    (C.intercept (start k) (stop k)) (2*σ*α k) (c k)

theorem hinge_chord (v : s*s=1) :
    Chord r ((G.track S v).chordSlope (start k) (stop k) / reach r)
      ((G.track S v).intercept (start k) (stop k)) := by
  obtain ⟨a,b,c⟩ := Balance.Zigzag.order k
  exact ⟨S.toSmall,chord_rate G S v (a.trans b) c,chord_line G S v (a.trans b) c⟩

#print axioms Chord.pass
#print axioms hinge_chord
end TriangleTree.Book.Attach
