import SolverBookHingeDepth
import SolverSampleShellDuel

noncomputable section
namespace TriangleTree.Book.Jacket.HingeTurn
open SaddleShell Real
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512

variable {a b c d x y r w z s φ D t : ℝ} {P Q X Y : Point}

open Joint (tip)
variable {n m : ℕ} {μ p ψ : ℝ} {A : Profile n μ} {C : Profile m μ}
  {i : Fin (n+1)} {j : Fin (m+1)} {k rev : Bool}
  {E G F B : Placement} {H J : Side}
open Blade (source source_spec source_cancel)

def Height (P : Point) (p t : ℝ) := P.2.2 = p*t

theorem take_ray (h : H.shift = -sign k * D) (y : Height P a t)
    (w : 0 < t) (g : 0 ≤ gate H t P) :
    ∃ r, 0 ≤ r ∧ plane k H P = root D t (sign k*a) r := by
  refine ⟨-line H P - sign k*a*D,?_,?_⟩
  · unfold gate at g
    rw [h,y] at g
    apply nonneg_of_mul_nonneg_left _ w
    linarith only [g]
  unfold plane root
  rw [y]
  exact Prod.ext (by ring) (by ring)

variable {L : ℝ → Placement} {T : ℝ}

namespace Arm

variable (g : Arm A C i j k rev φ)
include g

theorem unroll (a' : aligned A C i j rev F B)
    (m : Turns F B (A.K i) (C.K j) k ψ)
    (h : Valid (offset μ φ) (thickness μ) ψ)
    (p : Height P a (thickness μ)) (q : Height Q b (thickness μ))
    (l : 0 ≤ gate (A.K i) (thickness μ) P)
    (v : 0 ≤ gate (C.K j) (thickness μ) Q)
    (e : F.f P = (rear A C i j rev F B b).f Q) :
    A.E.f P = C.E.f Q := by
  obtain ⟨_,w,x⟩ := take_ray g.joint.root p h.depth l
  obtain ⟨_,u,y⟩ := take_ray g.joint.leaf q h.depth v
  exact (g.contact a' m h x y w u e).2

theorem across (a' : aligned A C i j rev F B)
    (m : Turns F B (A.K i) (C.K j) k π)
    (h : Valid (offset μ φ) (thickness μ) π)
    (w : ∀ p, biased (L p) F) (t : 0 < T) (s : Layers F L (thickness μ) T)
    (p : Height P a (thickness μ)) (q : Height Q b (thickness μ))
    (l : 0 ≤ gate (A.K i) (thickness μ) P)
    (v : 0 ≤ gate (C.K j) (thickness μ) Q)
    (e : (L a).f P = (rear A C i j rev (L b) B b).f Q) :
    A.E.f P = C.E.f Q := by
  have d := g.flat m w s b Q q
  rw [← e,m.flat,s a P p] at d
  have r := mul_right_cancel₀ t.ne' d
  subst b
  exact g.unroll a' m h p q l v ((outer (w a)).mp e)

#print axioms across
end Arm
end TriangleTree.Book.Jacket.HingeTurn
