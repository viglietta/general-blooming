import SolverBookAffected
import SolverBookHinge
import SolverBookDrift
import SolverBookChange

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
open Balance.Zigzag
variable {n : ℕ} {E X : Type} [Fintype E] [DecidableEq X] (e : X ≃ Fin n)
    (G : Incidence E n) (S : Space r n) (d : Side) (x : X)
    {α c' : Cut n → ℝ}

structure Angles (σ : ℝ) (α c' : Cut n → ℝ) : Prop where
  bound : ∀ k, |α k| ≤ 1
  circle : ∀ k, (2*σ*α k)^2+(c' k)^2=1
  cos : ∀ k, 0 ≤ c' k

def wingMove (C : Balance.Chain n) (d : Side) (r σ : ℝ)
    (α c' : Cut n → ℝ) (x : X) : V → V :=
  product (hingeTurn C d r σ α c') (incoming e x)

theorem incoming_pass (b : Range r i j σ) (f : d.X ⟨i,j,0⟩ = ((e x).val:ℝ)+1)
    (w : Angles σ α c') (k : Cut n) (h : k ∈ incoming e x) :
    let C := G.track S (sign d)
    Pass r i j σ (hingeTurn C d r σ α c' k) (response e C d α x k) := by
  intro C
  rw [response,lever,ite_eq_left ((incoming_iff e x).mp h)]
  have a : |C.line (e x).val - d.X ⟨i,j,0⟩| ≤ 6*r^16 := by
    rw [f]
    exact aim_error S (sign d) (e x).isLt
  exact (hinge_chord G S k (sign d)).pass d b a (w.bound k) (w.circle k) (w.cos k)

theorem movement {p : V} (b : Range r i j σ) (f : d.X ⟨i,j,0⟩ = ((e x).val:ℝ)+1)
    (w : Angles σ α c') (a : Initial r i j p) :
    let C := G.track S (sign d)
    Change r σ p (wingMove e C d r σ α c' x p)
      (2 * (d.base 1 * SaddleMount.AcyclicStress.lift (lever e C) α x)) := by
  intro C
  have count : ((incoming e x).length:ℝ) ≤ 1/r :=
    (Nat.cast_le.mpr (incoming_count e x)).trans S.fits
  have t := product_travel (hingeTurn C d r σ α c') (response e C d α x)
    a b _ count (incoming_pass e G S d x b f w)
  rw [incoming_sum] at t
  exact t.change b count

#print axioms movement
end TriangleTree.Book.Attach
