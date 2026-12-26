import SolverFanApproximate
import SolverFanPathError

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleKin (V coords)
open SaddleShell (Point Placement)
open FreeNet (Spin turnAt)
open Error (Close allowance slope)
set_option maxHeartbeats 340000

variable {ι α : Type} {a b : ι → Face} {D : FiniteDrawing.Data α}
    {rule : SaddleShell.ContactPolicy} {j : ι → α}
    {e f : Entry a} {d o : V} {z : Spin} {W cost : ℝ}

def CloseShared (b : ι → Face) (e f : Entry a) (p : Point) (ε : ℝ) : Prop :=
  ∃ c k : Corner, Close (c.get e.model - p) ε ∧ Close (k.get f.model - p) ε ∧
    c.get (a e.label) = k.get (a f.label) ∧ c.get (b e.label) = k.get (b f.label)

structure NearJoint (b : ι → Face) (e f : Entry a) (d o : V) (z : Spin) (W cost : ℝ) : Prop where
  pos : 0 < SaddleKin.sq d
  valid : FreeNet.Spin.valid d z
  origin : ∀ q : V, f.start.f (coords q) = e.start.f (coords (turnAt d z o q))
  marks : ∃ t u ε, t ≠ u ∧ CloseShared b e f (line d o t) ε ∧
    CloseShared b e f (line d o u) ε ∧ Error.slope (mark d t) (mark d u) (ε+ε) ≤ 1/4 ∧
    allowance (mark d t) (mark d u) (ε+ε) W ≤ cost

variable (h : Corners D j a b) (M : FiniteDrawing.Motion D rule)

theorem Corners.near {p : Point} {ε : ℝ} (v : CloseShared b e f p ε) (x : Time) :
    Close ((h.frame M f x).f p - (h.frame M e x).f p) (ε+ε) := by
  obtain ⟨c,k,y,w,i,t⟩ := v
  have eq := h.shared M c k i t x
  rw [h.located M e,h.located M f,Corner.placed,Corner.placed] at eq
  have A := (w.pushed (h.frame M f x)).reverse
  have B := y.pushed (h.frame M e x)
  rw [eq] at B
  exact A.step B

structure Turn (E F : Time → Placement) (d o : V) (z : Spin) (W cost : ℝ) where
  spin : Time → Spin
  cont : Continuous spin
  start : spin zero = z
  valid : ∀ x, FreeNet.Spin.valid d (spin x)
  gap : ∀ x q, Close (coords q - coords o) W →
    Close ((F x).f (coords q) - (E x).f (coords (turnAt d (spin x) o q))) cost

local instance : PreconnectedSpace Time :=
  isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc

theorem Corners.recover (k : NearJoint b e f d o z W cost) :
    Nonempty (Turn (h.frame M e) (h.frame M f) d o z W cost) := by
  obtain ⟨t,u,ε,ne,r,s,tiny,fee⟩ := k.marks
  have init (q : V) : (h.frame M f zero).f (coords q) =
      (h.frame M e zero).f (coords (turnAt d z o q)) := by
    rw [h.origin,h.origin]
    exact k.origin q
  obtain ⟨m,c,g,l⟩ := approximate (h.cont M e) (h.cont M f) k.pos ne tiny
    (h.near M r) (h.near M s) k.valid init
  exact ⟨⟨m,c,g,fun x => (l x).1,fun x q p => ((l x).2 q W p).widen fee⟩⟩

def Corners.track (k : NearJoint b e f d o z W cost) :
    Turn (h.frame M e) (h.frame M f) d o z W cost :=
  Classical.choice (h.recover M k)

#print axioms Corners.track
end TriangleTree.Blade.Joint
