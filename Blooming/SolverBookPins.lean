import SolverBookHinge

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleKin SaddleMount.DividerPose
open Balance.Zigzag

theorem pivot_pin (h : Pivot) (p : V) (a : h.first p = ⟨0,0,0⟩) : h.move p = p := by
  rw [Pivot.move,transform,show cross h.d (sub p h.o) = ⟨0,0,0⟩ from a]
  ext <;> simp [add,sub,sm,cross]

theorem drive_pin (d : Side) (r a t s c u : ℝ) :
    let q := d.hinge (1/r^3) (r^10) t a u
    (drive d r a t s c).move q = q := by
  intro q
  apply pivot_pin
  cases d <;> ext <;>
    simp only [q,Side.hinge,leftH,rightH,line,drive,Lever.pivotL,Lever.pivotR,
      Pivot.first,cross,sub,sm] <;> ring

theorem hinge_pins {n : ℕ} (C : Balance.Chain n) (d : Side) {r : ℝ}
    (p : 0 < r) (σ : ℝ) (α c : Cut n → ℝ) (k : Cut n) :
    let h := hingeTurn C d r σ α c k
    h.move (vertex C d r (start k)) = vertex C d r (start k) ∧
    h.move (vertex C d r (stop k)) = vertex C d r (stop k) := by
  intro h
  obtain ⟨a,b,z⟩ := Balance.Zigzag.order k
  obtain ⟨u,v⟩ := diagonal C d p (a.trans b) z
  rw [u,v]
  exact ⟨drive_pin _ _ _ _ _ _ _,drive_pin _ _ _ _ _ _ _⟩

#print axioms hinge_pins
end TriangleTree.Book.Attach
