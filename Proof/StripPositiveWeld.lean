import StripPositiveFlange

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open SaddleMount.EffectivePlane (Plane)
open SaddleMount.ExplicitNormal (dot)
open SaddleMount.Strip (value Weld)
open Socket (head_same interval_mul)
open scoped Classical
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {j : ℕ} {i q : Tile J}

variable (J) (j : ℕ) (b : Blade J)

theorem blade_weld :
    let t := owner J b
    Welds (foldedPlane J j (.inl t)) (foldedPlane J j (.inr b))
      (walls J j (.inl t)) (walls J j (.inr b)) (flange J b) (pivot J b) := by
  let z := socket J b
  let A := foldedPlane J j (.inl (owner J b))
  let B := foldedPlane J j (.inr b)
  let P := walls J j (.inl (owner J b))
  let Q := walls J j (.inr b)
  let x := flange J b
  let y := pivot J b
  obtain ⟨h,g⟩ := paired_ends J j b
  have ne : z.p ≠ z.q := by
    obtain ⟨_,_,_,_,r,_,q,_⟩ := (socket_spec J b).1.entry_sign
    change (socket J b).p ≠ (socket J b).q
    intro e
    rw [←e,r] at q
    exact lt_irrefl _ q
  have first : Weld A B (P (back x)) (tipWall J j b z.p) := by
    dsimp only [P,x,z]
    rw [(flange_read J j b).1,tipWall,ite_eq_left rfl]
    exact h.1
  have last : Weld A B (P (step x)) (tipWall J j b z.q) := by
    dsimp only [P,x,z]
    rw [(flange_read J j b).2,tipWall,ite_eq_right ne]
    exact g.1
  obtain ⟨s,t⟩ := pivot_read J j b
  change Welds A B P Q x y
  change Q (back y) = _ at s
  change Q (step y) = _ at t
  rcases blade_align J b with ⟨a,c,_,_⟩|⟨a,c,_,_⟩
  · rw [←a] at s
    rw [←c] at t
    refine ⟨false,?_⟩
    rintro (_|_)
    · change Weld A B (P (back x)) (Q (back y))
      rw [s];exact first
    change Weld A B (P (step x)) (Q (step y))
    rw [t];exact last
  rw [←a] at s
  rw [←c] at t
  refine ⟨true,?_⟩
  rintro (_|_)
  · change Weld A B (P (back x)) (Q (step y))
    rw [t];exact first
  change Weld A B (P (step x)) (Q (back y))
  rw [s];exact last

theorem blade_attachment (h : (build J).link i (.inr b)) :
    Welds (foldedPlane J j i) (foldedPlane J j (.inr b)) (walls J j i) (walls J j (.inr b))
      (outer J i (.inr b) h) (inner J i (.inr b) h) := by
  obtain rfl := (parent_iff.mp h).2
  exact blade_weld J j b

#print axioms blade_attachment
end PairedInteger.Strip.Topology
