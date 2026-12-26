import StripSocketStand

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open SaddleMount.EffectivePlane (Plane lift)
open SaddleMount.ExplicitNormal (dot)
open SaddleMount.Strip.Source (rootPlane normalBits carryPlanes)
open Socket (Near RowFit LineFit weight fixed)
open scoped Classical
set_option maxHeartbeats 310000
set_option synthInstance.maxSize 512

open SaddleMount.Strip (value parameter fresh)
open SaddleMount.Strip.Source (tangentPlane crease)
open FreeNet.Distributed.DividerSpine (before)
open Socket (Adjusted Target focus_line tangent_fixed)
variable {m : ℕ} {J : SingleCut.Instance m} {l j : ℕ}

namespace Planned
variable (f : Planned J l j)
include f




theorem outgoing_line (b : Blade J) {p x : Vec} {n : Plane}
    (u : Target (datum J) (socket J b).b n p x)
    (v : Socket.budget (datum J) (socket J b).b n p x ≤ allowance (socket J b))
    (h : Fits J j b n p x) :
    LineFit (sheetBits J) (lineBits J l) (march J j (owner J b)) (fixedBlade J j b)
      (Socket.tangent0 (datum J) n x) (wall J j b n x) := by
  have d : (allowanceWord J b).length ≤ countAll J :=
    table_cap (allowanceWord J) (FreeNet.Distributed.Twelve.ShellScale.Code.Serial.total b)
  rw [allowanceWord,Bridge.Emit.ones_length] at d
  have w : Socket.budget (datum J) (socket J b).b n p x ≤ rawBits J :=
    v.trans (d.trans (by unfold rawBits;omega))
  have g := f.precision
  have e : Near (normalBits (accuracy J j)) (datum J) (originPlane J j) :=
    (f.near (.inl none)).mono (by omega)
  have r : Near (normalBits (accuracy J j)) (socket J b).b (fixedBlade J j b) :=
    (f.near (.inr b)).mono (by omega)
  have z := focus_line (j:=lineBits J l) u w g r e h.2.2.2.1 h.2.2.2.2.2 (march J j (owner J b))
  exact z.loosen (by have := raw_large J;unfold sheetBits;omega) le_rfl

theorem tip_line (b : Blade J) (p : Vec) :
    LineFit (sheetBits J) (lineBits J l) (march J j (owner J b)) (fixedBlade J j b)
      (tipRaw (socket J b) p) (tipWall J j b p) := by
  obtain ⟨x,y⟩ := paired_ends J j b
  obtain ⟨t,w⟩ := (socket_spec J b).1.target
  simp only [tipWall,tipRaw]
  split
  · exact f.outgoing_line b t (Nat.le_add_right _ _) x
  exact f.outgoing_line b w (Nat.le_add_left _ _) y

omit f in
theorem blade_unlinked (b : Blade J) {k : ℕ} (h : k ≠ 0) :
    Free J (.inr b) k := by
  intro q a
  rcases a.2 with ⟨e,_⟩|⟨rfl,e⟩
  · rcases q with (_|⟨d,i⟩)|c <;> cases e
  exact h (e.symm.trans (blade_head J b))

theorem blade_line (b : Blade J) {k : ℕ} (h : k < sideCount J (.inr b)) :
    LineFit (sheetBits J) (lineBits J l) (traceAt J j (.inr b)) (originAt J j (.inr b))
      (referenceSide J (.inr b) k) (sidePlane J j (.inr b) k) := by
  change LineFit _ _ (march J j (owner J b)) (fixedBlade J j b)
    (bladeRaw J b k) (sidePlane J j (.inr b) k)
  by_cases z : k = 0
  · subst k
    have g : (build J).link (.inl (owner J b)) (.inr b) := rfl
    have y := (paired_read j g).2
    rw [blade_head] at y
    rw [y,bladeRaw,ite_eq_left rfl]
    exact (f.face (.inl (owner J b))).wall _ _
  rw [free_read j (blade_unlinked b z)]
  change LineFit _ _ _ _ _ (bladeWall J j b k)
  rw [bladeRaw,ite_eq_right z,bladeWall]
  by_cases c : k = 1
  · rw [ite_eq_left c,ite_eq_left c]
    exact f.tip_line b _
  rw [ite_eq_right c,ite_eq_right c]
  by_cases d : k+1 = sideCount J (.inr b)
  · rw [ite_eq_left d,ite_eq_left d]
    exact f.tip_line b _
  rw [ite_eq_right d,ite_eq_right d]
  exact (f.rim_line _ h).fresh_wall _ _ (by unfold parameter; positivity)

#print axioms blade_line
end Planned
end PairedInteger.Strip.Topology
end
