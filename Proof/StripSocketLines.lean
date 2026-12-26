import StripSocketBlade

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




theorem support_line (t : DividerTree.Support (groups J)) {k : ℕ} (h : k < sideCount J (.inl t)) :
    LineFit (sheetBits J) (lineBits J l) (traceAt J j (.inl t)) (originAt J j (.inl t))
      (referenceSide J (.inl t) k) (sidePlane J j (.inl t) k) := by
  change LineFit _ _ (march J j t) (originPlane J j) (standRaw J t k) _
  cases e : linked J (.inl t) k with
  | none =>
    rw [free_read j (free_iff.mp e),standRaw,e]
    exact f.band_line t h
  | some q =>
    have g := linked_iff.mp e
    have b := (incidence J q g.1).1
    rcases q with (_|⟨d,i⟩)|z
    · exact (g.1 rfl).elim
    · rw [standRaw,e]
      rcases g.2 with ⟨w,c⟩|⟨w,c⟩
      · change Sum.inl (β:=Blade J) (before d i) = Sum.inl t at w
        obtain rfl := Sum.inl.inj w
        rw [←c,(paired_read (i:=.inl (before d i)) j b).1]
        exact f.upper_line d i
      obtain rfl := Sum.inl.inj w
      rw [←c,(paired_read j b).2]
      exact f.lower_line d i
    rw [standRaw,e]
    rcases g.2 with ⟨w,c⟩|⟨w,_⟩
    · change Sum.inl (β:=Blade J) (owner J z) = Sum.inl t at w
      obtain rfl := Sum.inl.inj w
      rw [←c,(paired_read (i:=.inl (owner J z)) j b).1]
      exact (f.face (.inr z)).wall _ _
    cases w

theorem line (i : Tile J) (k : Fin (sideCount J i)) :
    LineFit (sheetBits J) (lineBits J l) (traceAt J j i) (originAt J j i)
      (referenceSide J i k.val) (sidePlane J j i k.val) := by
  rcases i with t|b
  · exact f.support_line t k.isLt
  exact f.blade_line b k.isLt

#print axioms line
end Planned
end PairedInteger.Strip.Topology
end
