import StripSocketPlan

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



theorem bits : lineBits J l ≤ normalBits (accuracy J j)-1 ∧ 1 ≤ sheetBits J := by
  have p := f.precision
  have t := raw_large J
  unfold normalBits sheetBits
  omega

theorem rim_line (i : Tile J) {k : ℕ} (h : k < sideCount J i) :
    RowFit (sheetBits J) (lineBits J l) (rimRaw J i k)
      (tangentPlane (originAt J j i) (rimRaw J i k) (accuracy J j)) (weight (rimRaw J i k)) := by
  have w := (rim_tangent f.level.room.digits (i:=i) ⟨k,h⟩).1
  have p := f.bits.1
  exact (w.mono (by omega)).row (rim_fit J i h) (rim_valid J i h).2.2

theorem band_line (t : DividerTree.Support (groups J)) {k : ℕ} (h : k < sideCount J (.inl t)) :
    LineFit (sheetBits J) (lineBits J l) (march J j t) (originPlane J j)
      (rimRaw J (.inl t) k) (band J j t (rimRaw J (.inl t) k)) := by
  have w := (rim_tangent f.level.room.digits (i:=.inl t) ⟨k,h⟩).1
  have v := (series_arm J j (Socket.turn t)).interval (Socket.head_le J t (rimRaw J (.inl t) k))
    (Socket.depth_bound t)
  have g := (Socket.add_control w v).row (rim_fit J _ h) (rim_valid J _ h).2.2 f.bits.2
  exact (g.loosen le_rfl f.bits.1).make_wall _ _ _

theorem upper_line (d : Bool) (i : Fin (groups J)) :
    let q : Tile J := .inl (some (d,i))
    let p : Tile J := .inl (before d i)
    LineFit (sheetBits J) (lineBits J l) (traceAt J j p) (originAt J j p)
      (rimRaw J p (sides J q).1) (stand J j (some (d,i))) := by
  intro q p
  have z : (sides J q).1 < sideCount J p :=
    (incidence J q (by simp [q,Scheme.root])).2.1
  rw [(across_stands J j d i).1,(pin_both J j d i).1]
  exact (f.rim_line p z).fresh_wall _ _ (by unfold crease;positivity)

theorem lower_line (d : Bool) (i : Fin (groups J)) :
    let q : Tile J := .inl (some (d,i))
    LineFit (sheetBits J) (lineBits J l) (traceAt J j q) (originAt J j q)
      (rimRaw J q (sides J q).2) (stand J j (before d i)) := by
  intro q
  let k := (sides J q).2
  let a := rimRaw J q k
  have z : k < sideCount J q := (incidence J q (by simp [q,Scheme.root])).2.2.1
  obtain ⟨t,s,n⟩ := rim_valid J q z
  have ne : (-a).1 ≠ 0 := neg_ne_zero.mpr n
  have r : dot (rawFace J q).1 (-a).1 = 0 := by
    change dot _ (- (rimRaw J q k).1) = _
    simp [dot] at s ⊢;linarith
  have g : value (label J q k) (-a) = 0 := by
    have u : value (label J q k) a = 0 := t.1
    simp [value,dot] at u ⊢;linarith
  have w := (tangent_fixed (f.near q) ne r g
    (rim_box (i:=q) f.level.room.digits ⟨k,z⟩) le_rfl).1.opposite
  have p := f.bits.1
  have h := (w.mono (show lineBits J l ≤ normalBits (accuracy J j) by omega)).row
    (rim_fit J q z) n
  rw [(across_stands J j d i).2,(pin_both J j d i).2]
  exact h.fresh_wall _ _ (by unfold crease; positivity)

#print axioms lower_line
end Planned
end PairedInteger.Strip.Topology
end
