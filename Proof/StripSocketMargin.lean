import StripSocketMeasure

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.EffectivePlane (Plane lift meet cross det inner lift_dot)
open SaddleMount.ExplicitNormal (dot dot_sub dot_comm positive)
open SaddleMount.Strip.Source (explicit_scale tangentPlane carryPlanes makeSide normFactor axial lateral)
open SaddleMount.Strip (parameter fresh)
open scoped Classical
set_option maxHeartbeats 290000
set_option synthInstance.maxSize 512

open SaddleMount.Strip (value)
open SaddlePolygon.Boundary (turn)
variable {m : ℕ} (J : SingleCut.Instance m) (i : Tile J)



open SaddleMount.Strip.Source (volume_gram)
open ShellScale (tiny_pos)
open SaddleMount.ExplicitNormal (dot_scale)



open SaddleMount.Strip.Source (sourceBits wire radial)
open SaddleMount.EffectivePlane (Bound lift_len)
open FreeNet.BitGrid (Height)
open ShellScale.Rational (height_box)
open Socket (within weight weight_lower safe tangent0)


theorem tangent_bound {n : ℕ} {a c : Plane} {x : Vec}
    (ha : Bound n a.1) (hc : Bound (40*n) c.1) (hx : Bound (n+n+1) x) (p : 32 ≤ n) :
    Bound (800*n) (tangent0 a c x).1 := by
  have h := (hx.inner hc).div (hx.inner ha)
  rw [←Rat.cast_div] at h
  exact (hc.sub (ha.smul h)).mono (by omega)

theorem tip_bound_aux {n : ℕ} (b : Bracket) (p : Vec) (z : Counted n b) (y : 32 ≤ n) :
    Bound (800*n) (tipRaw b p).1 := by
  unfold tipRaw
  split
  · refine tangent_bound z.a ?_ (z.x.sub z.p) y
    exact (face_bound (p:=b.p) (z.l.sub z.p)
      (z.a.mono (by omega)) (z.q.sub z.p)).mono (by omega)
  refine tangent_bound z.a ?_ (z.y.sub z.q) y
  exact (face_bound (p:=b.q) (z.r.sub z.q)
    (z.a.mono (by omega)) (z.p.sub z.q)).mono (by omega)

theorem tip_bound (b : Blade J) (p : Vec) : Bound (800*rawBits J) (tipRaw (socket J b) p).1 :=
  tip_bound_aux _ _ (counted J b) (raw_large J)

theorem reference_bound {k : ℕ} (hk : k < sideCount J i) :
    Bound (800*rawBits J) (referenceSide J i k).1 := by
  rcases i with t|b
  · change Bound _ (standRaw J t k).1
    unfold standRaw
    split
    · exact (blade_bound J _).mono (by omega)
    exact rim_bound J _ hk
  change Bound _ (bladeRaw J b k).1
  unfold bladeRaw
  split
  · exact (datum_bound J).mono (by omega)
  split
  · exact tip_bound J b _
  split
  · exact tip_bound J b _
  exact rim_bound J _ hk

theorem face_fit : Socket.within (sheetBits J) (rawFace J i).1 :=
  fit_bound (raw_bound J i) (by have := raw_large J;unfold sheetBits;omega)

theorem rim_fit {k : ℕ} (h : k < sideCount J i) :
    Socket.within (sheetBits J) (rimRaw J i k).1 :=
  fit_bound (rim_bound J i h) (by have := raw_large J;unfold sheetBits;omega)

theorem point_fit {k : ℕ} (h : k < sideCount J i) :
    Socket.within (sheetBits J) (label J i k) :=
  fit_bound (label_bound J i h) (by have := raw_large J;unfold sheetBits;omega)

theorem bit_safe {r : ℚ} (h : Height (sheetBits J) (r:ℝ)) (u : r ≠ 0) : safe (sheetBits J) r := by
  rcases lt_or_gt_of_ne (show (r:ℝ) ≠ 0 by exact_mod_cast u) with v|v
  · rw [safe,abs_of_neg v]
    exact ShellScale.height_floor h.neg (neg_pos.mpr v)
  rw [safe,abs_of_pos v]
  exact ShellScale.height_floor h v

theorem triple_margin {k : ℕ} (hk : k < sideCount J i) :
    safe (sheetBits J) (det (rawFace J i) (referenceSide J i (prevId (sideCount J i) k))
      (referenceSide J i k)) := by
  have p := (around (sizes J i).1 hk).2.1
  have h := raw_large J
  exact bit_safe J (((raw_bound J i).inner ((reference_bound J i p).cross_height
    (reference_bound J i hk))).mono (by unfold sheetBits;omega)) (reference_triple J i hk)

theorem side_margin {v k : ℕ} (hv : v < sideCount J i) (hk : k < sideCount J i) (u : v ≠ k)
    (w : successor J i v ≠ k) :
    value (label J i k) (referenceSide J i v) < 0 ∧
      safe (sheetBits J) (value (label J i k) (referenceSide J i v)) := by
  obtain ⟨p,_,t⟩ := reference_signed J i hv
  have g := t k hk u w
  have h := raw_large J
  refine ⟨g,bit_safe J ?_ g.ne⟩
  rw [←sub_zero (value _ _),←p,val_diff]
  exact (((label_bound J i hk).sub (label_bound J i hv)).inner (reference_bound J i hv)).mono
    (by unfold sheetBits;omega)

#print axioms triple_margin
#print axioms side_margin
end PairedInteger.Strip.Topology
end
