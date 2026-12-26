import StripSocketCorners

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

def rawBits := digitsNeeded J + 10*sourceBits (wire J) + countAll J + 32
def sheetBits := 20000*rawBits J

theorem raw_large : 32 ≤ rawBits J := by unfold rawBits;omega

theorem bound_tally {X : Type} {s : X → Complexity.Word} {n : X → ℕ}
    {I : ∀ i, SingleCut.Instance (n i)} (a : Start s I) : Tally s (fun x => sheetBits (I x)) :=
  (Tally.const s 20000).mul ((((Tally.length a.file).add
    ((Tally.const s 10).mul a.width.sourceBits)).add a.count_all).add (Tally.const s 32))

theorem fit_bound {n : ℕ} {v : Vec} (h : Bound n v) {l : ℕ} (g : 6*n + 2 ≤ l) :
    within l v := by
  rw [Socket.within,lift_len]
  exact (le_abs_self _).trans ((height_box (h.inner h)).trans
    (by rw [←pow_mul];apply pow_le_pow_right₀ (by norm_num);omega))

theorem face_bound {n : ℕ} {p d a e : Vec} (hd : Bound n d) (ha : Bound n a)
    (he : Bound n e) : Bound (19*n+6) (face p d a e).1 := by
  have f := hd.cross_height ha
  have g := (he.inner f).neg
  rw [←Rat.cast_neg] at g
  exact (f.smul g).mono (by omega)

theorem label_bound {k : ℕ} (h : k < sideCount J i) :
    Bound (rawBits J) (label J i k) :=
  (show Bound (digitsNeeded J) (label J i k) from label_height J i ⟨k,h⟩).mono
    (by unfold rawBits;omega)

theorem datum_bound : Bound (rawBits J) (datum J).1 := by
  have f (i : ℕ) : Height i ((radial (wire J)):ℝ) → Height (10*i)
      (((radial (wire J))^10:ℚ):ℝ) := by
    intro g
    rw [Rat.cast_pow]
    exact (g.pow 10).mono (by omega)
  have v : Height (sourceBits (wire J)) ((radial (wire J)):ℝ) := by
    rw [radial,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat]
    exact (Height.one.div (Height.two.pow _)).mono (by omega)
  have g := (f _ v).mono (show 10*sourceBits (wire J) ≤ rawBits J by unfold rawBits;omega)
  have u := g.neg
  rw [←Rat.cast_neg] at u
  exact ⟨u,g,by change Height (rawBits J) ((1:ℚ):ℝ);rw [Rat.cast_one];exact Height.one.mono (by omega)⟩

structure Counted (n : ℕ) (z : Bracket) : Prop where
  a : Bound n z.a.1
  p : Bound n z.p
  q : Bound n z.q
  l : Bound n z.l
  r : Bound n z.r
  x : Bound n z.x
  y : Bound n z.y

theorem counted (b : Blade J) : Counted (rawBits J) (socket J b) := by
  have v := (incidence J (.inr b) (by simp [Scheme.root])).2.1
  have w := around (sizes J (parent J (.inr b))).1 v
  have t := (sizes J (.inr b)).1
  refine ⟨datum_bound J,label_bound J _ v,label_bound J _ w.1,
    label_bound J _ w.2.1,label_bound J _ w.2.2.1,?_,?_⟩
  · simp only [socket,assemble]
    split <;> exact label_bound J _ (by omega)
  simp only [socket,assemble]
  split <;> exact label_bound J _ (by omega)

theorem blade_bound (b : Blade J) : Bound (40*rawBits J) (socket J b).b.1 := by
  have h := counted J b
  have u := raw_large J
  exact (face_bound (p:=(socket J b).p) (h.q.sub h.p) (h.x.sub h.p) (h.l.sub h.p)).mono (by omega)

theorem raw_bound : Bound (40*rawBits J) (rawFace J i).1 := by
  rcases i with t|b
  · exact (datum_bound J).mono (by omega)
  exact blade_bound J b

theorem rim_bound {k : ℕ} (hk : k < sideCount J i) :
    Bound (800*rawBits J) (rimRaw J i k).1 := by
  have r := raw_large J
  have w := around (sizes J i).1 hk
  have p := label_bound J i hk
  exact (face_bound (p:=label J i k) (((label_bound J i w.1).sub p).mono (by omega))
    (raw_bound J i) (((label_bound J i w.2.2.1).sub p).mono (by omega))).mono (by omega)

#print axioms rim_bound
end PairedInteger.Strip.Topology
end
