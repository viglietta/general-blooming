import StripSocketOrientation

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

theorem face_level (k : ℕ) :
    value (label J i k) (rawFace J i) = 0 := by
  rcases i with p|b
  · exact base_zero J p k
  · exact (socket_spec J b).2 k

theorem raw_nonzero : (rawFace J i).1 ≠ 0 := by
  rcases i with p|b
  · change (datum J).1 ≠ 0
    intro e
    have := congrArg (fun v : Vec => v.2.2) e
    exact one_ne_zero (α:=ℚ) this
  · exact (socket_spec J b).1.target.1.raw.2.1

theorem area_ne {p q r : Vec} (v : 0 < area (lift p) (lift q) (lift r)) :
    cross (q-p) (r-p) ≠ 0 := by
  have e : SaddleKin.cross (SaddleKin.sub (pt (lift q)) (pt (lift p)))
      (SaddleKin.sub (pt (lift r)) (pt (lift p))) = pt (lift (cross (q-p) (r-p))) := by
    ext <;> simp [SaddleKin.cross,SaddleKin.sub,pt,SaddleKin.point,cross,lift]
  intro h
  rw [area,e,h] at v
  simp [SaddleMount.Strip.Positive.len,SaddleKin.sq,SaddleKin.dot,pt,SaddleKin.point,lift] at v

theorem area_normal {p q r : Vec} {a : Plane}
    (v : 0 < area (lift p) (lift q) (lift r)) (ha : a.1 ≠ 0) (hp : value p a = 0)
    (hq : value q a = 0) (hr : value r a = 0) :
    dot (r-p) (cross (q-p) a.1) ≠ 0 := by
  have w := positive (area_ne v)
  have u := positive ha
  have t : dot (q-p) a.1 = 0 := by rw [←val_diff,hp,hq,sub_zero]
  have z : dot (r-p) a.1 = 0 := by rw [←val_diff,hp,hr,sub_zero]
  have e := volume_gram (r-p,0) (q-p,0) a
  simp only [det,dot_comm a.1 (r-p),z,t] at e
  have b (x y : Vec) : dot (cross x y) (cross x y) =
      dot x x * dot y y - dot y x ^2 := by simp [dot,cross];ring
  rw [b] at w
  intro g
  rw [g] at e
  linarith only [e,mul_pos u w]

theorem rim_valid {k : ℕ} (h : k < sideCount J i) :
    Supports J i k (rimRaw J i k) ∧ dot (rawFace J i).1 (rimRaw J i k).1 = 0 ∧
      (rimRaw J i k).1 ≠ 0 := by
  let l := successor J i k
  let r := successor J i l
  obtain ⟨hl,_,hr,kl,_,_,kr,lr⟩ := around (sizes J i).1 h
  have z := (tiny_pos _).trans_le (nominal_area J (i:=i) (a:=⟨k,h⟩) (b:=⟨l,hl⟩) (c:=⟨r,hr⟩)
    (fun e => kl (congrArg Fin.val e)) (fun e => kr (congrArg Fin.val e)) (fun e => lr (congrArg Fin.val e)))
  have ne := area_normal z (raw_nonzero J i) (face_level J i k) (face_level J i l) (face_level J i r)
  obtain ⟨p,q,t,u⟩ := face_plane (label J i k) (label J i l-label J i k)
    (rawFace J i).1 (label J i r-label J i k)
  have w : dot (label J i r-label J i k) (rimRaw J i k).1 < 0 :=
    u.trans_lt (neg_neg_of_pos (sq_pos_of_ne_zero ne))
  change value (label J i k) (rimRaw J i k) = 0 at p
  refine ⟨signed_edge J i h (u:=r) hr p ?_ ?_,t,?_⟩
  · rw [←sub_zero (value _ _),←p, val_diff,p]
    exact q
  · rw [←sub_zero (value _ _),←p,val_diff,p];exact w
  · intro x
    rw [x] at w
    simp [dot] at w

#print axioms rim_valid
end PairedInteger.Strip.Topology
end
