import StripSocketRaw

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



theorem corners_transverse {a b c : Plane} {p q r : Vec} (u : a.1 ≠ 0)
    (e : value p a = 0) (f : value q a = 0) (g : value r a = 0)
    (x : value p b = 0) (y : value q b = 0) (z : value r b < 0)
    (l : value p c = 0) (v : value q c < 0) (w : value r c = 0) :
    det a b c ≠ 0 := by
  have t (s d n h j : Vec) : dot s (cross d n) * dot s (cross h j) =
      dot s s * (dot h d * dot j n - dot j d * dot h n)
      - dot h s * (dot s d * dot j n - dot j d * dot s n)
      + dot j s * (dot s d * dot h n - dot h d * dot s n) := by
    simp [dot,cross];ring
  have b' := t a.1 b.1 c.1 (q-p) (r-p)
  rw [←det,←val_diff,←val_diff,←val_diff,←val_diff,←val_diff,←val_diff,e,f,g,x,y,l,w,
    sub_self,zero_mul,zero_mul,sub_zero,sub_zero,zero_mul,sub_zero,add_zero,zero_sub] at b'
  intro h
  exact mul_ne_zero (positive u).ne' (neg_ne_zero.mpr (mul_ne_zero z.ne v.ne))
    (by rw [←b',h,zero_mul])

theorem prev_next {k : ℕ} (h : k < sideCount J i) :
    successor J i (prevId (sideCount J i) k) = k := by
  let w : Fin (sideCount J i) := ⟨k,h⟩
  exact (congrArg (successor J i) (prev_back J i w)).trans
    ((next_step J i (back w)).trans (congrArg Fin.val (step_back w)))

theorem reference_triple {k : ℕ} (h : k < sideCount J i) :
    det (rawFace J i) (referenceSide J i (prevId (sideCount J i) k)) (referenceSide J i k) ≠ 0 := by
  have t := prev_next J i h
  obtain ⟨hl,hr,_,kl,kr,lr,_⟩ := around (sizes J i).1 h
  obtain ⟨x,y,z⟩ := reference_signed J i hr
  obtain ⟨a,b,c⟩ := reference_signed J i h
  rw [t] at y z
  exact corners_transverse (raw_nonzero J i) (face_level J i k) (face_level J i _)
    (face_level J i _) y x (z _ hl lr.symm kl) a (c _ hr kr lr) b

#print axioms reference_triple
end PairedInteger.Strip.Topology
end
