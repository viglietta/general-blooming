import StripPositiveBlade

noncomputable section
namespace PairedInteger.Strip.Socket
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.Hinge
open SaddleMount.Strip.Source
open SaddleMount.Strip (fresh)
open SaddleMount.Strip.Positive
open SaddleMount.EffectivePlane (Plane R lift inner lift_dot step step_pos)
open SaddleMount.ExplicitNormal (dot rotate reflect)
open SaddleKin (V Frame sm sq sub add)
open scoped Classical
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open ShellScale (tiny tiny_anti)
open ShellScale.Code (tileView)
open SaddleMount.EffectivePlane (cross)
open SaddleMount.ExplicitNormal (dot_comm dot_sub)
open SaddleMount.Strip (value)
open SaddleKin (frontN across coords)
open SaddleMount.Strip.Source.Station (supportRaw supportRaw_eq)
variable {m : ℕ} (J : SingleCut.Instance m)

theorem orthogonal_raw {a : Plane} {x : Vec} (h : dot x a.1 = 0) :
    SaddleKin.dot (asV x) (raw a) = 0 := by
  have z : inner (lift x) (lift a.1) = 0 := by rw [lift_dot,h,Rat.cast_zero]
  change inner (lift x) (weight a • lift a.1) = 0
  rw [show inner (lift x) (weight a • lift a.1) = weight a * inner (lift x) (lift a.1)
    by simp [inner];ring,z,mul_zero]

theorem orthogonal_cross (x y : Vec) : asV (cross x y) = SaddleKin.cross (asV x) (asV y) := by
  ext <;> simp [asV,SaddleKin.point,lift,cross,SaddleKin.cross]

theorem sizeOfCross {x y z : Vec} (h : dot z (cross x y) ≠ 0) :
    0 < len (SaddleKin.cross (asV x) (asV y)) := by
  have s : cross x y ≠ 0 := by
    intro e
    exact h (by rw [e];simp [dot])
  have u := SaddleMount.ExplicitNormal.positive s
  rw [←orthogonal_cross,len,SaddleKin.sq,sq_lift]
  exact Real.sqrt_pos_of_pos (by exact_mod_cast u)

theorem identify {p d g e : Vec} {v : V} (ne : dot e (cross d g) ≠ 0)
    (u : sq v = 1) (h : SaddleKin.dot (asV d) v = 0)
    (t : SaddleKin.dot (asV g) v = 0) (s : SaddleKin.dot (asV e) v ≤ 0) :
    raw (face p d g e) = v := by
  let a := face p d g e
  obtain ⟨_,r,q,c⟩ := face_plane p d g e
  have neg : dot e a.1 < 0 := c.trans_lt (neg_neg_of_pos (sq_pos_of_ne_zero ne))
  have z : a.1 ≠ 0 := by intro f;rw [f] at neg;simp [dot] at neg
  refine normal_unique (sizeOfCross ne) (normalized z) u (orthogonal_raw r)
    (orthogonal_raw q) h t ?_ s
  change inner (lift e) (weight a • lift a.1) < 0
  rw [show inner (lift e) (weight a • lift a.1) = weight a * inner (lift e) (lift a.1)
    by simp [inner];ring,lift_dot]
  exact mul_neg_of_pos_of_neg (weight_pos z) (by exact_mod_cast neg)

def hub (k : ℕ) := label J (Scheme.root J) k
def hubRaw := face (hub J 0) (hub J 1-hub J 0) (datum J).1 (hub J 2-hub J 0)
def oldDock := (explicit_scale J).dock

theorem hub_edge {r D : ℝ} (Z : Scheme J) (S : Scale J r D) (q : Blade J → ℝ) :
    let W := tileView Z S q (.inl none)
    Z.spatial S q (.inl none) (W.atNum 0) = coords (S.leftChain.onto r (9/10,8/10)) ∧
    Z.spatial S q (.inl none) (W.atNum 1) = coords (S.leftChain.onto r (8/10,9/10)) := by
  intro W
  have y : 3 ≤ W.size := count_three W
  have e := rim_support Z S q none _ _ (Z.spare_corners S)
  have v : (Z.baseSheet S none).outline.ordinal (Z.supportHead S none) (Z.spare_corners S).choose = 0 :=
    SaddlePolygon.Boundary.Outline.ordinal_base _ _
  rw [v] at e
  have w : (0+1) % (tileView Z S q (.inl none)).size = 1 :=
    Nat.mod_eq_of_lt (show 1 < W.size by omega)
  have z := e.2
  simp only [rim,w,Prod.mk.injEq] at z
  exact z

theorem first_pair :
    let S := explicit_scale J
    lift (hub J 0) = coords (S.leftChain.onto (sourceRadius (wire J)) (9/10,8/10)) ∧
    lift (hub J 1) = coords (S.leftChain.onto (sourceRadius (wire J)) (8/10,9/10)) := by
  intro S
  rw [hub,hub,label_spec,label_spec]
  exact hub_edge J (build J) S (initial J)

theorem old_inward {r D : ℝ} (Z : Scheme J) (S : Scale J r D) (q : Blade J → ℝ) (i : ℕ) :
    (S.dock.basis (Z.spatial S q (Scheme.root J) ((tileView Z S q (Scheme.root J)).atNum i))).1 ≤ 0 := by
  let W := tileView Z S q (Scheme.root J)
  have h : W.atNum i ∈ Z.support S none := W.P.mem (W.P.labels W.i (W.select i))
  exact (S.dock_front (W.atNum i)).trans_le (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos S.leftChain.T_pos.le (sub_nonpos.mpr h.1.2.2.2)) (Real.sqrt_nonneg _))

theorem inside_hub (i : ℕ) :
    ((oldDock J).basis (lift (hub J i))).1 ≤ 0 := by
  rw [hub,label_spec]
  exact old_inward J (build J) (explicit_scale J) (initial J) i

theorem across_hub : (oldDock J).x = frontN := SaddleKin.dock_x _ _ _

theorem normal_hub : raw (hubRaw J) = (oldDock J).x := by
  let F := oldDock J
  have u := (sizes J (.inl none)).1
  have z : dot (cross (hub J 1-hub J 0) (hub J 2-hub J 0)) (datum J).1 ≠ 0 :=
    base_turn J none (i:=0) (j:=1) (k:=2) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide)
  have h : dot (hub J 2-hub J 0) (cross (hub J 1-hub J 0) (datum J).1) ≠ 0 := by
    rw [show ∀ x y g, dot y (cross x g) = -dot (cross x y) g by
      intros; simp [cross,dot];ring]
    exact neg_ne_zero.mpr z
  have a : (F.basis (lift (hub J 0))).1 = 0 := by
    rw [(first_pair J).1]
    exact ((explicit_scale J).dock_front (9/10,8/10)).trans (by norm_num)
  have b : (F.basis (lift (hub J 1))).1 = 0 := by
    rw [(first_pair J).2]
    exact ((explicit_scale J).dock_front (8/10,9/10)).trans (by norm_num)
  have eq (i j : ℕ) : SaddleKin.dot (asV (hub J i-hub J j)) F.x =
      (F.basis (lift (hub J i))).1 - (F.basis (lift (hub J j))).1 := by
    rw [axis_minus,Frame.flip,dot_diff]
    change _ = SaddleKin.dot F.x (sub (asV _) F.origin) - SaddleKin.dot F.x (sub (asV _) F.origin)
    rw [dot_diff,dot_diff]
    ring
  apply identify h F.sx
  · rw [eq,b,a,sub_zero]
  · rw [across_hub]
    unfold datum asV
    rw [(supportRaw_eq _).1]
    simp only [SaddleMount.Strip.Source.Z,SaddleKin.point,frontN,SaddleKin.normalized,across,SaddleKin.dot,sm]
    ring
  rw [eq,a,sub_zero]
  exact inside_hub J 2

theorem offset_hub : offset (hubRaw J) = SaddleKin.dot (oldDock J).x (oldDock J).origin := by
  have e := point_raw (face_plane (hub J 0) (hub J 1-hub J 0) (datum J).1 (hub J 2-hub J 0)).1
  change SaddleKin.dot _ (raw (hubRaw J)) = offset (hubRaw J) at e
  rw [←e,normal_hub,Frame.flip,←sub_eq_zero,←dot_diff]
  change ((oldDock J).basis (lift (hub J 0))).1 = 0
  rw [(first_pair J).1]
  exact ((explicit_scale J).dock_front (9/10,8/10)).trans (by norm_num)

#print axioms normal_hub
#print axioms offset_hub
end PairedInteger.Strip.Socket
end
