import StripPositiveBuild

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open FreeNet.Distributed.DividerSpine (Chain Cuts before)
open SaddleMount.EffectivePlane (Plane R lift lift_dot cross residual)
open SaddleMount.ExplicitNormal (dot dot_comm dot_sub dot_scale)
open SaddleMount.Strip (value value_smul)
open SaddleMount.Strip.Source (explicit_scale wire radial radial_spec sourceRadius tangentPlane)
open SaddleMount.Strip.Source.Station (Chart cutRaw supportRaw_eq)
open scoped Classical
set_option maxHeartbeats 460000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}

theorem face_multiple {a : Plane} {p d e g : Vec}
    (h : a.1 ≠ 0) (s : dot d a.1 = 0) (w : dot g a.1 = 0) (q : value p a = 0)
    (v : dot e a.1 ≤ 0) (l : dot (cross d e) g ≠ 0) :
    ∃ t : ℚ, 0 < t ∧ face p d g e = t • a := by
  let z := cross d g
  have f : dot e z ≠ 0 := by
    rw [show dot e z = -dot (cross d e) g by simp only [z,dot,cross];ring]
    exact neg_ne_zero.mpr l
  let u := dot z a.1 / dot a.1 a.1
  have r := SaddleMount.ExplicitNormal.positive h
  have a₁ : z = u • a.1 := by
    have y : dot z a.1 • a.1 = dot a.1 a.1 • z := normal_line s w
    rw [show u • a.1 = (dot a.1 a.1)⁻¹ • (dot z a.1 • a.1) by
      unfold u; rw [smul_smul,div_eq_inv_mul],y,inv_smul_smul₀ r.ne']
  have y : 0 < -(dot e z)*u := by
    have b : dot e z = u*dot e a.1 := by rw [a₁,dot_comm,dot_scale,dot_comm a.1]
    rw [b] at f ⊢
    have g := neg_pos.mpr (lt_of_le_of_ne v (right_ne_zero_of_mul f))
    rw [show -(u*dot e a.1)*u = (-dot e a.1)*u^2 by ring]
    exact mul_pos g (sq_pos_of_ne_zero (left_ne_zero_of_mul f))
  refine ⟨_,y,?_⟩
  have b : -(dot e z) • z = (-(dot e z)*u) • a.1 := by rw [←smul_smul,←a₁]
  change (-(dot e z) • z,dot p (-(dot e z) • z)) = _
  rw [b,dot_comm p,dot_scale,dot_comm a.1,show dot p a.1 = a.2 from sub_eq_zero.mp q]
  rfl

theorem neighboring {a : Plane} {p q r g : Vec} (ne : a.1 ≠ 0)
    (u : dot g a.1 = 0) (x : value p a = 0) (y : value q a = 0) (sign : value r a ≤ 0)
    (w : dot (cross (q-p) (r-p)) g ≠ 0) :
    ∃ t : ℚ, 0 < t ∧ face p (q-p) g (r-p) = t • a := by
  apply face_multiple ne _ u x _ w
  · rw [dot_sub,sub_eq_zero.mp x,sub_eq_zero.mp y,sub_self]
  rw [dot_sub,sub_eq_zero.mp x]
  exact sign

theorem rim_multiple (t : DividerTree.Support (groups J)) {k : ℕ}
    (hk : k < sideCount J (.inl t)) {a : Plane} (ne : a.1 ≠ 0)
    (u : dot (datum J).1 a.1 = 0)
    (x : value (edge J (.inl t) k).1 a = 0) (y : value (edge J (.inl t) k).2 a = 0)
    (sign : ∀ r, value (label J (.inl t) r) a ≤ 0) :
    ∃ v : ℚ, 0 < v ∧ rimRaw J (.inl t) k = v • a := by
  obtain ⟨h1,_,h2,ij,_,_,ik,jk⟩ := around (sizes J (.inl t)).1 hk
  have T := base_turn J t hk h1 h2 ij ik jk
  apply neighboring ne u x _ (sign _) T
  rw [next_mod hk]
  exact y

open SaddleMount.EffectivePlane (len)
open SaddleMount.Strip.Source (Z rawCut projected projected_pos plane_pos)
open SaddleMount.Strip.Source.Station (supportRaw)

theorem cutter {C : Chain} {s : ℚ} {d : Bool} (h : Chart s d C) (n : ℕ) :
    (cutRaw s d n).1 ≠ 0 ∧ dot (supportRaw s).1 (cutRaw s d n).1 = 0 := by
  constructor
  · intro h₀
    have a := projected_pos C s d n
    rw [←(h.cut_eq n).1,h₀] at a
    simp [len,SaddleMount.EffectivePlane.inner,lift] at a
  suffices (dot (supportRaw s).1 (cutRaw s d n).1:ℝ) = 0 by exact_mod_cast this
  have e (z v : R) (t : ℝ) : SaddleMount.EffectivePlane.inner z (v-t • z) = SaddleMount.EffectivePlane.inner v z - t * len z := by
    simp [SaddleMount.EffectivePlane.inner,len]; ring
  rw [←lift_dot,(supportRaw_eq s).1,(h.cut_eq n).1,projected,e,div_mul_cancel₀ _ (plane_pos s).ne',sub_self]

theorem cutter_gap {C : Chain} {s : ℚ} {d : Bool} (h : Chart s d C)
    {q : ℕ} (A : Cuts C q) (i : Fin q) (z : SaddlePolygon.Point) :
    residual (cutRaw s d (A.mark i)) (SaddleKin.coords (C.onto s z)) =
      if d then A.gap i z.2 z.1 else A.gap i z.1 z.2 := by
  have f (x y z : R) (t : ℝ) : SaddleMount.EffectivePlane.inner x (y-t • z) =
      SaddleMount.EffectivePlane.inner x y - t * SaddleMount.EffectivePlane.inner x z := by
    simp [SaddleMount.EffectivePlane.inner];ring
  have e : SaddleMount.EffectivePlane.inner (SaddleKin.coords (C.onto s z)) (Z s) = 1/(s:ℝ)^3 := by
    simp [SaddleMount.EffectivePlane.inner,SaddleKin.coords,Chain.onto,Z];ring
  rw [SaddleMount.EffectivePlane.residual,(h.cut_eq _).1,(h.cut_eq _).2,projected,f,e,sub_sub_sub_cancel_right]
  cases d <;> simp [SaddleMount.EffectivePlane.inner,SaddleKin.coords,Chain.onto,rawCut,Cuts.gap,Chain.cut] <;>
    field_simp [C.T_pos.ne'] <;> ring

#print axioms cutter_gap
end PairedInteger.Strip.Topology


