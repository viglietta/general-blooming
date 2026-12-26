import StripPositiveCarry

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
variable {A B D N : Plane} {k m : ℕ} {pin : Fin m → Plane}

theorem axis_plus (x y : Vec) : asV (x+y) = add (asV x) (asV y) := by
  ext <;> simp [asV,SaddleKin.point,lift,add]
theorem axis_minus (x y : Vec) : asV (x-y) = sub (asV x) (asV y) := by
  ext <;> simp [asV,SaddleKin.point,lift,sub]
theorem axis_times (u : ℚ) (x : Vec) : asV (u • x) = sm u (asV x) := by
  ext <;> simp [asV,SaddleKin.point,lift,sm]

theorem anchor_size (a : dot A.1 A.1 = 1) (n : dot N.1 N.1 = 1)
    (l : |A.2| ≤ (2:ℚ)^(k+4)) (r : |N.2| ≤ (2:ℚ)^(k+4)) :
    len (asV (anchor A N)) ≤ 2^(k+5) := by
  rw [anchor,axis_plus,axis_times,axis_times]
  apply (add_le _ _).trans
  rw [sm_len,sm_len,unit_len (unit_real a),unit_len (unit_real n),mul_one,mul_one,
    show k+5 = k+4+1 from rfl,pow_succ,mul_two]
  exact add_le_add (by exact_mod_cast l) (by exact_mod_cast r)

theorem advance_size (a : dot A.1 A.1 = 1) (n : dot N.1 N.1 = 1)
    (u : dot N.1 A.1 = 0) (l : |A.2| ≤ (2:ℚ)^(k+4)) (r : |N.2| ≤ (2:ℚ)^(k+4))
    (c : 3 ≤ k) (x : dot D.1 D.1 = 1) :
    let P := advance (rootHinge A N (crease k)) D
    dot P.1 P.1 = 1 ∧ sep (ray P) (ray D) ≤ 256*step k ∧
    |(P.2:ℝ)-(D.2:ℝ)| ≤ 256*step k := by
  intro P
  let B := fresh (crease k) A N
  have t : dot B.1 B.1 = 1 := (SaddleMount.Strip.Source.turn a n u (crease_square k)).1
  have h : (2:ℝ) ≤ crease k := by
    rw [crease,Rat.cast_pow,Rat.cast_ofNat]
    exact le_self_pow₀ (by norm_num) (by omega)
  have w := crease_move (k:=k) a n u
  have e : sep (ray P) (ray D) ≤ 8/(crease k:ℝ) := by
    have near : sep (ray A) (ray B) ≤ 1 := w.trans (div_le_one_of_le₀ h (by linarith only [h]))
    exact (rotation_estimate a t x near).trans ((mul_le_mul_of_nonneg_left w
      (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))
  have est : 8/(crease k:ℝ) * 2^(k+5) = 256*step k := by
    rw [crease,Rat.cast_pow,Rat.cast_ofNat,pow_add,two_mul,pow_add,step]
    field_simp
    ring
  refine ⟨(rotation_inner _ _ _ _).trans x,?_,?_⟩
  · rw [←est]
    exact e.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  have eq : (P.2:ℝ)-(D.2:ℝ) =
      SaddleKin.dot (sub (ray P) (ray D)) (asV (anchor A N)) := by
    rw [show sub (ray P) (ray D) = asV (P.1-D.1) by rw [axis_minus];rfl,sq_lift]
    change ((D.2+dot (P.1-D.1) (anchor A N):ℚ):ℝ)-(D.2:ℝ) = _
    rw [Rat.cast_add,add_sub_cancel_left]
  rw [eq,←est]
  exact (dot_le _ _).trans (mul_le_mul e (anchor_size a n l r) (nonneg _) (by positivity))

theorem Arm.route_size (v : Arm m k A pin) (l : |A.2| ≤ (2:ℚ)^(k+4))
    {i : ℕ} (h : i ≤ m) (x : dot D.1 D.1 = 1) :
    let P := carryPlanes (route A pin k i h) D
    dot P.1 P.1 = 1 ∧ sep (ray P) (ray D) ≤ i*(256*step k) ∧
    |(P.2:ℝ)-(D.2:ℝ)| ≤ i*(256*step k) := by
  induction i generalizing D with
  | zero => simpa [route,hinges,carryPlanes,x]
  | succ i ih =>
    let j : Fin m := ⟨i,h⟩
    let T := advance (rootHinge A (pin j) (crease k)) D
    obtain ⟨u,e,t⟩ := advance_size v.base (v.unit j) (v.surface j) l (v.bound j) v.bits x
    obtain ⟨q,f,g⟩ := ih (D:=T) (by omega) u
    simp only [route,hinges_cons A pin _ (show i < m from h),carryPlanes,Nat.cast_succ,add_mul,one_mul]
    exact ⟨q,(triangle _ (ray T) _).trans (add_le_add f e),
      (abs_sub_le _ (T.2:ℝ) _).trans (add_le_add g t)⟩

#print axioms Arm.route_size
end PairedInteger.Strip.Socket
end
