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
variable {A B D N : Plane} {k m : ℕ} {pin : Fin m → Plane}
open SaddleMount.Develop (Hinge applyPath)
open SaddleMount.EffectivePlane (err lift_len)

theorem rotation_distance {x y z : Vec} (hx : dot x x = 1) (hy : dot y y = 1)
    (near : sep (asV x) (asV y) ≤ 1) :
    sep (asV (rotate x y z)) (asV z) ≤ 4*len (asV z)*sep (asV x) (asV y) := by
  have h := unit_real hx
  have u := unit_real hy
  have a : 0 < len (asV x) := (unit_len h).symm ▸ zero_lt_one
  obtain ⟨b,c⟩ := Align.halfway h u near
  have r : asV (x+y) = add (asV x) (asV y) := by
    ext <;> simp [asV,SaddleKin.point,lift,add]
  have e : SaddleKin.normalized (asV x) = asV x := by
    ext <;> simp [SaddleKin.normalized,h,sm]
  rw [SaddleMount.ExplicitNormal.rotate,cast_reflect _ _ (r.symm ▸ b),r,cast_reflect _ _ a,e]
  have p := Align.reflect_error (Align.normalizes b) h (Align.reflect (asV x) (asV z))
  rw [Align.twice h,Align.reflect_len h] at p
  exact p.trans (mul_le_mul_of_nonneg_left c (mul_nonneg (by norm_num) (nonneg _)))

theorem single_distance (a : dot A.1 A.1 = 1) (n : dot N.1 N.1 = 1)
    (u : dot N.1 A.1 = 0) (l : |A.2| ≤ (2:ℚ)^(k+4)) (r : |N.2| ≤ (2:ℚ)^(k+4))
    (c : 3 ≤ k) {p : Vec} (h : len (asV p) ≤ 2^k) :
    sep (asV ((rootHinge A N (crease k)).act p)) (asV p) ≤ 512*step k := by
  let B := fresh (crease k) A N
  have t : dot B.1 B.1 = 1 := (SaddleMount.Strip.Source.turn a n u (crease_square k)).1
  have g : (2:ℝ) ≤ crease k := by
    rw [crease,Rat.cast_pow,Rat.cast_ofNat]
    exact le_self_pow₀ (by norm_num) (by omega)
  have w := crease_move (k:=k) a n u
  have q : sep (ray A) (ray B) ≤ 1 := w.trans (div_le_one_of_le₀ g (by linarith only [g]))
  let o := anchor A N
  have y : len (asV (p-o)) ≤ 2^(k+6) := by
    rw [axis_minus]
    apply (sub_le _ _).trans
    apply (add_le_add h (anchor_size a n l r)).trans
    rw [pow_add,pow_add]
    linarith only [show (0:ℝ) ≤ 2^k by positivity]
  have z : sep (asV ((rootHinge A N (crease k)).act p)) (asV p) =
      sep (asV (rotate A.1 B.1 (p-o))) (asV (p-o)) := by
    change len (sub (asV (o+_)) _) = len _
    rw [axis_plus,axis_minus p o]
    congr 1
    ext <;> simp only [sub,add,o,B,rootHinge] <;> ring
  rw [z]
  refine (rotation_distance a t q).trans ?_
  apply (mul_le_mul (mul_le_mul_of_nonneg_left y (by norm_num : (0:ℝ) ≤ 4)) w
    (sep_nonneg _ _) (by positivity)).trans_eq
  rw [crease,Rat.cast_pow,Rat.cast_ofNat,pow_add,two_mul,pow_add,step]
  field_simp
  ring

theorem movement (p q : Vec) : sep (asV p) (asV q)^2 = err (lift p) (lift q) := by
  rw [sep,len_sq,←axis_minus,SaddleKin.sq,sq_lift,err,
    show lift p - lift q = lift (p-q) by ext <;> simp [lift],lift_len]

theorem move_sep (l : List Hinge) (p q : Vec) :
    sep (asV (applyPath l p)) (asV (applyPath l q)) = sep (asV p) (asV q) := by
  apply (sq_eq_sq₀ (sep_nonneg _ _) (sep_nonneg _ _)).mp
  rw [movement,movement,moved_err]

theorem Arm.route_distance (v : Arm m k A pin) (l : |A.2| ≤ (2:ℚ)^(k+4))
    {i : ℕ} (h : i ≤ m) {p : Vec} (e : len (asV p) ≤ 2^k) :
    sep (asV (applyPath (route A pin k i h) p)) (asV p) ≤ i*(512*step k) := by
  induction i with
  | zero => simp [route,hinges,applyPath,sep_self]
  | succ i ih =>
    let t : Fin m := ⟨i,h⟩
    let L := route A pin k i (by omega)
    have s := single_distance v.base (v.unit t) (v.surface t) l (v.bound t) v.bits e
    simp only [route,hinges_cons A pin _ (show i < m from h),applyPath,Nat.cast_succ,add_mul,one_mul]
    apply (triangle _ (asV (applyPath L p)) _).trans
    unfold L route
    rw [move_sep]
    exact (add_le_add s (ih (by omega))).trans_eq (add_comm _ _)

theorem point_budget {k j i : ℕ} (h : i + (j+1) + 30 ≤ k) :
    i*(512*step k) ≤ step (j+11) := by
  have g := pin_budget h
  have v : step (j+11) = 2*step (j+1+11) := by
    rw [show j+1+11 = j+11+1 by omega,step,step,pow_succ _ (j+11)]
    field_simp
  rw [v]
  linarith only [g,step_pos (normalBits k)]

theorem march_distance (J : SingleCut.Instance m) (j : ℕ) (t : DividerTree.Support (groups J))
    {p : Vec} (h : dot p p ≤ ((2:ℚ)^accuracy J j)^2) :
    err (lift (applyPath (march J j t) p)) (lift p) ≤ step (j+11)^2 := by
  let k := accuracy J j
  have z : |(rootPlane (datum J) k).2| ≤ (2:ℚ)^(k+4) :=
    (record_bound (datum J) k (normalBits k+4)).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  have x : len (asV p) ≤ 2^k := by
    apply (sq_le_sq₀ (nonneg _) (by positivity)).mp
    rw [len_sq,SaddleKin.sq,sq_lift]
    exact_mod_cast h
  have u := (series_arm J j (turn t)).route_distance z (depth_bound t) x
  have g := point_budget (i:=depth t) (k:=k) (j:=j) (by
    have a := (station_count J).2.2
    have b := depth_bound t
    unfold k accuracy shellBits sourceBits extra
    unfold stations stages at *
    omega)
  rw [←movement]
  exact pow_le_pow_left₀ (sep_nonneg _ _) (u.trans g) 2

#print axioms march_distance
end PairedInteger.Strip.Socket
end
