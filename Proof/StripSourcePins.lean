import StripSourceRoots

noncomputable section
namespace SaddleMount.Strip.Source
open FreeNet.Distributed.DividerSpine EffectivePlane ExplicitNormal
open EffectivePlane (residual)

variable {C : Chain} {s : ℝ} {k B m : ℕ} {a : Plane} {right : Bool} {A : Cuts C m}
  {x y : R}

def rawCut (C : Chain) (right : Bool) (i : ℕ) : R :=
  let t := (FreeNet.Distributed.DividerSpine.slope C.I (i+1)+C.adjust i)/C.T
  if right then (-t,1,0) else (1,-t,0)

def projected (s : ℝ) (v : R) := v - (inner v (Z s)/len (Z s)) • Z s
def divisor (s : ℝ) (v : R) := (Real.sqrt (len (projected s v)))⁻¹ • projected s v

theorem projected_pos (C : Chain) (s : ℝ) (right : Bool) (i : ℕ) :
    0 < len (projected s (rawCut C right i)) := by
  have f (v : R) (h : v.1 = 1 ∨ v.2.1 = 1) (e : v.2.2 = 0) (t : ℝ) :
      0 < len (v-t • Z s) := by
    have a := sq_nonneg (v.1-t*(-s^10))
    have b := sq_nonneg (v.2.1-t*s^10)
    have w : 0 < (v.1-t*(-s^10))^2 + (v.2.1-t*s^10)^2 + t^2 := by
      by_cases q : t = 0
      · rcases h with h|h <;> simp [q,h] <;> positivity
      · exact add_pos_of_nonneg_of_pos (add_nonneg a b) (sq_pos_of_ne_zero q)
    simpa only [len,inner,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      Z,e,mul_one,zero_sub,neg_mul_neg,sq] using w
  exact f _ (by cases right <;> simp [rawCut]) (by cases right <;> rfl) _

theorem divisor_props (C : Chain) (s : ℝ) (right : Bool) (i : ℕ) :
    len (divisor s (rawCut C right i)) = 1 ∧
    inner (support s) (divisor s (rawCut C right i)) = 0 := by
  have p := projected_pos C s right i
  have f (v : R) : inner (Z s) (projected s v) = 0 := by
    have e (z : R) (t : ℝ) : inner z (v-t • z) = inner v z - t * len z := by
      simp [inner,len]; ring
    rw [projected,e,div_mul_cancel₀ _ (plane_pos s).ne',sub_self]
  have g (x y : R) (r t : ℝ) : inner (r • x) (t • y) = r*t*inner x y := by
    simp [inner]; ring
  rw [divisor,len_smul,inv_pow,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne',support,g,f,mul_zero]
  exact ⟨rfl,rfl⟩

theorem cut_constant (s : ℝ) (right : Bool) (A : Cuts C m) (j : Fin m) (u t : ℝ) :
    let v := divisor s (rawCut C right (A.mark j))
    inner (mark s right A j u) v = inner (mark s right A j t) v := by
  intro v
  have f (x y z : R) (r q : ℝ) : inner x (r • (y - q • z)) =
      r*(inner x y - q*inner x z) := by simp [inner]; ring
  have e (p : ℝ) : inner (mark s right A j p) (rawCut C right (A.mark j)) =
      C.I (A.mark j+1)+1/2 := by
    rw [mark_eq]
    have := C.T_pos
    cases right <;> simp [inner,rawCut,Chain.cut] <;> field_simp <;> ring
  rw [show v = divisor s (rawCut C right (A.mark j)) from rfl,divisor,projected,
    f,f,mark_plane,mark_plane,e,e]

theorem test_error {u : R} {v : ℝ} {p : Plane} (big : C.T ≤ 2^k) (size : box (5*C.T) x)
    (eq : inner x u = v) (n : close (EffectivePlane.step (normalBits k)) (lift p.1) u)
    (w : |(p.2:ℝ)-v| ≤ EffectivePlane.step (normalBits k)) : |residual p x| ≤ tolerance k/32 := by
  have r : residual p x = inner x (lift p.1-u) - ((p.2:ℝ)-v) := by
    rw [←eq]; simp [EffectivePlane.residual,inner]; ring
  have b := (le_div_iff₀ (by linarith only [C.T_pos] : 0 < 4096*C.T)).mp (fine_accuracy big)
  rw [r]
  apply ((abs_sub _ _).trans (add_le_add (box_inner size n) w)).trans
  linarith only [b,mul_lt_mul_of_pos_right C.T_gt (step_pos (normalBits k)),tol_positive k]

theorem ApproxRoot.test (r : ApproxRoot s k B a) (g : Ready s right A k) (j : Fin m)
    {u : ℝ} (size : box (5*C.T) (mark s right A j u)) :
    |residual a (mark s right A j u)| ≤ tolerance k/32 := by
  have h : EffectivePlane.step (normalBits k+4) ≤ EffectivePlane.step (normalBits k) := by
    unfold EffectivePlane.step
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  exact test_error g.2.2.1 size (support_intercepts right A j u)
    (box_mono (err_close (step_pos _).le r.2.2.1) h) (r.2.2.2.trans h)

def Pin (s : ℝ) (right : Bool) (A : Cuts C m) (j : Fin m) (k B : ℕ) (a n : Plane) :=
  dot n.1 n.1 = 1 ∧ dot n.1 a.1 = 0 ∧ planeBound (stripBits B k) n ∧
  close (EffectivePlane.step (normalBits k)) (lift n.1) (divisor s (rawCut C right (A.mark j))) ∧
  ∀ u : ℝ, box (5*C.T) (mark s right A j u) → |residual n (mark s right A j u)| ≤ tolerance k/32

theorem Ready.pin (g : Ready s right A k) (root : ApproxRoot s k B a) (j : Fin m) :
    ∃ n, Pin s right A j k B a n := by
  let d := divisor s (rawCut C right (A.mark j))
  have p := divisor_props C s right (A.mark j)
  let t := C.exit (A.mark j)
  have x : box (5*C.T) (mark s right A j t) := by
    simpa only [atOffset,mul_zero,add_zero] using
      offset_box g.2.1 g.1 right A j (by simpa using C.width.le : |(0:ℝ)| ≤ C.w)
  have y : box 1 d := by
    have e : err d 0 ≤ 1^2 := by rw [err,sub_zero,p.1,one_pow]
    simpa only [close,sub_zero] using err_close (by norm_num : (0:ℝ) ≤ 1) e
  have bound : |inner (mark s right A j t) d| ≤ 2^(k+4) := by
    rw [pow_add]
    linarith only [box_inner x y,C.T_pos,g.2.2.1]
  obtain ⟨n,hn,hp,⟨nx,ny⟩,hb⟩ := tangent_plane p.1 p.2 bound root.1 root.2.1.1 root.2.2.1
  exact ⟨n,hn,hp,hb,nx,fun u h => test_error g.2.2.1 h (cut_constant s right A j u t) nx ny⟩

theorem project_pair {n : Plane} (ha : dot a.1 a.1 = 1) (hn : dot n.1 n.1 = 1)
    (hp : dot n.1 a.1 = 0) (u : |residual a x| ≤ tolerance k / 32)
    (v : |residual n x| ≤ tolerance k / 32) :
    ∃ y : R, residual a y = 0 ∧ residual n y = 0 ∧ close (tolerance k/16) y x := by
  let r := residual a x
  let t := residual n x
  let y := x-r • lift a.1-t • lift n.1
  have id (p : Plane) : residual p y = residual p x - r*(dot a.1 p.1:ℝ) - t*(dot n.1 p.1:ℝ) := by
    rw [←lift_dot,←lift_dot]
    simp [y,EffectivePlane.residual,inner]
    ring
  have f {v : ℝ} {p : R} (h : |v| ≤ tolerance k / 32) (e : box 1 p) :
      box (tolerance k / 32) (v • p) := by
    have z {w : ℝ} (q : |w| ≤ 1) : |v*w| ≤ tolerance k/32 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) q).trans h
    exact ⟨z e.1,z e.2.1,z e.2.2⟩
  refine ⟨y,?_,?_,?_⟩
  · rw [id,ha,hp]; simp [r]
  · rw [id,hn,dot_comm a.1,hp]; simp [t]
  · have i : close (tolerance k/32) y (x-r • lift a.1) := by
      rw [close,show y-(x-r • lift a.1) = -(t • lift n.1) by unfold y; abel]
      simpa [box] using f v (unit_box hn)
    have h : close (tolerance k/32) (x-r • lift a.1) x := by
      rw [close,show x-r • lift a.1-x = -(r • lift a.1) by abel]
      simpa [box] using f u (unit_box ha)
    exact box_mono (close_triangle i h) (le_of_eq (by ring))

#print axioms Ready.pin
#print axioms project_pair
end SaddleMount.Strip.Source
end
