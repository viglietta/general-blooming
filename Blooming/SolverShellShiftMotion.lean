import DividerPoseChain

noncomputable section
namespace SaddleMount.DividerPose.Stability
open SaddleKin SupportGuard
open Pair (abs_prod)
set_option maxHeartbeats 500000

def Within (M : ℝ) (P : V) : Prop := |P.x| ≤ M ∧ |P.y| ≤ M ∧ |P.z| ≤ M

def Near (E : ℝ) (P Q : V) : Prop :=
  |P.x-Q.x| ≤ E ∧ |P.y-Q.y| ≤ E ∧ |P.z-Q.z| ≤ E

structure Calm (M t : ℝ) (h : Pivot) : Prop where
  d : UnitBox h.d
  o : Within M h.o
  circle : h.sn^2+h.cs^2 = 1
  cosine : 0 ≤ h.cs
  sine : |h.sn| ≤ t

variable {M N t u : ℝ} {P Q R : V} {h : Pivot}

theorem Within.pos (p : Within M P) : 0 ≤ M := (abs_nonneg _).trans p.1

theorem Within.mono (p : Within M P) (e : M ≤ N) : Within N P :=
  ⟨p.1.trans e,p.2.1.trans e,p.2.2.trans e⟩

theorem Near.mono (p : Near M P Q) (e : M ≤ N) : Near N P Q :=
  ⟨p.1.trans e,p.2.1.trans e,p.2.2.trans e⟩

theorem Near.trans (p : Near M P Q) (q : Near N Q R) : Near (M+N) P R := by
  have e {x y z : ℝ} (a : |x-y| ≤ M) (b : |y-z| ≤ N) : |x-z| ≤ M+N := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp a,abs_le.mp b]
  exact ⟨e p.1 q.1,e p.2.1 q.2.1,e p.2.2 q.2.2⟩

theorem Near.within (p : Near M P Q) (q : Within N Q) : Within (M+N) P := by
  have e {x y : ℝ} (a : |x-y| ≤ M) (b : |y| ≤ N) : |x| ≤ M+N := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp a,abs_le.mp b]
  exact ⟨e p.1 q.1,e p.2.1 q.2.1,e p.2.2 q.2.2⟩

theorem Calm.mono (e : Calm M t h) (a : M ≤ N) : Calm N t h :=
  ⟨e.d,e.o.mono a,e.circle,e.cosine,e.sine⟩

theorem Calm.near (e : Calm M t h) (a : t ≤ 1) (p : Within M P) :
    Near (12*M*t) (h.move P) P := by
  have diff {x y : ℝ} (u : |x| ≤ M) (v : |y| ≤ M) : |x-y| ≤ 2*M := by
    exact (abs_sub x y).trans ((add_le_add u v).trans_eq (two_mul _).symm)
  have pp : Within (2*M) (sub P h.o) :=
    ⟨diff p.1 e.o.1,diff p.2.1 e.o.2.1,diff p.2.2 e.o.2.2⟩
  obtain ⟨fx,fy,fz⟩ := vector_bound e.d pp.1 pp.2.1 pp.2.2
  obtain ⟨sx,sy,sz⟩ := vector_bound e.d fx fy fz
  have move {v w : ℝ} (b : |v| ≤ 2*(2*M)) (c : |w| ≤ 2*(2*(2*M))) :
      |delta h.sn h.cs v w| ≤ 12*M*t := by
    apply (abs_add_le _ _).trans
    have s := (abs_nonneg _).trans e.sine
    have x := abs_prod e.sine b
    have y := (quadratic e.circle e.cosine e.sine c).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ((abs_nonneg _).trans c) a) s)
    linarith only [x,y]
  have vx : (h.move P).x-P.x = delta h.sn h.cs (h.first P).x (h.second P).x := by
    simp only [Pivot.move,add,transform,sm,sub,delta,Pivot.first,Pivot.second,cross]
    ring
  have vy : (h.move P).y-P.y = delta h.sn h.cs (h.first P).y (h.second P).y := by
    simp only [Pivot.move,add,transform,sm,sub,delta,Pivot.first,Pivot.second,cross]
    ring
  rw [Near,vx,vy,Pivot.z_displacement]
  exact ⟨move fx sx,move fy sy,move fz sz⟩

theorem path_near {n : ℕ} {L : ℕ → Pivot} (ht : 0 ≤ t) (a : t ≤ 1)
    (p : Within M P) (ok : ∀ m < n, Calm M t (L m)) :
    Near (32^n*M*t) (path L n P) P := by
  induction n generalizing M P with
  | zero =>
    have u := p.pos
    simpa only [Near,path,sub_self,abs_zero,pow_zero,one_mul,and_self] using mul_nonneg u ht
  | succ n ih =>
    have h := (ok n (Nat.lt_succ_self n)).near a p
    have m := p.pos
    have u := mul_le_of_le_one_right (show 0 ≤ 12*M by positivity) a
    have v : Within (13*M) ((L n).move P) :=
      (h.within p).mono (by linarith only [u])
    have w (j : ℕ) (e : j < n) : Calm (13*M) t (L j) :=
      (ok j (Nat.lt_succ_of_lt e)).mono (by linarith only [m])
    rw [path]
    refine ((ih v w).trans h).mono ?_
    rw [pow_succ]
    have z := mul_nonneg m ht
    have l := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 32) (n:=n)) z
    linarith only [l,z]

#print axioms Calm.near
#print axioms path_near
end SaddleMount.DividerPose.Stability
