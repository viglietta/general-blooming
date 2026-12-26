import QuantEdge
import ApproxPair

noncomputable section
namespace SaddleMount.TrianglePair.Approx.Quant
open ExplicitNormal EffectivePlane

theorem cross_bound (a b : R) : len (crossR a b) ≤ len a * len b := by
  change inner _ _ ≤ _ * inner b b
  rw [Initial.lagrange,show inner b a = inner a b by simp only [inner]; ring]
  linarith only [sq_nonneg (inner a b)]

theorem triple_unit {a b c : R} {e : ℝ} (hb : len b = 1) (hc : len c = 1)
    (ha : len a ≤ e^2) (he : 0 ≤ e) : |triple a b c| ≤ e := by
  have y := cross_bound b c
  rw [hb,hc,one_mul] at y
  have t := (cauchy_sq a (crossR b c)).trans ((mul_le_of_le_one_right (nonneg a) y).trans ha)
  exact (sq_le_sq.mp t).trans (abs_of_nonneg he).le

theorem triple_error {a b c x y z : R} {e : ℝ}
    (ha : len a = 1) (hb : len b = 1) (hy : len y = 1) (hz : len z = 1)
    (he : 0 ≤ e)
    (u : err a x ≤ e^2) (v : err b y ≤ e^2) (w : err c z ≤ e^2) :
    |triple a b c - triple x y z| ≤ 3*e := by
  have eq : triple a b c - triple x y z =
      triple (a-x) y z + triple (b-y) z a + triple (c-z) a b := by
    simp [triple,inner,crossR]
    ring
  rw [eq]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (triple_unit hy hz u he) (triple_unit hz ha v he)))
    (triple_unit ha hb w he)).trans (by linarith))

theorem unit_lift {a : V} (h : dot a a = 1) : len (lift a) = 1 := by
  rw [lift_len,h,Rat.cast_one]

theorem determinant {a b c : Plane} {x y z : R} {k d : ℕ}
    (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1)
    (hy : len y = 1) (hz : len z = 1) (sep : step d ≤ |triple x y z|)
    (u : err (lift a.1) x ≤ step (k+d+3)^2)
    (v : err (lift b.1) y ≤ step (k+d+3)^2)
    (w : err (lift c.1) z ≤ step (k+d+3)^2) :
    step d / 2 ≤ |(det a b c : ℝ)| := by
  have t := triple_error (unit_lift ha) (unit_lift hb) hy hz (step_pos _).le u v w
  rw [triple_det] at t
  have h := step_down (show d+3 ≤ k+d+3 by omega)
  rw [step_split d 3,show step 3 = 1/8 by norm_num [step]] at h
  have e := abs_sub_abs_le_abs_sub (triple x y z) (det a b c : ℝ)
  rw [abs_sub_comm] at e
  linarith only [t,h,e,sep,step_pos d]

theorem meet_close {a b c : Plane} {x y z X : R} {k d : ℕ}
    (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1) (hc : dot c.1 c.1 = 1)
    (hy : len y = 1) (hz : len z = 1) (sep : step d ≤ |triple x y z|)
    (u : err (lift a.1) x ≤ step (k+d+3)^2)
    (v : err (lift b.1) y ≤ step (k+d+3)^2)
    (w : err (lift c.1) z ≤ step (k+d+3)^2)
    (ea : residual a X ^ 2 ≤ step (k+d+3)^2)
    (eb : residual b X ^ 2 ≤ step (k+d+3)^2)
    (ec : residual c X ^ 2 ≤ step (k+d+3)^2) :
    det a b c ≠ 0 ∧ err (lift (meet a b c)) X ≤ step k ^ 2 := by
  have t := determinant (a:=a) (b:=b) (c:=c) ha hb hy hz sep u v w
  have p := half_pos (step_pos d)
  have nz : det a b c ≠ 0 := by exact_mod_cast abs_pos.mp (p.trans_le t)
  refine ⟨nz,?_⟩
  rw [flip]
  have z := meet_error nz X ha hb hc ea eb ec
  have lo := pow_le_pow_left₀ p.le t 2
  rw [sq_abs] at lo
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos p)
  refine (mul_le_mul_of_nonneg_right lo (error_nonneg _ _)).trans (z.trans ?_)
  rw [step_split (k+d) 3,step_split,show step 3 = 1/8 by norm_num [step]]
  linarith only [sq_nonneg (step k * step d)]

def need (k d m : ℕ) := edgeBits (k+d+3) d m
def requestBits (k d m : ℕ) := k+d+3+m+5

structure Geometry (d m : ℕ) (A B C D X : R) : Prop where
  ab : step d^2 ≤ len (B-A)
  ac : step d^2 ≤ len (C-A)
  bd : step d^2 ≤ len (D-B)
  ax : len (X-A) ≤ (2:ℝ)^(2*m)
  bx : len (X-B) ≤ (2:ℝ)^(2*m)
  normal : ∃ u v w : R, len u = 1 ∧ len v = 1 ∧ len w = 1 ∧
    inner (A-X) u = 0 ∧ inner (B-X) u = 0 ∧
    inner (A-X) v = 0 ∧ inner (C-X) v = 0 ∧
    inner (B-X) w = 0 ∧ inner (D-X) w = 0 ∧ step d ≤ |triple u v w|

theorem solve_point {k d m : ℕ} {A B C D X : R} {a b c e ab ac be : V}
    (g : Geometry d m A B C D X)
    (hp : err (lift a) A ≤ step (need k d m)^2)
    (hq : err (lift b) B ≤ step (need k d m)^2)
    (hr : err (lift c) C ≤ step (need k d m)^2)
    (hs : err (lift e) D ≤ step (need k d m)^2)
    (h₁ : Seed a b ab) (h₂ : Seed a c ac) (h₃ : Seed b e be) :
    ∃ f l r : V, Bound (requestBits k d m) f ∧ Bound (requestBits k d m) l ∧
      Bound (requestBits k d m) r ∧
      let t := threePlanes a b c e ab ac be f l r
      t.good ∧ err (lift t.point) X ≤ step k^2 := by
  obtain ⟨u,v,w,hu,hv,hw,ua,ub,va,vc,wb,we,sep⟩ := g.normal
  obtain ⟨f,bf,nf,ef⟩ := choose_pencil (k:=k+d+3) h₁ hu ua ub hp hq g.ab g.ax
  obtain ⟨l,bl,nl,el⟩ := choose_pencil (k:=k+d+3) h₂ hv va vc hp hr g.ac g.ax
  obtain ⟨r,br,nr,er⟩ := choose_pencil (k:=k+d+3) h₃ hw wb we hq hs g.bd g.bx
  exact ⟨f,l,r,bf,bl,br,meet_close (a:=pencil ab a b f) (b:=pencil ac a c l)
    (c:=pencil be b e r) (seed_plane h₁ f).1 (seed_plane h₂ l).1 (seed_plane h₃ r).1
    hv hw sep nf nl nr ef el er⟩

#print axioms solve_point
end SaddleMount.TrianglePair.Approx.Quant
end
