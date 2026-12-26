import DividerPoseAffine

noncomputable section
namespace SaddleMount.DividerPose
open SaddleKin SupportGuard
open Pair (abs_prod)
open DividerSolve (Vec)

variable {r i j A B s t v a b c d ξ D : ℝ} {P : V} {T : ℕ → ℝ}
  {X : Vec} {C : Scene} {n : ℕ} {L : ℕ → Pivot}

def Inside (X : Vec) := ∀ i, |X i| ≤ 1

theorem goal_bound (p : Site r i A s) (q : Site r j B t) :
    |goal r i j s t| ≤ 10*r^18 := by
  have e := (abs_of_pos (pow_pos p.pos 24)).le
  have f := abs_prod p.tilt (abs_prod e p.signal)
  have g := abs_prod q.tilt (abs_prod e q.signal)
  unfold goal
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp (p.height q),abs_le.mp f,abs_le.mp g,
    p.drop 43 18,pow_pos p.pos 18]

def Approx (r i j s t : ℝ) (P : V) (a b c : ℝ) :=
  |P.x-(i+r^24*s+r^28*a)| ≤ r^28/100 ∧
  |P.y-(j+r^24*t+r^28*b)| ≤ r^28/100 ∧
  |P.z-(goal r i j s t+r^44*c)| ≤ 40*r^51

theorem left_approx (p : Site r i A s) (q : Site r j B t) (H : Inside X) :
    Approx r i j s t (frontL r i j A s t X) 0 (X 0) (X 2) := by
  have hy : |y r j t X| ≤ 1/(500*r) := (q.trial_h (H 0)).2
  have hz : |z r i j t X| ≤ 10*r^18 :=
    trial_v p.toSmall (p.height q) q.tilt q.signal (H 2)
  obtain ⟨a,b,c⟩ := p.left_est hy hz
  rw [show z r i j t X - slope r i*(r^24*s) = goal r i j s t+r^44*X 2 by
    unfold z goal; ring] at c
  unfold Approx
  rw [mul_zero,add_zero]
  exact ⟨a,b.trans (by linarith only [pow_pos p.pos 28]),c⟩

theorem right_approx (p : Site r i A s) (q : Site r j B t) (H : Inside X) :
    Approx r i j s t (frontR r i j B s t X) (X 1) 0 (X 3) := by
  have hu : |u r i s X| ≤ 1/(500*r) := (p.trial_h (H 1)).2
  have hw : |w r i j s X| ≤ 10*r^18 := by
    unfold w
    rw [sub_eq_add_neg,← neg_mul]
    exact trial_v p.toSmall (p.height q) (by rw [abs_neg]; exact p.tilt) p.signal (H 3)
  obtain ⟨a,b,c⟩ := q.right_est hu hw
  rw [show w r i j s X + slope r j*(r^24*t) = goal r i j s t+r^44*X 3 by
    unfold w goal; ring] at c
  unfold Approx
  rw [mul_zero,add_zero]
  exact ⟨b.trans (by linarith only [pow_pos p.pos 28]),a,c⟩

theorem Approx.room (e : Approx r i j s t P a b c) (p : Site r i A s)
    (q : Site r j B t) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (small : v ≤ r^44) : Room r i j v P := by
  have aux {z i x s : ℝ} (hx : |x| ≤ 1) (hs : |s| ≤ 4)
      (hz : |z-(i+r^24*s+r^28*x)| ≤ r^28/100) :
      |z-i|+reserve r v ≤ 1/1000 := by
    rw [← le_sub_iff_add_le]
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hz,reserve_small p.toSmall small,
      abs_le.mp (abs_prod (abs_of_pos (pow_pos p.pos 24)).le hs),
      abs_le.mp (abs_prod (abs_of_pos (pow_pos p.pos 28)).le hx),p.drop 24 0,p.drop 28 0]
  refine ⟨aux ha p.signal e.1,aux hb q.signal e.2.1,?_⟩
  rw [← le_sub_iff_add_le]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp e.2.2,abs_le.mp (goal_bound p q),
    abs_le.mp (abs_prod (abs_of_pos (pow_pos p.pos 44)).le hc),
    reserve_small p.toSmall small,p.drop 44 0,p.drop 28 0,p.drop 18 0,p.drop 51 0]

structure Scene.Ready (C : Scene) (D : ℝ) (T : ℕ → ℝ) : Prop where
  left : Site C.r C.i C.A C.s
  right : Site C.r C.j C.B C.t
  leftPath : Chain C.r C.i C.j D T C.L C.m
  rightPath : Chain C.r C.i C.j D T C.R C.n
  capL : T C.m ≤ C.r^44/10
  capR : T C.n ≤ C.r^44/10

theorem Scene.Ready.box (e : C.Ready D T) : Box C.r C.i C.j :=
  ⟨e.left.toSmall,e.left.index,e.right.index⟩

theorem Scene.Ready.spaceL (e : C.Ready D T) (hx : Inside X) :
    Room C.r C.i C.j (T C.m) (C.rawL X) :=
  (left_approx e.left e.right hx).room e.left e.right (by norm_num) (hx 0) (hx 2) e.leftPath.small

theorem Scene.Ready.spaceR (e : C.Ready D T) (hx : Inside X) :
    Room C.r C.i C.j (T C.n) (C.rawR X) :=
  (right_approx e.left e.right hx).room e.left e.right (hx 1) (by norm_num) (hx 3) e.rightPath.small

theorem Scene.Ready.driftL (e : C.Ready D T) (hx : Inside X) :
    |(C.left X).x-(C.rawL X).x| ≤ C.r^28/1000 ∧
    |(C.left X).y-(C.rawL X).y| ≤ C.r^28/1000 ∧
    |(C.left X).z-(C.rawL X).z| ≤ C.r^44/1000 := by
  obtain ⟨a,b,c⟩ := path_estimate e.box (e.spaceL hx) e.leftPath
  have h := reserve_small e.left.toSmall e.leftPath.small
  exact ⟨a.trans h,b.trans h,c.trans (by linarith only [e.capL])⟩

theorem Scene.Ready.driftR (e : C.Ready D T) (hx : Inside X) :
    |(C.right X).x-(C.rawR X).x| ≤ C.r^28/1000 ∧
    |(C.right X).y-(C.rawR X).y| ≤ C.r^28/1000 ∧
    |(C.right X).z-(C.rawR X).z| ≤ C.r^44/1000 := by
  obtain ⟨a,b,c⟩ := path_estimate e.box (e.spaceR hx) e.rightPath
  have h := reserve_small e.left.toSmall e.rightPath.small
  exact ⟨a.trans h,b.trans h,c.trans (by linarith only [e.capR])⟩

theorem normalize_error {h : ℝ} (p : 0 < h) (e : |a-h*b| ≤ h/20) :
    |a/h-b| ≤ 1/20 := by
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ p]
    linarith only [abs_le.mp e]
  · rw [sub_le_iff_le_add,div_le_iff₀ p]
    linarith only [abs_le.mp e]

theorem Scene.Ready.test (e : C.Ready D T) (hx : Inside X) (hξ : |ξ| ≤ C.r^44/100) :
    ∀ k, |C.residual ξ X k - X k| ≤ 1/20 := by
  have l : Approx _ _ _ _ _ (C.rawL X) 0 (X 0) (X 2) := left_approx e.left e.right hx
  have r : Approx _ _ _ _ _ (C.rawR X) (X 1) 0 (X 3) := right_approx e.left e.right hx
  obtain ⟨lx,ly,lz⟩ := e.driftL hx
  obtain ⟨rx,ry,rz⟩ := e.driftR hx
  have hr := e.left.pos
  intro k
  change |C.check ξ X k-X k| ≤ 1/20
  fin_cases k <;> simp [check,target, -one_div]
  · apply normalize_error (pow_pos hr 28)
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp l.2.1,abs_le.mp r.2.1,abs_le.mp ly,abs_le.mp ry,pow_pos hr 28]
  · apply normalize_error (pow_pos hr 28)
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp l.1,abs_le.mp r.1,abs_le.mp lx,abs_le.mp rx,pow_pos hr 28]
  · apply normalize_error (pow_pos hr 44)
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp l.2.2,abs_le.mp lz,abs_le.mp hξ,e.left.drop 51 44,
      pow_pos hr 44]
  · apply normalize_error (pow_pos hr 44)
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp r.2.2,abs_le.mp rz,abs_le.mp hξ,e.left.drop 51 44,
      pow_pos hr 44]

theorem Scene.Ready.solve (e : C.Ready D T) (hξ : |ξ| ≤ C.r^44/100) :
    ∃ X, Inside X ∧ C.left X = C.right X ∧ (C.left X).z = C.target ξ := by
  obtain ⟨X,hX,_,small⟩ := DividerSolve.cube_solve le_rfl (F:=C.residual ξ)
    (fun _ hx => e.test hx hξ)
  exact ⟨X,fun i => (small i).2.1.trans (by norm_num),C.zero_means ξ X e.left.pos hX⟩

#print axioms Scene.Ready.solve
end SaddleMount.DividerPose
