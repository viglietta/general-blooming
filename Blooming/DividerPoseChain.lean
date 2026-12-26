import DividerPoseLocal
import DividerWall

noncomputable section
namespace SaddleMount.DividerPose
open SaddleKin SupportGuard
open Pair (abs_prod)

structure Pivot where
  d : V
  o : V
  sn : ℝ
  cs : ℝ

def Pivot.first (h : Pivot) (p : V) := cross h.d (sub p h.o)
def Pivot.second (h : Pivot) (p : V) := cross h.d (h.first p)
def Pivot.move (h : Pivot) (p : V) :=
  add h.o (transform h.d h.sn (1-h.cs) (sub p h.o))

def path (L : ℕ → Pivot) : ℕ → V → V
  | 0,p => p
  | n+1,p => path L n ((L n).move p)

variable {r i j D t x y z u v M : ℝ} {P : V} {h : Pivot}
    {T : ℕ → ℝ} {n : ℕ} {L : ℕ → Pivot}

structure Valid (r i j D t : ℝ) (h : Pivot) : Prop where
  direction : UnitBox h.d
  ox : |h.o.x| ≤ 2/r^3
  oy : |h.o.y| ≤ 2/r^3
  oz : |h.o.z| ≤ 2/r^3
  lever : |(h.first ⟨i,j,0⟩).z| ≤ D-2
  circle : h.sn^2+h.cs^2=1
  cosine : 0 ≤ h.cs
  sine : |h.sn| ≤ t

def reserve (r t : ℝ) := (64/r^3)*t
def Loose (i j : ℝ) (P : V) : Prop :=
  |P.x-i| ≤ 1/1000 ∧ |P.y-j| ≤ 1/1000 ∧ |P.z| ≤ 1

def Room (r i j t : ℝ) (P : V) : Prop :=
  |P.x-i| + reserve r t ≤ 1/1000 ∧ |P.y-j| + reserve r t ≤ 1/1000 ∧
    |P.z| + reserve r t ≤ 1

structure Box (r i j : ℝ) : Prop extends Pair.Small r where
  x : |i| ≤ 1/r
  y : |j| ≤ 1/r

structure Chain (r i j D : ℝ) (T : ℕ → ℝ) (L : ℕ → Pivot) (n : ℕ) : Prop where
  ok : ∀ m, m < n → Valid r i j D (T m) (L m)
  scales : Scales D T
  small : T n ≤ r^44

theorem Pivot.z_displacement (h : Pivot) (P : V) :
    (h.move P).z - P.z = delta h.sn h.cs (h.first P).z (h.second P).z := by
  simp only [move,add,transform,sm,sub,delta,first,second,cross]
  ring

theorem Valid.lever_est (e : Valid r i j D t h) (p : Loose i j P) :
    |(h.first P).z - (h.first ⟨i,j,0⟩).z| ≤ 1/500 := by
  have a := abs_prod e.direction.x p.2.1
  have b := abs_prod e.direction.y p.1
  simp only [Pivot.first,cross,sub]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp a,abs_le.mp b]

theorem Box.scale (S : Box r i j) : 1 ≤ 1/r^3 ∧ 1/r ≤ 1/r^3 := by
  have hr := S.pos
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith only [S.drop 3 0]
  · rw [div_le_div_iff₀ hr (by positivity)]
    linarith only [S.drop 3 1,hr]

theorem reserve_small (S : Pair.Small r) (e : t ≤ r^44) :
    reserve r t ≤ r^28/1000 := by
  have hr := S.pos
  apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 64/r^3)).trans
  rw [show 64/r^3*r^44 = 64*r^41 by field_simp]
  linarith only [S.drop 41 28,pow_pos hr 41]

theorem reserve_pos (S : Pair.Small r) (t' : 0 < t) : 0 < reserve r t := by
  have hr := S.pos
  unfold reserve
  positivity

theorem vector_bound {d x : V} (e : UnitBox d)
    (p : |x.x| ≤ M) (q : |x.y| ≤ M) (w : |x.z| ≤ M) :
    |(cross d x).x| ≤ 2*M ∧ |(cross d x).y| ≤ 2*M ∧ |(cross d x).z| ≤ 2*M := by
  have aux {a b c d : ℝ} (u : |a| ≤ 1) (v : |b| ≤ M) (w : |c| ≤ 1) (z : |d| ≤ M) :
      |a*b-c*d| ≤ 2*M := by
    apply (abs_sub _ _).trans
    linarith only [abs_prod u v,abs_prod w z]
  exact ⟨aux e.y w e.z q,aux e.z p e.x w,aux e.x q e.y p⟩

theorem Valid.arms (e : Valid r i j D t h) (S : Box r i j) (p : Loose i j P) :
    |(h.first P).x| ≤ 8/r^3 ∧ |(h.first P).y| ≤ 8/r^3 ∧
    |(h.second P).x| ≤ 16/r^3 ∧ |(h.second P).y| ≤ 16/r^3 ∧ |(h.second P).z| ≤ 16/r^3 := by
  have a : |(sub P h.o).x| ≤ 4/r^3 := by
    change |P.x-h.o.x| ≤ _
    rw [show 4/r^3 = 4*(1/r^3) by ring]
    have b := e.ox
    rw [show 2/r^3=2*(1/r^3) by ring] at b
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp p.1,abs_le.mp b,abs_le.mp S.x,S.scale]
  have b : |(sub P h.o).y| ≤ 4/r^3 := by
    change |P.y-h.o.y| ≤ _
    rw [show 4/r^3 = 4*(1/r^3) by ring]
    have b := e.oy
    rw [show 2/r^3=2*(1/r^3) by ring] at b
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp p.2.1,abs_le.mp b,abs_le.mp S.y,S.scale]
  have c : |(sub P h.o).z| ≤ 4/r^3 := by
    change |P.z-h.o.z| ≤ _
    rw [show 4/r^3 = 4*(1/r^3) by ring]
    have b := e.oz
    rw [show 2/r^3=2*(1/r^3) by ring] at b
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp p.2.2,abs_le.mp b,S.scale]
  obtain ⟨fx,fy,fz⟩ := vector_bound e.direction a b c
  have v := vector_bound e.direction fx fy fz
  rw [show 8/r^3 = 2*(4/r^3) by ring,show 16/r^3 = 2*(2*(4/r^3)) by ring]
  exact ⟨fx,fy,v⟩

theorem Valid.shift (e : Valid r i j D t h) (S : Box r i j) (p : Loose i j P)
    (small : t ≤ r^44) :
    |(h.move P).x-P.x| ≤ reserve r t / 2 ∧
    |(h.move P).y-P.y| ≤ reserve r t / 2 ∧ |(h.move P).z-P.z| ≤ D*t := by
  have hr := S.pos
  obtain ⟨a,b,c,d,f⟩ := e.arms S p
  have scl : t*(16/r^3) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ 16/r^3)).trans
    rw [show r^44*(16/r^3) = 16*r^41 by field_simp]
    linarith only [S.drop 41 0,pow_pos hr 41]
  have move {v w : ℝ} (a : |v| ≤ 8/r^3) (b : |w| ≤ 16/r^3) :
      |delta h.sn h.cs v w| ≤ reserve r t / 2 := by
    apply (abs_add_le _ _).trans
    have x := abs_prod e.sine a
    have y := (quadratic e.circle e.cosine e.sine b).trans
      (mul_le_mul_of_nonneg_left scl ((abs_nonneg _).trans e.sine))
    unfold reserve
    rw [show 64/r^3 = 8*(8/r^3) by ring]
    have aux : 1 ≤ 8/r^3 := by
      rw [show 8/r^3 = 8*(1/r^3) by ring]
      linarith only [S.scale]
    linarith only [x,y,mul_le_mul_of_nonneg_left aux ((abs_nonneg _).trans e.sine),
      (abs_nonneg _).trans e.sine]
  have vx : (h.move P).x-P.x = delta h.sn h.cs (h.first P).x (h.second P).x := by
    simp only [Pivot.move,add,transform,sm,sub,delta,Pivot.first,Pivot.second,cross]
    ring
  have vy : (h.move P).y-P.y = delta h.sn h.cs (h.first P).y (h.second P).y := by
    simp only [Pivot.move,add,transform,sm,sub,delta,Pivot.first,Pivot.second,cross]
    ring
  rw [vx,vy,Pivot.z_displacement]
  refine ⟨move a c,move b d,step_bound e.circle e.cosine e.sine ?_ f scl⟩
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp (e.lever_est p),abs_le.mp e.lever]

theorem reserve_growth (S : Pair.Small r) (g : Scales D T) (n : ℕ) :
    4*reserve r (T n) ≤ reserve r (T (n+1)) ∧
    D*T n+reserve r (T n) ≤ reserve r (T (n+1)) := by
  have hr := S.pos
  have impl : 1 ≤ 64/r^3 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [S.drop 3 0,pow_pos hr 3]
  have norm : 1000*T n ≤ T (n+1) := by
    linarith only [g.grow n,mul_le_mul_of_nonneg_right g.lever (g.pos n).le]
  have w := mul_le_mul_of_nonneg_left norm (by positivity : 0 ≤ 64/r^3)
  have h := mul_le_mul_of_nonneg_right impl (g.pos (n+1)).le
  unfold reserve
  constructor <;> linarith only [w,h,g.grow n,g.pos (n+1)]

theorem Room.loose (H : Room r i j t P) (S : Pair.Small r) (p : 0 < t) : Loose i j P := by
  have h := reserve_pos S p
  exact ⟨by linarith only [H.1,h],by linarith only [H.2.1,h],by linarith only [H.2.2,h]⟩

theorem chain_small (g : Scales D T) (k : T (n+1) ≤ r^44) : T n ≤ r^44 := by
  linarith only [k,g.grow n,mul_le_mul_of_nonneg_right g.lever (g.pos n).le,g.pos n]

theorem advance (S : Box r i j) (H : Room r i j (T (n+1)) P)
    (C : Chain r i j D T L (n+1)) :
    Room r i j (T n) ((L n).move P) := by
  have g := C.scales
  obtain ⟨a,b,c⟩ := (C.ok n (by omega)).shift S (H.loose S.toSmall (g.pos _))
    (chain_small g C.small)
  have grow := reserve_growth S.toSmall g n
  have h := reserve_pos S.toSmall (g.pos n)
  refine ⟨?_,?_,?_⟩
  · linarith only [abs_sub_le ((L n).move P).x P.x i,H.1,a,grow.1,h]
  · linarith only [abs_sub_le ((L n).move P).y P.y j,H.2.1,b,grow.1,h]
  · have e := abs_add_le (((L n).move P).z-P.z) P.z
    rw [sub_add_cancel] at e
    linarith only [e,H.2.2,c,grow.2]

theorem path_estimate (S : Box r i j) (H : Room r i j (T n) P) (C : Chain r i j D T L n) :
    |(path L n P).x-P.x| ≤ reserve r (T n) ∧ |(path L n P).y-P.y| ≤ reserve r (T n) ∧
    |(path L n P).z-P.z| ≤ T n/100 := by
  induction n generalizing P with
  | zero =>
    simp only [path,sub_self,abs_zero]
    have h := C.scales.pos 0
    exact ⟨(reserve_pos S.toSmall h).le,(reserve_pos S.toSmall h).le,by linarith only [h]⟩
  | succ n ih =>
    have g := C.scales
    have cap := chain_small g C.small
    have prev : Chain r i j D T L n := ⟨fun m hm => C.ok m (by omega),g,cap⟩
    obtain ⟨a,b,c⟩ := (C.ok n (by omega)).shift S (H.loose S.toSmall (g.pos _)) cap
    obtain ⟨p,q,v⟩ := ih (advance S H C) prev
    have grow := (reserve_growth S.toSmall g n).1
    have h := reserve_pos S.toSmall (g.pos n)
    rw [path]
    refine ⟨(abs_sub_le _ ((L n).move P).x _).trans ?_,
      (abs_sub_le _ ((L n).move P).y _).trans ?_,(abs_sub_le _ ((L n).move P).z _).trans ?_⟩
    · linarith only [a,p,grow,h]
    · linarith only [b,q,grow,h]
    · linarith only [c,v,g.grow n,mul_le_mul_of_nonneg_right g.lever (g.pos n).le,g.pos n]

#print axioms path_estimate

end SaddleMount.DividerPose
