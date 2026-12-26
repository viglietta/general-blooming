import DividerPoseTrial

noncomputable section
namespace SaddleMount.DividerPose
open SaddleKin SupportGuard GuardChord
open Pair (abs_prod)
open DividerSolve (Vec)

variable {r i j s t v a b c d ξ D : ℝ} {P : V} {T : ℕ → ℝ}
  {X : Vec} {C : Scene} {n m : ℕ} {L : ℕ → Pivot}

def Pivot.arm (p : Pivot) (i j : ℝ) := (p.first ⟨i,j,0⟩).z

theorem last_shift (S : Box r i j) (H : Room r i j (T m) P)
    (e : Chain r i j D T L m) (order : m=n+1) :
    |(path L m P).z-P.z-(L n).sn*(L n).arm i j| ≤ T n/50 := by
  subst m
  have small := chain_small e.scales e.small
  have prev : Chain r i j D T L n :=
    ⟨fun k hk => e.ok k (by omega),e.scales,small⟩
  have old := (path_estimate S (advance S H e) prev).2.2
  have v := e.ok n (by omega)
  have h := H.loose S.toSmall (e.scales.pos _)
  have a := v.lever_est h
  have b := (v.arms S h).2.2.2.2
  have hr := S.pos
  have f : T n*(16/r^3) ≤ 1/200 := by
    apply (mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ 16/r^3)).trans
    rw [show r^44*(16/r^3) = 16*r^41 by field_simp]
    linarith only [S.drop 41 0,pow_pos hr 41]
  have d := own_error v.circle v.cosine v.sine (a.trans (by norm_num : (1:ℝ)/500 ≤ 1/200)) b f
  rw [← Pivot.z_displacement] at d
  rw [path,Pivot.arm]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp d,abs_le.mp old]

namespace Scene

def devL (C : Scene) (X : Vec) :=
  z C.r C.i C.j C.t X -
    (level C.r C.i C.j + slope C.r C.j*(y C.r C.j C.t X-C.j))

def devR (C : Scene) (X : Vec) :=
  -w C.r C.i C.j C.s X -
    (level C.r C.j C.i + slope C.r C.i*(u C.r C.i C.s X-C.i))

def Hit (C : Scene) (offset : ℝ) :=
  ∃ X, Inside X ∧ C.left X = C.right X ∧
    Crossing C.r offset (C.devL X) ∧ Crossing C.r offset (C.devR X)

theorem bias (S : Pair.Small r) (ha : |a| ≤ 40*r^51) (hk : |b| ≤ 2*r^19)
    (hc : |c| ≤ 1) (hd : d = a+b*(r^28*c) ∨ d = a-b*(r^28*c)) :
    |d| ≤ 3*r^47 := by
  have h := abs_prod hk (abs_prod (abs_of_pos (pow_pos S.pos 28)).le hc)
  rcases hd with rfl|rfl <;> apply abs_le.mpr <;> constructor <;>
    linarith only [abs_le.mp ha,abs_le.mp h,S.drop 51 47,pow_pos S.pos 51]

theorem Ready.materialL (e : C.Ready D T) (hx : Inside X)
    (slice : (C.left X).z = C.target ξ) :
    |ξ-((C.left X).z-(C.rawL X).z)-C.devL X| ≤ 3*C.r^47 := by
  have a : Approx _ _ _ _ _ (C.rawL X) 0 (X 0) (X 2) := left_approx e.left e.right hx
  apply bias e.left.toSmall a.2.2 e.right.tilt (hx 0)
  left
  rw [slice]
  unfold devL target y z goal
  ring

theorem Ready.materialR (e : C.Ready D T) (hx : Inside X)
    (slice : (C.right X).z = C.target ξ) :
    |ξ-((C.right X).z-(C.rawR X).z)+C.devR X| ≤ 3*C.r^47 := by
  have a : Approx _ _ _ _ _ (C.rawR X) (X 1) 0 (X 3) := right_approx e.left e.right hx
  apply bias e.left.toSmall a.2.2 e.left.tilt (hx 1)
  right
  rw [slice]
  unfold devR target u w goal level
  ring

theorem Ready.ordinary (e : C.Ready D T) : C.Hit (-(3/128)*C.r^44) := by
  have hr := e.left.pos
  obtain ⟨X,hx,eq,h⟩ := e.solve (by rw [abs_zero]; positivity : |(0:ℝ)| ≤ C.r^44/100)
  have a := e.materialL hx h
  have b := e.materialR hx ((congrArg V.z eq).symm.trans h)
  refine ⟨X,hx,eq,.ordinary rfl ?_,.ordinary rfl ?_⟩
  · apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp a,abs_le.mp (e.driftL hx).2.2,
      e.left.drop 47 44,pow_pos hr 44]
  · apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp b,abs_le.mp (e.driftR hx).2.2,
      e.left.drop 47 44,pow_pos hr 44]

theorem Ready.left_wall (e : C.Ready D T) (order : C.m=C.n+1)
    (floor : C.r^45 ≤ T C.n)
    (lever : (C.L C.n).sn * (C.L C.n).arm C.i C.j ≤ -(49/100)*T C.n) :
    C.Hit (T C.n/40) := by
  have g := e.leftPath.scales
  have cap : 1000*T C.n ≤ C.r^44/10 := by
    have k := e.capL
    rw [order] at k
    linarith only [k,g.grow C.n,mul_le_mul_of_nonneg_right g.lever (g.pos C.n).le]
  have wall := g.pos C.n
  have limit : T C.n ≤ C.r^44 := e.rightPath.small
  have target : |-(T C.n/4)| ≤ C.r^44/100 := by
    apply abs_le.mpr
    constructor <;> linarith only [cap,wall]
  obtain ⟨X,hx,eq,h⟩ := e.solve target
  have a := e.materialL hx h
  have b := e.materialR hx ((congrArg V.z eq).symm.trans h)
  have m := last_shift e.box (e.spaceL hx) e.leftPath order
  change |(C.left X).z-(C.rawL X).z-(C.L C.n).sn*(C.L C.n).arm C.i C.j| ≤ T C.n/50 at m
  have v := (path_estimate e.box (e.spaceR hx) e.rightPath).2.2
  change |(C.right X).z-(C.rawR X).z| ≤ T C.n/100 at v
  have p := pow_pos e.left.pos 47
  refine ⟨X,hx,eq,.guard _ wall limit rfl ?_ ?_,.guard _ wall limit rfl ?_ ?_⟩
  · linarith only [abs_le.mp a,abs_le.mp m,lever,floor,e.left.drop 47 45,p,wall]
  · linarith only [abs_le.mp a,abs_le.mp (e.driftL hx).2.2,e.left.drop 47 44,p,wall]
  · linarith only [abs_le.mp b,abs_le.mp v,floor,e.left.drop 47 45,p,wall]
  · linarith only [abs_le.mp b,abs_le.mp v,limit,e.left.drop 47 44,p,wall]

theorem Ready.right_wall (e : C.Ready D T) (order : C.n=C.m+1)
    (floor : C.r^45 ≤ T C.m)
    (lever : (C.R C.m).sn * (C.R C.m).arm C.i C.j ≥ (49/100)*T C.m) :
    C.Hit (T C.m/40) := by
  have g := e.rightPath.scales
  have cap : 1000*T C.m ≤ C.r^44/10 := by
    have k := e.capR
    rw [order] at k
    linarith only [k,g.grow C.m,mul_le_mul_of_nonneg_right g.lever (g.pos C.m).le]
  have wall := g.pos C.m
  have limit : T C.m ≤ C.r^44 := e.leftPath.small
  have target : |(T C.m/4)| ≤ C.r^44/100 := by
    apply abs_le.mpr
    constructor <;> linarith only [cap,wall]
  obtain ⟨X,hx,eq,h⟩ := e.solve target
  have a := e.materialL hx h
  have b := e.materialR hx ((congrArg V.z eq).symm.trans h)
  have m := last_shift e.box (e.spaceR hx) e.rightPath order
  change |(C.right X).z-(C.rawR X).z-(C.R C.m).sn*(C.R C.m).arm C.i C.j| ≤ T C.m/50 at m
  have v := (path_estimate e.box (e.spaceL hx) e.leftPath).2.2
  change |(C.left X).z-(C.rawL X).z| ≤ T C.m/100 at v
  have p := pow_pos e.left.pos 47
  refine ⟨X,hx,eq,.guard _ wall limit rfl ?_ ?_,.guard _ wall limit rfl ?_ ?_⟩
  · linarith only [abs_le.mp a,abs_le.mp v,floor,e.left.drop 47 45,p,wall]
  · linarith only [abs_le.mp a,abs_le.mp v,limit,e.left.drop 47 44,p,wall]
  · linarith only [abs_le.mp b,abs_le.mp m,lever,floor,e.left.drop 47 45,p,wall]
  · linarith only [abs_le.mp b,abs_le.mp (e.driftR hx).2.2,e.left.drop 47 44,p,wall]

#print axioms Ready.ordinary
#print axioms Ready.left_wall
#print axioms Ready.right_wall
end Scene
end SaddleMount.DividerPose
