import StripRobustSolve

noncomputable section
namespace SaddleMount.DividerPose.Scene
open SaddleKin SupportGuard GuardChord
open DividerSolve (Vec)
set_option maxHeartbeats 420000

namespace Patch
variable {C : Scene} (p : Patch C) {D ξ : ℝ} {T : ℕ → ℝ} {X : Vec}


def Hit (offset : ℝ) :=
  ∃ X, Inside X ∧ p.left X = p.right X ∧
    Crossing C.r offset (C.devL X) ∧ Crossing C.r offset (C.devR X)

theorem materialL (e : C.Ready D T) (hx : Inside X)
    (slice : (p.left X).z = C.target ξ) :
    |ξ-((C.left X).z-(C.rawL X).z)-C.devL X| ≤ 4*C.r^47 := by
  have h : (C.left X).z = C.target (ξ-((p.left X).z-(C.left X).z)) := by
    rw [slice,target,target]
    ring
  have b := e.materialL hx h
  have c := (p.nearL X hx).2.2
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp b,abs_le.mp c,e.left.drop 51 47,pow_pos e.left.pos 47]

theorem materialR (e : C.Ready D T) (hx : Inside X)
    (slice : (p.right X).z = C.target ξ) :
    |ξ-((C.right X).z-(C.rawR X).z)+C.devR X| ≤ 4*C.r^47 := by
  have h : (C.right X).z = C.target (ξ-((p.right X).z-(C.right X).z)) := by
    rw [slice,target,target]
    ring
  have b := e.materialR hx h
  have c := (p.nearR X hx).2.2
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp b,abs_le.mp c,e.left.drop 51 47,pow_pos e.left.pos 47]

theorem ordinary (e : C.Ready D T) : p.Hit (-(3/128)*C.r^44) := by
  have hr := e.left.pos
  obtain ⟨X,hx,eq,h⟩ := p.solve e (by rw [abs_zero]; positivity : |(0:ℝ)| ≤ C.r^44/100)
  have a := p.materialL e hx h
  have b := p.materialR e hx ((congrArg V.z eq).symm.trans h)
  refine ⟨X,hx,eq,.ordinary rfl ?_,.ordinary rfl ?_⟩
  · apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp a,abs_le.mp (e.driftL hx).2.2,
      e.left.drop 47 44,pow_pos hr 44]
  · apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp b,abs_le.mp (e.driftR hx).2.2,
      e.left.drop 47 44,pow_pos hr 44]

theorem left_wall (e : C.Ready D T) (order : C.m=C.n+1)
    (floor : C.r^45 ≤ T C.n)
    (lever : (C.L C.n).sn * (C.L C.n).arm C.i C.j ≤ -(49/100)*T C.n) :
    p.Hit (T C.n/40) := by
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
  obtain ⟨X,hx,eq,h⟩ := p.solve e target
  have a := p.materialL e hx h
  have b := p.materialR e hx ((congrArg V.z eq).symm.trans h)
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

theorem right_wall (e : C.Ready D T) (order : C.n=C.m+1)
    (floor : C.r^45 ≤ T C.m)
    (lever : (C.R C.m).sn * (C.R C.m).arm C.i C.j ≥ (49/100)*T C.m) :
    p.Hit (T C.m/40) := by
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
  obtain ⟨X,hx,eq,h⟩ := p.solve e target
  have a := p.materialL e hx h
  have b := p.materialR e hx ((congrArg V.z eq).symm.trans h)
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

end Patch
#print axioms Patch.ordinary
#print axioms Patch.left_wall
#print axioms Patch.right_wall
end SaddleMount.DividerPose.Scene
end
