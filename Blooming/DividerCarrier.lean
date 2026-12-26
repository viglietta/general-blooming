import DividerReadTrace
import DividerPhysical

noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge
open SaddleKin SaddleMount SaddleMount.DividerPose DividerTree DividerSpine
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  (Z : Scheme I) (S : Scale I r D)

open SaddleShell Real

structure Carrier where
  f : Point ≃ₜ Point
  isom : Rigid f

namespace Carrier
def blank : Carrier := ⟨Homeomorph.refl _,fun _ _ => rfl⟩
def thenDo (A B : Carrier) : Carrier :=
  ⟨A.f.trans B.f,fun p q => (B.isom _ _).trans (A.isom p q)⟩

def swirl (c s : ℝ) (p : Point) := (c*p.1-s*p.2.1,s*p.1+c*p.2.1,p.2.2)
variable {c s : ℝ}

theorem twice (h : s^2+c^2=1) (p : Point) : swirl c (-s) (swirl c s p) = p := by
  rcases p with ⟨x,y,z⟩
  simp only [swirl,Prod.mk.injEq]
  exact ⟨by linear_combination x*h,by linear_combination y*h,trivial⟩

def rotate (h : s^2+c^2=1) : Carrier where
  f := ⟨⟨swirl c s,swirl c (-s),twice h,fun p => by
    simpa only [neg_neg] using twice (s:=-s) (c:=c) (by rw [neg_sq,h]) p⟩,
    by unfold swirl; fun_prop,by unfold swirl; fun_prop⟩
  isom := by
    intro p q
    change sqDist (swirl c s p) (swirl c s q) = _
    simp only [sqDist,swirl]
    linear_combination ((p.1-q.1)^2+(p.2.1-q.2.1)^2)*h

def turn (l : Axis) (x : Spin) (ok : Spin.valid l.d x) : Carrier :=
  let c := 1-sq l.d*x.2
  let s := √(sq l.d)*x.1
  have h : s^2+c^2=1 := by
    unfold c s
    rw [mul_pow,sq_sqrt l.pos.le]
    unfold Spin.valid at ok
    linear_combination sq l.d * ok
  thenDo ⟨l.frame.basis,l.frame.rigid⟩
    (thenDo (rotate h) ⟨l.frame.basis.symm,rigid_inv (show Rigid l.frame.basis from l.frame.rigid)⟩)

theorem turn_applies (l : Axis) (x : Spin) (ok : Spin.valid l.d x) (p : Point) :
    (turn l x ok).f p = l.act x p := by
  apply l.frame.basis.injective
  rw [l.acts]
  change l.frame.basis (l.frame.basis.symm (circleMap l.d x (l.frame.basis p))) = _
  rw [Homeomorph.apply_symm_apply]

end Carrier

theorem carrier_exists (a : Angles I) (p : Support (groups I)) :
    ∃ M : Carrier, ∀ x : V, M.f (coords x) = coords (mounted Z S a p x) := by
  suffices ∀ m : ℕ, ∀ p : Support (groups I), supportDepth p ≤ m →
      ∃ M : Carrier, ∀ x : V, M.f (coords x) = coords (mounted Z S a p x) from
    this _ p le_rfl
  intro m
  induction m with
  | zero =>
    rintro (_|⟨s,i⟩) e
    · exact ⟨Carrier.blank,fun _ => rfl⟩
    simp [supportDepth] at e
  | succ m ih =>
    rintro (_|⟨s,i⟩) e
    · exact ⟨Carrier.blank,fun _ => rfl⟩
    have d : supportDepth (before s i) ≤ m := by
      change i.val+1 ≤ m+1 at e
      unfold before
      split
      · exact Nat.zero_le _
      simp only [supportDepth]; omega
    obtain ⟨N,h⟩ := ih _ d
    refine ⟨(Carrier.turn (pivot Z S s i) (asSpin a s i) (valid_spin Z S a s i)).thenDo N,
      fun x => ?_⟩
    simp only [Carrier.thenDo,Homeomorph.trans_apply,Carrier.turn_applies,Axis.act,assemble]
    exact h _

def plateAt (a : Angles I) (p : Support (groups I)) := (carrier_exists Z S a p).choose

theorem ref (a : Angles I) (p : Support (groups I)) (x : V) :
    (plateAt Z S a p).f (coords x) = coords (mounted Z S a p x) :=
  (carrier_exists Z S a p).choose_spec x

theorem leaf_valid (i : Blade I) : Spin.valid (spindle Z S i).d ((Front.rig Z S).angles (home I) i) :=
  Spin.valid_dial _ _ _

def leafAt (a : Angles I) (i : Blade I) :=
  (Carrier.turn (spindle Z S i) ((Front.rig Z S).angles (home I) i)
    (leaf_valid Z S i)).thenDo (plateAt Z S a (Z.D.mount i))

theorem ref_leaf (a : Angles I) (i : Blade I) (x : SaddlePolygon.Point) :
    (leafAt Z S a i).f (coords (material Z S i x)) =
    Front.orbit Z S a ((Front.rig Z S).angles (home I)) i x := by
  simp only [leafAt,Carrier.thenDo,Homeomorph.trans_apply]
  rw [Carrier.turn_applies,Axis.act,ref,tip]
  rfl

def place {U : Type} [TopologicalSpace U] (E : Placement U) (M : Carrier) :
    Placement U where
  f t := M.f.trans (E.f t)
  rigid t p q := (E.rigid t _ _).trans (M.isom p q)
  cont _ := E.cont _
  back _ h := M.f.symm.continuous.comp (E.back _ h)

#print axioms carrier_exists
#print axioms ref_leaf
end FreeNet.Distributed.Twelve.Hinge
