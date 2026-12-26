import StripLinkMoves

noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge
open SaddleKin SaddleMount SaddleMount.DividerPose DividerTree DividerSpine
open SaddleShell
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {U : Type} [TopologicalSpace U]

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  {Z : Scheme I} {S : Scale I r D} {u : U} {a : Angles I}

def pinAt (Z : Scheme I) (S : Scale I r D) (a : Angles I) (j : Tile I) (x : ℝ) : Point :=
  (frameAt (Z:=Z) (S:=S) a j).f ((axle Z S j).line x)

structure Redirect (Z : Scheme I) (S : Scale I r D) (a : Angles I) (u : U) where
  sheet : Tile I → Placement U
  initial : ∀ i p, (sheet i).f u p = p
  shift : Tile I → Carrier
  pins : ∀ i j, Z.link i j → ∃ x y : ℝ, x ≠ y ∧
    ∀ v, v = x ∨ v = y → ∀ t,
      (sheet j).f t ((shift j).f (pinAt Z S a j v)) =
      (sheet i).f t ((shift j).f (pinAt Z S a j v))

theorem support_earlier (s : Bool) (i : Index I) :
    supportDepth (before s i) < supportDepth (some (s,i)) := by
  change supportDepth (before s i) < i.val+1
  unfold before
  split
  · exact Nat.zero_lt_succ _
  · simp only [supportDepth]; omega

namespace Redirect
variable (F : Redirect Z S a u)

def spine : (i : Support (groups I)) → Placement U
  | none => F.sheet (.inl none)
  | some (s,i) =>
    Placement.adjust (F.shift (.inl (some (s,i)))) (F.sheet (.inl (before s i)))
      (F.sheet (.inl (some (s,i)))) (spine (before s i))
termination_by i => supportDepth i
decreasing_by exact support_earlier s i

def lift : Tile I → Placement U
  | .inl i => F.spine i
  | .inr b => Placement.adjust (F.shift (.inr b)) (F.sheet (.inl (Z.D.mount b)))
      (F.sheet (.inr b)) (F.spine (Z.D.mount b))

theorem step {i j : Tile I} (e : Z.link i j) :
    F.lift j = Placement.adjust (F.shift j) (F.sheet i) (F.sheet j) (F.lift i) := by
  rcases i with p|p <;> rcases j with z|b
  · obtain ⟨s,k,rfl,rfl⟩ := e
    simp only [lift]
    rw [spine]
  · change p = Z.D.mount b at e
    subst p
    rfl
  · exact False.elim e
  · exact False.elim e

theorem initial_spine (i : Support (groups I)) (p : Point) : (F.spine i).f u p = p := by
  match i with
  | none =>
    rw [spine]
    exact F.initial _ _
  | some (s,i) =>
    rw [spine,Placement.adjust_fixed _ _ _ _ (by rw [F.initial,F.initial])]
    exact initial_spine (before s i) p
termination_by supportDepth i
decreasing_by exact support_earlier s i

theorem at_home (i : Tile I) (p : Point) : (F.lift i).f u p = p := by
  rcases i with i|b
  · exact F.initial_spine i p
  · rw [lift,Placement.adjust_fixed _ _ _ _ (by rw [F.initial,F.initial])]
    exact F.initial_spine _ p

def hold (i : Tile I) := place (F.lift i) (frameAt (Z:=Z) (S:=S) a i)

theorem fixed {i j : Tile I} (e : Z.link i j) :
    sewn (axle Z S j) (F.hold i) (F.hold j) := by
  obtain ⟨x,y,n,h⟩ := F.pins i j e
  have f (v : ℝ) (hv : v = x ∨ v = y) (t : U) :
      (F.hold j).f t ((axle Z S j).line v) = (F.hold i).f t ((axle Z S j).line v) := by
    simp only [hold,place,Homeomorph.trans_apply,F.step e]
    exact (Placement.adjust_fixed _ _ _ _ (h v hv t)).trans (congrArg ((F.lift i).f t) (linked a e v))
  exact ⟨x,y,n,f x (Or.inl rfl),f y (Or.inr rfl)⟩

end Redirect
end FreeNet.Distributed.Twelve.Hinge
end
