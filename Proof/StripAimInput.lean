import StripAimLine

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

namespace Align
open Travel
variable {m R M ε : ℝ}

structure Matches (Z : Scheme I) (S : Scale I r D) (u : U) (m M ε : ℝ) where
  sheet : Tile I → Placement U
  initial : ∀ i p, (sheet i).f u p = p
  ends : ∀ i j, Z.link i j → ∃ x y p q,
    let P := pinAt Z S (rest I) j x
    let Q := pinAt Z S (rest I) j y
    m ≤ gap Q P ∧ rad P ≤ M ∧ gap p P ≤ ε ∧ gap q Q ≤ ε ∧
    (∀ t, (sheet j).f t p = (sheet i).f t p) ∧ (∀ t, (sheet j).f t q = (sheet i).f t q)

namespace Matches
variable (F : Matches Z S u m M ε)

def pins (i j : Tile I) (c : Carrier) : Prop :=
  ∃ x y : ℝ, x ≠ y ∧ ∀ v, v=x ∨ v=y → ∀ t,
    (F.sheet j).f t (c.f (pinAt Z S (rest I) j v)) =
    (F.sheet i).f t (c.f (pinAt Z S (rest I) j v))

theorem align (R : ℝ) (pos : 0 < m) (fine : 4*ε ≤ m) (j : Tile I) :
    ∃ c : Carrier, ∀ i, Z.link i j → F.pins i j c ∧
      ∀ x, rad x ≤ R → gap (c.f x) x ≤ allowance ε m R M := by
  by_cases k : j = Scheme.root I
  · refine ⟨Carrier.blank,fun i h => ?_⟩
    subst j
    have r := Z.rank h
    change _ + 1 = 0 at r
    omega
  obtain ⟨i,h⟩ := Z.predecessor j k
  obtain ⟨x,y,p,q,d,b,hp,hq,P,Q⟩ := F.ends i j h
  obtain ⟨c,a,⟨s,v⟩,good⟩ := direct (R:=R) pos fine d b hp hq
  refine ⟨c,fun k hk => ?_⟩
  obtain rfl := Z.link_unique h hk
  refine ⟨⟨x,y,?_,?_⟩,good⟩
  · intro e
    subst y
    have g := pos.trans_le d
    have w := square (pinAt Z S (rest I) j x) (pinAt Z S (rest I) j x)
    simp [sqDist] at w
    exact g.ne w.symm
  · rintro z (rfl|rfl) t
    · rw [a,P]
    · rw [v]
      exact sewn_all _ _ P Q s t

theorem redirect (pos : 0 < m) (fine : 4*ε ≤ m) (ep : 0 ≤ ε) (mh : 0 ≤ M) (rp : 0 ≤ R) :
    ∃ G : Redirect Z S (rest I) u, G.sheet = F.sheet ∧ G.Budget R (M+ε) (allowance ε m R M) := by
  choose c h using F.align R pos fine
  let G : Redirect Z S (rest I) u :=
    ⟨F.sheet,F.initial,c,fun i j e => (h j i e).1⟩
  refine ⟨G,rfl,by positivity,by unfold allowance; positivity,
    fun i j e => (h j i e).2,fun i j e => ?_⟩
  obtain ⟨x,y,p,q,d,b,hp,hq,P,Q⟩ := F.ends i j e
  exact ⟨p,(bound p _).trans ((add_le_add hp b).trans_eq (add_comm _ _)),P⟩

end Matches
end Align
end FreeNet.Distributed.Twelve.Hinge
end
