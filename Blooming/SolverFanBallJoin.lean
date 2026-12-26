import SolverFanBallFold
import SolverDeformBall
import ShellChart

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

open Fold (outer localize half)
structure PageMap where
  solid : Set Point
  skin : Set Point
  seam : ℝ → ℝ → Point
  f : Point → Point
  cont : ContinuousOn f box3
  inj : InjOn f box3
  full : f '' box3 = solid
  sides : f '' outer = skin
  spine : ∀ x z, x ∈ UnitRange → z ∈ UnitRange → f (x,1,z) = seam x z

structure Joined (A B : PageMap) : Prop where
  seam : ∀ x z, x ∈ UnitRange → z ∈ UnitRange → A.seam x z = B.seam (1-x) z
  only : ∀ p ∈ A.solid ∩ B.solid, ∃ x ∈ UnitRange, ∃ z ∈ UnitRange, p = A.seam x z

namespace Joined
variable {A B : PageMap} (h : Joined A B) {p q : Point}

def page (A B : PageMap) (d : Bool) := if d then B else A

def piece (A B : PageMap) (d : Bool) := (page A B d).f ∘ localize d

include h in
theorem cross (a : p ∈ half false) (b : q ∈ half true) :
    piece A B false p = piece A B true q ↔ p = q := by
  have e (x z : ℝ) (i : x ∈ UnitRange) (j : z ∈ UnitRange) :
      A.f (x,1,z) = B.f (1-x,1,z) := by
    rw [A.spine _ _ i j,h.seam _ _ i j,B.spine (1-x) z ⟨sub_nonneg.mpr i.2,
      sub_le_self _ i.1⟩ j]
  have u := Fold.mem.mp a
  have v := Fold.mem.mp b
  change A.f (localize false p) = B.f (localize true q) ↔ _
  constructor
  · intro w
    have g : A.f (localize false p) ∈ A.solid ∩ B.solid := by
      rw [← A.full,← B.full]
      exact ⟨⟨_,u,rfl⟩,⟨_,v,w.symm⟩⟩
    obtain ⟨x,i,z,j,r⟩ := h.only _ g
    rw [← A.spine _ _ i j] at r
    have P : localize false p = (x,1,z) := A.inj u ⟨i,⟨zero_le_one,le_rfl⟩,j⟩ r
    have Q : localize true q = (1-x,1,z) :=
      B.inj v ⟨⟨sub_nonneg.mpr i.2,sub_le_self _ i.1⟩,⟨zero_le_one,le_rfl⟩,j⟩
        (w.symm.trans (r.trans (e x z i j)))
    calc
      p = Fold.lift false (x,1,z) := by rw [← P,Fold.forth]
      _ = Fold.lift true (1-x,1,z) := by ext <;> norm_num [Fold.lift]
      _ = q := by rw [← Q,Fold.forth]
  rintro rfl
  have l : 2*p.2.1 ≤ 1 := u.2.1.2
  have k : 2-2*p.2.1 ≤ 1 := v.2.1.2
  change A.f (p.1,2*p.2.1,p.2.2) = B.f (1-p.1,2-2*p.2.1,p.2.2)
  rw [show 2*p.2.1 = 1 by linarith,show (2:ℝ)-1=1 by norm_num]
  exact e _ _ u.1 u.2.2

def atlas (h : Joined A B) : Atlas Bool box3 where
  dom := half
  piece := piece A B
  closed := Fold.closed
  cover := Fold.cover
  regular d := (page A B d).cont.comp (Fold.local_cont d).continuousOn
    (fun _ a => Fold.mem.mp a)
  exact_contact := by
    have one (d : Bool) (x y : Point) (p : x ∈ half d) (q : y ∈ half d) :
        piece A B d x = piece A B d y ↔ x = y := by
      refine ⟨fun e => ?_,fun e => congrArg _ e⟩
      have k := (page A B d).inj (Fold.mem.mp p) (Fold.mem.mp q) e
      rw [← Fold.forth d x,k,Fold.forth]
    rintro (_|_) (_|_) x y p q
    · exact one _ _ _ p q
    · exact h.cross p q
    · exact eq_comm.trans ((h.cross q p).trans eq_comm)
    exact one _ _ _ p q

#print axioms atlas
end Joined
end TriangleTree.Book.Jacket
