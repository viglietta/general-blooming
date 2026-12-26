import GateShape
import DividerMotionIncidenceDegree
import DividerMotionNumber
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate.Shell
open SaddleShell SaddleShell.DividerMotion FiniteDrawing
open FreeNet.Distributed.DividerTree (Panel Support)
open FreeNet.Distributed.DividerTree.Slabs (Edges Actual)
open scoped Classical
set_option maxHeartbeats 380000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {q : ℕ} {B : Type} {μ t η δ : ℝ} {m : B → Support q}

variable {ι : Type} {R : Blueprint ι}
abbrev NonHub (R : Blueprint ι) := {j // j ≠ R.hub}

theorem except {i j : ι} (h : R.edge i j) : j ≠ R.hub ∧ i ≠ j := by
  obtain e := R.path_eq _ _ h
  constructor
  · rintro rfl
    rw [R.root] at e
    contradiction
  rintro rfl
  have := congrArg List.length e
  simp at this

def attach (R : Blueprint ι) (a : Bool × NonHub R) : R.Slot :=
  let i := R.up a.2.val a.2.property
  let e := R.pair i a.2.val (R.uplink _ a.2.property)
  if a.1 then ⟨i,e.i⟩ else ⟨a.2.val,e.j⟩

def label (R : Blueprint ι) (y : R.Slot) := R.hinge y.1 y.2

theorem attached (a : Bool × NonHub R) : label R (attach R a) = some a.2.val := by
  rcases a with ⟨_|_,j,h⟩
  · exact R.cHinge _ _ (R.uplink j h)
  exact R.pHinge _ _ (R.uplink j h)

theorem different (R : Blueprint ι) : Function.Injective (attach R) := by
  rintro ⟨b,i⟩ ⟨d,j⟩ h
  have e : i = j := Subtype.ext (Option.some.inj ((attached (b,i)).symm.trans
    ((congrArg (label R) h).trans (attached (d,j)))))
  subst j
  have u := (except (R.uplink _ i.property)).2
  cases b <;> cases d
  · rfl
  · exact (u (congrArg Sigma.fst h).symm).elim
  · exact (u (congrArg Sigma.fst h)).elim
  rfl

theorem by_hinge (C : R.Complete) (y : R.Slot) (e : label R y ≠ none) :
    ∃ a, attach R a = y := by
  obtain ⟨i,k⟩ := y
  rcases C i k e with ⟨j,h,rfl⟩|⟨j,h,rfl⟩
  · have n := (except h).1
    have u := R.unique _ _ _ h (R.uplink j n)
    subst i
    exact ⟨(true,⟨j,n⟩),rfl⟩
  have n := (except h).1
  have u := R.unique _ _ _ h (R.uplink i n)
  subst j
  exact ⟨(false,⟨i,n⟩),rfl⟩


variable {A : Blueprint (Panel q B)} (g : A.Good μ η δ)

def faceSide (z : Edges g.tree) : A.Slot := ⟨z.1,z.2.val⟩

theorem marked (z : Edges g.tree) : label A (faceSide g z) = none :=
  (g.positive _ _).mp z.2.property

theorem splitSides (C : A.Complete) :
    Function.Bijective (Sum.elim (faceSide g) (attach A)) := by
  constructor
  · rintro (z|x) (w|y) e
    · rcases z with ⟨i,k,u⟩
      rcases w with ⟨j,l,v⟩
      change (⟨i,k⟩ : A.Slot) = ⟨j,l⟩ at e
      cases e
      rfl
    · have k := ((marked g z).symm.trans
        ((congrArg (label A) e).trans (attached y)))
      contradiction
    · have k := ((marked g w).symm.trans
        ((congrArg (label A) e.symm).trans (attached x)))
      contradiction
    exact congrArg Sum.inr (different A e)
  intro u
  by_cases h : label A u = none
  · exact ⟨.inl ⟨u.1,u.2,(g.positive _ _).mpr h⟩,rfl⟩
  obtain ⟨x,w⟩ := by_hinge C u h
  exact ⟨.inr x,w⟩

theorem count [Fintype B] (C : A.Complete) :
    (∑ i, ((g.tree.plate i).n+1)) + 2 = Fintype.card (Edges g.tree) + 2*Fintype.card (Panel q B) := by
  have a := Fintype.card_congr (Equiv.ofBijective _ (splitSides g C))
  have t : Fintype.card (Panel q B) ≠ 0 := Fintype.card_ne_zero
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool] at a
  have v : Fintype.card (NonHub A) = Fintype.card (Panel q B)-1 := by
    unfold NonHub
    rw [Fintype.card_subtype_compl (fun i => i = A.hub),Fintype.card_subtype_eq]
  have e : Fintype.card A.Slot = ∑ i, ((g.tree.plate i).n+1) := by
    unfold Blueprint.Slot
    rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl (fun _ _ => Fintype.card_fin _)
  omega

#print axioms count
end ContinuousBlooming.Drawings.Integer.Gate.Shell
end
