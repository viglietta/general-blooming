import SolverRelayPass
import SolverRelayRefine
import SolverCoarse

namespace Bridge.Workspace.Relay
open Complexity FiniteDrawing.FiniteZero Thom Sweep Set SingleCut
open Param.Address
noncomputable section
variable {X : Type} {D : Data X} {d : Sweeps D}
    {C : Task D → Prop} {a : Live D}

def Chart (d : Sweeps D) (C : Task D → Prop) (a : Live D) :=
  ∃ (K : Set (SpaceAt a)) (t : SpaceAt a → ℝ)
    (J : Type) (f : J → Track K t) (i j : J),
    (f i).port false = a.val.z ∧ (f j).port false = a.val.w ∧
    (∀ u, cross d a ((f u).port false) ((f u).port true)) ∧
    (∀ i j u v, (f i).edge u = (f j).edge v →
      (f j).port v ∈ connectedComponentIn (fiber K t ((f i).edge u)) ((f i).port u) →
      passage C a ((f i).port u) ((f j).port v)) ∧
    Reach (fun i j => Track.Meet (f i) (f j)) i j

theorem solves (good : ∀ a : Task D, C a → a.stop = false)
    (last : ∀ a : Task D, C a → a.k = D.n a.x → a.z = a.w)
    (chart : ∀ a : Live D, C a.val → Chart d C a) :
    ∀ a : Task D, C a → accepts d a = true := by
  intro b
  induction b using WellFounded.induction (measure Task.rank).wf with
  | h b ih =>
    intro cb
    by_cases h : 0 < b.rank
    · let a : Live D := ⟨b,h⟩
      obtain ⟨K,t,J,f,i,j,l,r,sections,meet,path⟩ := chart a cb
      have v := chain (f:=f) ih sections meet path false false
      rw [l,r] at v
      exact v.done
    have e : b.rank = 0 := by omega
    rw [base d e,Task.base,good b cb,ite_eq_right Bool.false_ne_true,decide_eq_true_eq]
    rw [Task.rank,good b cb,ite_eq_right Bool.false_ne_true] at e
    exact last _ cb (le_antisymm b.le (Nat.sub_eq_zero_iff_le.mp e))

theorem ends (d : Sweeps D) (a : Live D) :
    cross d a a.val.z a.val.z ∧ cross d a a.val.w a.val.w :=
  ⟨present.cross ⟨src d a,slot_ok (d a) (.inl false) false,start (d a)⟩,
    present.cross ⟨dst d a,slot_ok (d a) (.inl true) false,goal (d a)⟩⟩

#print axioms solves
end
end Bridge.Workspace.Relay
