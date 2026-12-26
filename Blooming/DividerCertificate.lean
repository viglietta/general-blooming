import DividerTwelve
import DividerTreeOrder

noncomputable section
namespace FreeNet.Distributed.Twelve
open DividerTree
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

def cost (n : ℕ) := if n = 0 then 4 else if n ≤ 5 then 2 + 2*n else 2 + 2*n - 2

theorem fits_cost {A : Type} {S : Finset A} {sing : A → Prop} (h : Fits S sing) :
    4 ≤ cost S.card ∧ cost S.card ≤ 12 ∧
      (5 < S.card → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ sing x ∧ sing y) := by
  rcases h with h|⟨x,hx,y,hy,ne,a,b,bound⟩
  · unfold cost
    split <;> try split
    all_goals exact ⟨by omega,by omega,fun h' => by omega⟩
  · refine ⟨?_,?_,fun _ => ⟨x,hx,y,hy,ne,a,b⟩⟩
    all_goals unfold cost; split <;> try split
    all_goals omega

variable {n : ℕ} (I : SingleCut.Instance n)
abbrev Blade := Blades (Bits I) (Rows I)
abbrev Plan := GuardSlots.Plan (padded I) (selector I) (marked I) (groups I)
def allowance (P : Plan I) : Blade I → ℕ :=
  Sum.elim (fun l => cost (P.totalL l).card) (fun k => cost (P.totalR k).card)

structure Scheme where
  P : Plan I
  D : Assignment P 2
  cheapL : ∀ l, Fits (P.totalL l) (fun k => singleL (rect (padded I) (selector I) (marked I) l k))
  cheapR : ∀ k, Fits (P.totalR k) (fun l => singleR (rect (padded I) (selector I) (marked I) l k))

theorem scheme : Nonempty (Scheme I) := by
  obtain ⟨P,hl,hr,_,_,a,b⟩ := twelve I
  obtain ⟨D⟩ := assign P hl hr
  exact ⟨⟨P,D,a,b⟩⟩

theorem blades : Fintype.card (Blade I) = 40*size I+112 := by
  unfold Blade Blades
  rw [Fintype.card_sum,(counts I).1,(counts I).2,budget]
  omega

namespace Scheme
variable {I} (Z : Scheme I)
theorem costs (b : Blade I) :
    4 ≤ allowance I Z.P b ∧ allowance I Z.P b ≤ 12 := by
  rcases b with l|k
  · exact ⟨(fits_cost (Z.cheapL l)).1,(fits_cost (Z.cheapL l)).2.1⟩
  · exact ⟨(fits_cost (Z.cheapR k)).1,(fits_cost (Z.cheapR k)).2.1⟩

theorem ordered {l k} (h : Z.P.guard l k) :
    rect (padded I) (selector I) (marked I) l k = none ∧
    ∃ c, Z.D.position (.inl l) = extremity 2 c ∧ Z.D.position (.inr k) = extremity 2 c ∧
      (DividerTree.phase (Z.D.mount (.inl l)) = DividerTree.phase (Z.D.mount (.inr k))+1 ∨
       DividerTree.phase (Z.D.mount (.inr k)) = DividerTree.phase (Z.D.mount (.inl l))+1) :=
  ⟨Z.P.unused h,Z.D.guard_order h⟩

theorem tree_bound (d : Blade I → ℕ) (hd : ∀ b, 3 ≤ d b ∧ d b ≤ allowance I Z.P b) :
    let C := cover Z.D.mount d
    C.IsTree ∧ (∀ x, sides Z.D.mount d x ≤ 12) ∧
    Nat.card {p : C.Face × C.Face // C.Keeps p.1 p.2} + 1 = Nat.card C.Face ∧
    Nat.card C.Face ≤ 600 * size I + 1700 := by
  have h : ∀ b, d b ≤ 12 := fun b => (hd b).2.trans (Z.costs b).2
  refine ⟨tree _ _, DividerTree.twelve _ _ Z.D.hub_load (fun p => (Z.D.group_load p).2) h,
    ?_, ?_⟩
  · simpa only [← Nat.card_eq_fintype_card] using (cover Z.D.mount d).hinge_count
  have v := total_bound Z.D.mount d Z.P.positive Z.D.hub_load
    (fun b => ⟨le_trans (by decide : 1 ≤ 3) (hd b).1,h b⟩)
  rw [← Nat.card_eq_fintype_card] at v
  refine v.trans ?_
  rw [blades,groups]
  omega

end Scheme
#print axioms scheme
#print axioms Scheme.tree_bound
#print axioms Scheme.ordered
end FreeNet.Distributed.Twelve
