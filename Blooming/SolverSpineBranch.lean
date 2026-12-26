import AcyclicBook

noncomputable section
namespace TriangleTree.Book
open SaddleMount SaddleMount.AcyclicStress
variable {ι : Type}
variable {E L R J K : Type} [Fintype E] [Fintype L] [Fintype R]
  [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

open FreeNet FreeNet.Distributed Machine
open FreeNet.Distributed.Twelve (padded selector marked init Bits Rows)

variable {U B : Type} [Finite B] [TopologicalSpace U] [PreconnectedSpace U]

structure Branch (F : U → ι → Face) (z c : U → ℝ) : Prop where
  cz : Continuous z
  cc : Continuous c
  strict : ∀ x, 0 ≤ z x → z x ≤ 1 → 0 ≤ c x → 0 < c x
  shut : ∀ x, 0 < c x → z x = 0 → Shut (F x)

theorem necessary_signed {n : ℕ} (I : SingleCut.Instance n) (D : Machine E L R J K)
    (F : U → ι → Face) (safe : ∀ x, Safe (F x))
    (p : U → Room (Bits I) (Rows I)) (hc : Continuous p)
    (cost : B → U → ℝ) (ce : ∀ j, Continuous (cost j))
    (α : U → J → ℝ) (β : U → K → ℝ) (z : U → ℝ)
    (ca : ∀ j, Continuous fun x => α x j) (cb : ∀ k, Continuous fun x => β x k)
    (c : U → ℝ) (branch : Branch F z c)
    (checks : ∀ x, ClosedBox (p x) → within cost x → box (α x) (β x) (z x) → 0 < c x →
      ∀ e, ∃ t : Trial (F x), D.Check (α x) (β x) (z x) t e)
    (tail : ∀ x, ClosedBox (p x) → within cost x → box (α x) (β x) (z x) → 0 < c x →
      ∀ j, cost j x = 10000 → ∃ t : Trial (F x), TerminalTest t (cost j x))
    (logic : ∀ x, ClosedBox (p x) → within cost x → box (α x) (β x) (z x) → 0 < c x →
      ¬ misses (padded I) (selector I) (marked I) (p x) → ∃ t : Trial (F x), LogicTest t)
    {s t : U} (hs : ClosedBox (p s)) (bs : within cost s)
    (ws : box (α s) (β s) (z s)) (cs : 0 ≤ c s) (ha : Completes (bits (p s)) (init I))
    (ht : ¬ (Interior (p t) ∧ below cost t ∧ 0 < c t ∧ inside (α t) (β t) (z t))) :
    I.canReverse := by
  have cz := branch.cz
  have cl : IsClosed {x | within cost x} := by
    simp only [within,Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (ce i) continuous_const
  have op : IsOpen {x | below cost x} := by
    simp only [below,Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (ce i) continuous_const
  have base : IsClosed {x | box (α x) (β x) (z x)} := by
    simp only [box,Set.ofPred_and,Set.ofPred_forall]
    exact (isClosed_iInter fun j => isClosed_le (ca j).abs continuous_const).inter
      ((isClosed_iInter fun k => isClosed_le (cb k).abs continuous_const).inter
        ((isClosed_le continuous_const cz).inter (isClosed_le cz continuous_const)))
  have mid : IsOpen {x | inside (α x) (β x) (z x)} := by
    simp only [inside,Set.ofPred_and,Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun j => isOpen_lt (ca j).abs continuous_const).inter
      ((isOpen_iInter_of_finite fun k => isOpen_lt (cb k).abs continuous_const).inter
        ((isOpen_lt continuous_const cz).inter (isOpen_lt cz continuous_const)))
  have clside : IsClosed {x | 0 ≤ c x} := isClosed_le continuous_const branch.cc
  have opside : IsOpen {x | 0 < c x} := isOpen_lt continuous_const branch.cc
  apply (Twelve.reach I).mp
  apply escape (padded I) (selector I) (marked I)
    (GuardPadding.simple (ForkTransfer.G I) _ _ (ForkTransfer.hs I))
    (GuardPadding.certificate (ForkTransfer.G I) _ _ (key := Distributed.key I) (key_complete I))
    hc ((box_closed hc).inter (cl.inter (clside.inter base))) ((inside_open hc).inter (op.inter (opside.inter mid)))
    _ _ _ _ (s:=s) (t:=t) ⟨hs,bs,cs,ws⟩ ha ht
  · intro x h
    obtain ⟨a,b,l,u⟩ := h.2.2.2
    exact ⟨Interior.closed h.1,fun j => (h.2.1 j).le,(show 0 < c x from h.2.2.1).le,fun j => (a j).le,
      fun k => (b k).le,l.le,u.le⟩
  · exact fun _ h => h.1
  · intro x h out ok
    obtain ⟨a,b,g,q⟩ := h
    have pos := branch.strict x q.2.2.1 q.2.2.2 g
    have w : ¬ Machine.wall (α x) (β x) (z x) := fun H =>
      D.guard_hit _ _ _ q.2.2.1 H (checks x a b q pos) (safe x)
    unfold Machine.wall at w
    push Not at w
    apply out
    refine ⟨ok,fun j => (b j).lt_of_ne ?_,pos,w.1,w.2.1,
      q.2.2.1.lt_of_ne (fun eq => shut_hit (branch.shut x pos eq.symm) (safe x)),w.2.2⟩
    intro eq
    obtain ⟨T,H⟩ := tail x a b q pos j eq
    rw [eq] at H
    exact fan_hit T H (safe x)
  · intro x h
    by_contra bad
    obtain ⟨T,H⟩ := logic x h.1 h.2.1 h.2.2.2
      (branch.strict x h.2.2.2.2.2.1 h.2.2.2.2.2.2 h.2.2.1) bad
    exact logic_hit T H (safe x)

end TriangleTree.Book
