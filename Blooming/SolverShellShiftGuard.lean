import SolverShellShiftCount

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity DividerTree
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

def matchesEnd (i j a b : ℕ) : Prop :=
  (a = 0 ∨ a = 3) ∧ b = a ∧ (i = j+1 ∨ j = i+1)

theorem guard_iff {n : ℕ} {I : SingleCut.Instance n} (Z : Scheme I)
    (l : Row I) (k : Col I) :
    Z.P.guard l k ↔ matchesEnd
      (DividerTree.phase (Z.D.mount (.inl l))) (DividerTree.phase (Z.D.mount (.inr k)))
      (Z.D.position (.inl l)) (Z.D.position (.inr k)) := by
  constructor
  · intro g
    obtain ⟨c,a,b,e⟩ := Z.D.guard_order g
    refine ⟨?_,b.trans a.symm,e⟩
    cases c
    · exact .inl a
    · exact .inr a
  · rintro ⟨a,b,e⟩
    obtain ⟨c,hc⟩ : ∃ c, Z.D.position (.inl l) = extremity 2 c := by
      rcases a with a|a
      · exact ⟨false,a⟩
      · exact ⟨true,a⟩
    rcases Z.D.left_chain l with h|⟨i,h⟩
    · rcases Z.D.right_chain k with u|⟨j,u⟩
      · simp [h,u,DividerTree.phase] at e
      · simp only [h,u,DividerTree.phase,show true.toNat = 1 from rfl] at e
        omega
    have eq : Z.P.left (i,c) = l := Z.D.left_unique
      ((Z.D.left_end i c).trans h.symm) ((Z.D.left_rank i c).trans hc.symm)
    refine ⟨i,c,eq,?_⟩
    have p : DividerTree.phase (Z.D.mount (.inl l)) = 2*i.val+1 := by
      rw [← eq,Z.D.left_phase]
    have same (j : Fin (groups I + 1)) (v : 2*j.val = DividerTree.phase (Z.D.mount (.inr k))) :
        Z.P.right (j,c) = k :=
      Z.D.right_unique (phase_inj ((Z.D.right_phase j c).trans v))
        ((Z.D.right_rank j c).trans (b.trans hc).symm)
    rcases e with e|e
    · exact .inl (same i.castSucc (by rw [Fin.val_castSucc]; omega))
    · exact .inr (same i.succ (by rw [Fin.val_succ]; omega))

def delta (i j : ℕ) := i-j+(j-i)
def penalty (i j a b : ℕ) := delta a b + min a (delta a 3) + delta (delta i j) 1

theorem match_zero (i j a b : ℕ) : matchesEnd i j a b ↔ penalty i j a b = 0 := by
  unfold matchesEnd penalty delta
  omega

variable {Ω : Type} {s : Ω → Word} {i j a b : Ω → ℕ}
theorem Count.minimum (u : Count s i) (v : Count s j) :
    Count s (fun x => min (i x) (j x)) :=
  (Count.sub u (Count.sub u v)).change fun x => by
    exact congrArg Bridge.Emit.ones (show i x - (i x - j x) = min (i x) (j x) by omega)

theorem Count.deltaCost (u : Count s i) (v : Count s j) :
    Count s (fun x => delta (i x) (j x)) :=
  Count.add (Count.sub u v) (Count.sub v u)

theorem Count.penaltyCost (u : Count s i) (v : Count s j) (w : Count s a) (z : Count s b) :
    Count s (fun x => penalty (i x) (j x) (a x) (b x)) :=
  Count.add (Count.add (Count.deltaCost w z)
    (Count.minimum w (Count.deltaCost w (Count.const s 3))))
    (Count.deltaCost (Count.deltaCost u v) (Count.const s 1))

theorem Count.isZero (u : Count s i) {P : Ω → Prop} [DecidablePred P]
    (ok : ∀ x, P x ↔ i x = 0) :
    Computes s (fun x => [decide (P x)]) := by
  apply (u.choose (Computes.const s [false]) (Computes.const s [true])).change
  intro x
  cases h : i x with
  | zero =>
    have q := (ok x).mpr h
    simp [q,Bridge.Emit.ones]
  | succ n =>
    have q : ¬ P x := by rw [ok,h]; omega
    simp [q,Bridge.Emit.ones,List.replicate_succ]

#print axioms guard_iff
#print axioms Count.penaltyCost
end FreeNet.Distributed.Twelve.ShellScale.Code
