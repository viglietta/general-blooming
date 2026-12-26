import SolverRunTotal
import SolverBandMachine

namespace Bridge.Workspace
open Complexity ConvexUnfolding GateInit SectionE.RegisteredPairMaps
open SourceSpace (Bits)
open Succinct (Edge Admissible)
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {m : X → ℕ}

abbrev Requests (m : X → ℕ) := (x : X) × Bits (m x) × Bits (m x)
def requestCode (s : X → Word) (m : X → ℕ) (q : Requests m) :=
  pairWords (s q.1) (pairWords q.2.1.val q.2.2.val)

theorem Space.edge {p : ∀ x, Bits (m x) → Bits (m x) → Prop}
    (a : Space (requestCode s m) (fun q => [decide (p q.1 q.2.1 q.2.2)])) :
    ∃ e : Edge, Admissible e ∧ ∀ x, ∀ i j : Bits (m x), e (s x) i.val j.val = true ↔ p x i j := by
  obtain ⟨g,fast,eq⟩ := a.total
  let e : Edge := fun w i j => (g (pairWords w (pairWords i j))).headD false
  refine ⟨e,?_,?_⟩
  · have h : Space _root_.id (fun w => pairWords (firstWord w)
        (pairWords (firstWord (secondWord w)) (secondWord (secondWord w)))) :=
      Space.poly (pair_poly firstWord_polyTime
        (pair_poly (firstWord_polyTime.comp secondWord_polyTime)
          (secondWord_polyTime.comp secondWord_polyTime)))
    exact (fast.lift _ h).map (Emit.head_poly polyTime_id)
  · intro x i j
    change (g (requestCode s m ⟨x,i,j⟩)).headD false = true ↔ _
    rw [eq,List.headD_cons,decide_eq_true_eq]

namespace Param
variable {r : X → Query} {d : ∀ x, SweepData (r x)}

theorem Readable.on_requests (a : Readable s r d)
    (test : ∀ {Y : Type} {u : Y → Word} (x : Y → X)
      (i j : ∀ y, Bits (d (x y)).w),
      Space u (fun y => s (x y)) → Space u (fun y => (i y).val) →
      Space u (fun y => (j y).val) →
      Space u (fun y => [decide ((d (x y)).adjacent (i y) (j y))])) :
    Space s (fun x => [decide (r x).path]) := by
  let w x := (d x).w
  have h : Space (requestCode s w)
      (fun q => pairWords (s q.1) (pairWords q.2.1.val q.2.2.val)) := Space.id _
  have check := test Sigma.fst (fun q => q.2.1) (fun q => q.2.2)
    h.fstField h.sndField.fstField h.sndField.sndField
  obtain ⟨e,he,ok⟩ := Space.edge (m:=w) (s:=s) (p:=fun x => (d x).adjacent) check
  exact a.path_space e he ok

#print axioms Readable.on_requests
end Param
end
end Bridge.Workspace
