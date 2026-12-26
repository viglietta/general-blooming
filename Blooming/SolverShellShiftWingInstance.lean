import SolverShellShiftIntervalEdges
import SolverShellShiftWingLoop

noncomputable section
namespace FreeNet.Distributed.Twelve.Scheme
open DividerSpine SaddlePolygon.Boundary
open DividerTree (Support)
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ} (Z : Scheme I) (S : Scale I r D)
    {p : Support (groups I)} {j a : ℕ}

theorem out_left (P : Outline (Z.support S p))
    (t : DividerSpine.index true p = 0)
    (hj : j = (Z.rowCuts S).stopAt (DividerSpine.index false p))
    (e : j < S.leftChain.n) :
    Trail.step P false (S.leftChain.entry false j) (S.leftChain.outlet false j) := by
  subst j
  obtain ⟨i,h,g⟩ := (Z.rowCuts S).stopAt_interior e
  rw [g]
  have eq := Cuts.previous false i p h t
  clear e h g t
  subst p
  exact (left_seam (Z.rowCuts S) (Z.colCuts S) i P
    (Z.baseSheet S (some (false,i))).outline).1

theorem out_right (P : Outline (Z.support S p))
    (t : DividerSpine.index false p = 0)
    (hj : j = (Z.colCuts S).stopAt (DividerSpine.index true p))
    (e : j < S.rightChain.n) :
    Trail.step P true (S.rightChain.entry true j) (S.rightChain.outlet true j) := by
  subst j
  obtain ⟨i,h,g⟩ := (Z.colCuts S).stopAt_interior e
  rw [g]
  have eq := Cuts.previous true i p h t
  clear e h g t
  subst p
  exact (right_seam (Z.rowCuts S) (Z.colCuts S) S.width_eq i P
    (Z.baseSheet S (some (true,i))).outline).1

theorem leftSection (P : Outline (Z.support S p)) (t : DividerSpine.index true p = 0)
    (v : a ≤ (Z.rowCuts S).stopAt (DividerSpine.index false p))
    (u : ∀ j, a ≤ j → j ≤ (Z.rowCuts S).stopAt (DividerSpine.index false p) →
      ∀ i : Fin (groups I), i.val < DividerSpine.index false p ↔ (Z.rowCuts S).mark i < j) :
    WingRun P S.leftChain false a ((Z.rowCuts S).stopAt (DividerSpine.index false p)) := by
  have y := (Z.rowCuts S).stopAt_le (DividerSpine.index false p)
  exact ⟨⟨fun _ h => h.1.1,v,y,fun j l m => Z.rail_left S P (m.trans y) (u j l m) t⟩,
    Z.out_left S P t rfl⟩

theorem rightSection (P : Outline (Z.support S p)) (t : DividerSpine.index false p = 0)
    (v : a ≤ (Z.colCuts S).stopAt (DividerSpine.index true p))
    (u : ∀ j, a ≤ j → j ≤ (Z.colCuts S).stopAt (DividerSpine.index true p) →
      ∀ i : Fin (groups I), i.val < DividerSpine.index true p ↔ (Z.colCuts S).mark i < j) :
    WingRun P S.rightChain true a ((Z.colCuts S).stopAt (DividerSpine.index true p)) := by
  have y := (Z.colCuts S).stopAt_le (DividerSpine.index true p)
  exact ⟨⟨fun _ h => h.1.2.1,v,y,fun j l m => Z.rail_right S P (m.trans y) (u j l m) t⟩,
    Z.out_right S P t rfl⟩

#print axioms leftSection
#print axioms rightSection
end FreeNet.Distributed.Twelve.Scheme
