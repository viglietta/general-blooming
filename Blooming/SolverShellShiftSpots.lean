import SolverShellShiftSegment
import SolverShellShiftSupportLoop

noncomputable section
namespace FreeNet.Distributed.Twelve.Scheme
open DividerSpine
open DividerTree (Support)
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ} (Z : Scheme I) (S : Scale I r D)
    {p : Support (groups I)} {j : ℕ}

def leftSpot (k j : ℕ) :=
  if k = 0 then ((Z.colCuts S).block true 0).steps+3+j else 1+j

def rightSpot (k j : ℕ) := ((Z.colCuts S).block true k).steps+1-j

theorem leftSpot_eq (v : (Z.baseSheet S p).outline.Vertex)
    (t : DividerSpine.index true p = 0)
    (w : ((Z.rowCuts S).block false (DividerSpine.index false p)).Has j v.val) :
    (Z.baseSheet S p).outline.ordinal (Z.supportHead S p) v =
      Z.leftSpot S (DividerSpine.index false p) j := by
  have g := fun {k : ℕ} (h : (Z.supportRun S p).Has k v.val) =>
    (Z.supportLoop S p).locate (v:=v) (Z.supportHead_eq S p) h
  rcases p with _|⟨(_|_),i⟩
  · let R := (Z.colCuts S).block true 0
    let L := (Trail.single (Chain.bridgeTip true)).join R.rev
    have h := g (w.second L)
    refine h.trans ?_
    change (0+1+R.steps)+1+j+1 = R.steps+3+j
    omega
  · change ((Z.rowCuts S).block false (i.val+1)).Has j v.val at w
    rw [Cuts.block,Cuts.start_succ] at w
    have h := g (w.first (Trail.single (S.leftChain.outlet false (Z.rowMark i))))
    refine h.trans ?_
    simp only [leftSpot,DividerSpine.index,ite_true,Nat.succ_ne_zero,ite_false,Nat.add_comm j 1]
  change i.val+1 = 0 at t
  omega

theorem rightSpot_eq (v : (Z.baseSheet S p).outline.Vertex)
    (t : DividerSpine.index false p = 0)
    (w : ((Z.colCuts S).block true (DividerSpine.index true p)).Has (j+1) v.val) :
    (Z.baseSheet S p).outline.ordinal (Z.supportHead S p) v =
      Z.rightSpot S (DividerSpine.index true p) j := by
  have g := fun {k : ℕ} (h : (Z.supportRun S p).Has k v.val) =>
    (Z.supportLoop S p).locate (v:=v) (Z.supportHead_eq S p) h
  rcases p with _|⟨(_|_),i⟩
  · let R := (Z.colCuts S).block true 0
    have b : j+1 ≤ R.steps := w.1
    have u := (w.reverse.second (Trail.single (Chain.bridgeTip true))).first
      ((Z.rowCuts S).block false 0)
    refine (g u).trans ?_
    change 0+1+(R.steps-(j+1))+1 = R.steps+1-j
    omega
  · change i.val+1 = 0 at t
    omega
  change ((Z.colCuts S).block true (i.val+1)).Has (j+1) v.val at w
  have u := (w.first (Trail.single (S.rightChain.outlet true (Z.colMark i)))).reverse
  have b := w.1
  rw [Cuts.block,Cuts.start_succ] at u b
  refine (g u).trans ?_
  change _ = ((Z.colCuts S).block true (i.val+1)).steps+1-j
  rw [Cuts.block,Cuts.start_succ]
  simp only [Trail.join,Trail.single]
  omega

#print axioms leftSpot_eq
#print axioms rightSpot_eq
end FreeNet.Distributed.Twelve.Scheme
