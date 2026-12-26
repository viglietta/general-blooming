import SolverWingFans
import SolverWingCellTest

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Pattern Comparisons.Wing
open Book.Attach Balance.Zigzag
open SaddleShell (Placement)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} {I : SingleCut.Instance k} {r H : ℝ}
  {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}

open FanSample (rowTurns colTurns rowChart colChart bound rowSlot colSlot)
open SaddleKin (leftD rightD leftH rightH intercept)
open SaddleMount.DividerPose (slope)
open Blade (Chain Isometric)

variable {ι : Type} {f : ι → Face} {M : Fans I f} {w : Assembly I S T}
  {b : BoardSize I r (bound I)} {p : Data I} {i : A I} {j : B I}

namespace Fans.Working
variable (d : M.Working w b p)
include d

theorem observe (hit : occupied I (plan I) i j)
    (c : (Profile.station (paint I r) i j).1.Covers (FreeNet.readR p j))
    (e : (Profile.station (paint I r) i j).2.Covers (FreeNet.readL p i)) :
    ∃ a : Cell w b f i j (FreeNet.readL p i) (FreeNet.readR p j),
      a.m.g = (leftChain (K:=I) S).time (orderL I i).val *
        ((M.left i).pose.signal (1/r^40) r (rowSlot i j hit).succ * r^44) ∧
      a.n.g = (rightChain (K:=I) T).time ((orderR I j).val+1) *
        ((M.right j).pose.signal (1/r^40) r (colSlot i j hit).succ * r^44) := by
  obtain ⟨m,l,_,x⟩ := Blade.rowMotion (P:=w.L i) (s:=FreeNet.readL p i)
    (F:=M.left i) S T b.modest i j hit c b.standard.zoom
    (d.sameL i) (d.rootL i) (d.energy (.inl i))
  obtain ⟨n,r',_,y⟩ := Blade.colMotion (P:=w.R j) (s:=FreeNet.readR p j)
    (F:=M.right j) S T b.modest i j hit e b.standard.zoom
    (d.sameR j) (d.rootR j) (d.energy (.inr j))
  obtain ⟨u,v⟩ := pair_bounds (r:=p) (z:=4) d.signals.1 d.signals.2.1 d.signals.2.2 i j
  exact ⟨⟨u,v,c,e,_,_,M.separate i j (rowSlot i j hit).succ (colSlot i j hit).succ,m,n,
    l.symm.trans (M.faceL i _),r'.symm.trans (M.faceR j _)⟩,x,y⟩

theorem logic (z : ¬ misses (padded I) (selector I) (marked I) p) :
    ∃ t : Trial f, LogicTest t := by
  unfold misses at z
  obtain ⟨i,u⟩ := not_forall.mp z
  obtain ⟨j,v⟩ := not_forall.mp u
  have hit : occupied I (plan I) i j := by
    left
    intro eq
    apply v
    intro x y h
    have bad := eq.symm.trans h
    cases bad
  obtain ⟨⟨c,l⟩,⟨e,k⟩⟩ := Profile.penalties (d:=paint I r) v
  obtain ⟨a,_,_⟩ := d.observe hit c e
  exact a.logical l k

theorem supports (e : Edge (links I)) :
    ∃ U : Trial f, (actual I S T).Check w.α w.β w.z U e := by
  let i := (plan I).l e
  let j := (plan I).r e
  have h : Comparisons.guard I (plan I) i j := ⟨e,rfl,rfl⟩
  have a := Profile.terminal_site (plan I) (free_plan I)
    (show paint I r ≤ 3 from (abs_le.mp b.modest).2) (Or.inl h)
  have v := pair_bounds (r:=p) (z:=4) d.signals.1 d.signals.2.1 d.signals.2.2 i j
  obtain ⟨c,_,_⟩ := d.observe (Or.inr h) (a.1 _ v.2).1 (a.2 _ v.1).1
  exact c.wall

#print axioms logic
#print axioms supports
end Fans.Working
end TriangleTree.Crossing
