import SolverShellShiftTileCode
import SolverShellShiftFlags
import SolverPairedWalk

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512

open Bridge DividerTree
open ConvexUnfolding.SectionI.Reg3 (encodeList_append)
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

def supportWord (p : ℕ) : Word :=
  if p = 0 then [false,true]
  else [false,false] ++ pairWords [decide ((p-1) % 2 = 1)] (ones ((p-1) / 2))

theorem supportWord_eq {m : ℕ} (K : SingleCut.Instance m) (u : Support (groups K)) :
    supportWord (DividerTree.phase u) = code (Sum.inl (β:=Blade K) u) := by
  rcases u with _|⟨b,i⟩
  · rfl
  have t : DividerTree.phase (some (b,i)) ≠ 0 := by simp only [DividerTree.phase]; omega
  have a : (DividerTree.phase (some (b,i)) - 1) / 2 = i.val := by
    cases b <;> simp [DividerTree.phase]
    omega
  have d : decide ((DividerTree.phase (some (b,i))-1) % 2 = 1) = b := by
    cases b <;> simp [DividerTree.phase]
  rw [supportWord,ite_eq_right t,a,d]
  rfl

theorem supportCost {p : Ω → ℕ} (u : Count s p) :
    Computes s (fun x => supportWord (p x)) := by
  have d := Count.sub u (Count.const _ 1)
  have c := (sameNat (Count.parity d) (Count.const _ 1)).pair (Count.half d)
  apply ((sameNat u (Count.const _ 0)).choose (Computes.const _ [false,true])
    ((Computes.const _ [false,false]).cat c)).change
  intro x
  simp [List.headD,supportWord]

theorem phaseCost {q : ∀ x, Support (n x)} (u : Computes s (fun x => code (q x))) :
    Count s (fun x => DividerTree.phase (q x)) := by
  let A := fun x => Bool × Fin (n x)
  have t : Computes (Computes.extend s (labels A))
      (fun y => pairWords [y.2.1] (ones y.2.2.val)) := Computes.inner s (labels A)
  have d := (Listed.bool (Computes.extend s (labels A))).tag id (Computes.source _)
    (i:=fun y => y.2.1) t.fst
  have p := Count.add (Count.add (Count.mul (m:=fun y : Sigma A => y.2.2.val)
    (Count.const _ 2) t.snd) (Count.const _ 1)) d
  have r := readSum (A:=A) (B:=fun _ => Fin 1) (v:=fun x => opt (q x)) u
    (fun _ i => ones (DividerTree.phase (opt.symm i))) p (Computes.const _ [])
  exact r.change (fun x => by rw [Equiv.symm_apply_apply])

theorem rootFlag (h : Computes s (fun x => NCLWord.encode (I x)))
    {j : ∀ x, Tile (I x)} (b : Computes s (fun x => code (j x))) :
    Flag s (fun x => j x = Scheme.root (I x)) :=
  (tiles h).same (i:=j) (j:=fun x => Scheme.root (I x)) b (Computes.const s [false,true])

#print axioms phaseCost
#print axioms rootFlag
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
