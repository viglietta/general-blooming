import SolverShellShiftStopCost
import SolverShellShiftRailData
import SolverShellShiftSupportLoop

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Schedule DividerSpine
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {C : Ω → Chain} {m b : Ω → ℕ}

theorem ChainData.around (h : ChainData s C) (d : Bool) (u : Count s m) (v : Count s b) :
    TrailData s (fun x => (C x).around d (m x) (b x)) := by
  have k := (h.runTo d (Count.add u (Count.const s 1)) v).join
    (TrailData.one (h.cutExit d u))
  cases d
  · exact k
  exact k.rev

namespace AddressBook
variable {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)} {r D : Ω → ℝ}
    (h : AddressBook s I) (ord : ∀ x, BlockOrder (I x))
    (S : ∀ x, Scale (I x) (r x) (D x)) (u : Scalar s r)
include h u

theorem leftChain : ChainData s (fun x => (S x).leftChain) :=
  ChainData.actual (fun x => (S x).left) (a:=fun _ => 1)
    (fun _ => Fintype.card_pos_iff.mpr ⟨.s⟩) (fun _ => by norm_num)
    u (Scalar.one s) h.rows.card

theorem rightChain : ChainData s (fun x => (S x).rightChain) :=
  ChainData.actual (fun x => (S x).right) (a:=fun _ => -1)
    (fun _ => Fintype.card_pos_iff.mpr ⟨.g⟩) (fun _ => by norm_num)
    u (Scalar.one s).neg h.cols.card

theorem hub :
    PointData s (fun x => (assigned ord x).supportStart (S x) none) ∧
    TrailData s (fun x => (assigned ord x).supportRun (S x) none) := by
  have z := Count.const s 0
  have l := (h.leftChain S u).runTo false z (h.rowStop ord S z)
  have r := (h.rightChain S u).runTo true z (h.colStop ord S z)
  exact ⟨ChainData.bridgeTipData s false,((TrailData.one (ChainData.bridgeTipData s true)).join r.rev).join l⟩

variable (i : ∀ x, Fin (groups (I x))) (v : Count s (fun x => (i x).val))
include v

theorem wing (d : Bool) :
    PointData s (fun x => (assigned ord x).supportStart (S x) (some (d,i x))) ∧
    TrailData s (fun x => (assigned ord x).supportRun (S x) (some (d,i x))) := by
  have t := Count.add v (Count.const s 1)
  cases d
  · have k := h.rowMark ord i v
    have f := h.leftChain S u
    exact ⟨f.cutEntry false k,f.around false k (h.rowStop ord S t)⟩
  have k := h.colMark ord i v
  have f := h.rightChain S u
  exact ⟨f.cutEntry true k,f.around true k (h.colStop ord S t)⟩

#print axioms wing
#print axioms hub
end AddressBook
end FreeNet.Distributed.Twelve.ShellScale.Code
