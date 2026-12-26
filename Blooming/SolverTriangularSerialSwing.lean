import SolverTriangularSerialFrames
import SolverShellShiftMarkCost
import SolverShellShiftCellSource
import SolverShellShiftTileCode

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 512

open Paired Bridge DividerTree
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
variable {r D σ : Ω → ℝ}

variable (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) (S : ∀ x, Scale (I x) (r x) (D x)) (hr : Scalar s r)

include h hr

theorem chains :
    ChainData s (fun x => (S x).leftChain) ∧ ChainData s (fun x => (S x).rightChain) := by
  have a := addressBook h
  exact ⟨ChainData.actual (fun x => (S x).left) (a:=fun _ => 1)
      (fun _ => Fintype.card_pos_iff.mpr ⟨.s⟩) (fun _ => by norm_num)
      hr (Scalar.one s) a.rows.card,
    ChainData.actual (fun x => (S x).right) (a:=fun _ => -1)
      (fun _ => Fintype.card_pos_iff.mpr ⟨.g⟩) (fun _ => by norm_num)
      hr (Scalar.one s).neg a.cols.card⟩

theorem swingReader {i : ∀ x, Fin (groups (I x))} {b : Ω → Bool}
    (u : Count s (fun x => (i x).val)) (w : Computes s (fun x => [b x])) :
    FrameData s (fun x => (schedule ord x).swing (S x) (b x) (i x)) := by
  have a := addressBook h
  let o := fun x => (ord x).blocks
  have l : Count s (fun x => Angles.row (schedule ord x) (i x)) :=
    (Count.add (a.rowMark o i u) (Count.const _ 2)).change fun x =>
      congrArg Bridge.Emit.ones (Nat.sub_add_cancel ((schedule ord x).row_first_ge (i x)))
  have k : Count s (fun x => Angles.col (schedule ord x) (i x)) :=
    (Count.add (a.colMark o i u) (Count.const _ 2)).change fun x =>
      congrArg Bridge.Emit.ones (Nat.sub_add_cancel ((schedule ord x).col_first_ge (i x)))
  exact frameBranch w (swinging_frame .right (chains h S hr).2 hr k)
    (swinging_frame .left (chains h S hr).1 hr l)

theorem supportReader {p : ∀ x, Support (groups (I x))}
    (v : Computes s (fun x => code (p x))) :
    FrameData s (fun x => (schedule ord x).frame (S x) (.inl (p x))) := by
  let A := fun x => Bool × Fin (groups (I x))
  let B := fun _ : Ω => Fin 1
  let f := fun x (z : A x ⊕ B x) =>
    (schedule ord x).frame (S x) (.inl (opt.symm z))
  have e : (fun x => f x (opt (p x))) = fun x =>
      (schedule ord x).frame (S x) (.inl (p x)) := by
    funext x
    simp only [f,Equiv.symm_apply_apply]
  rw [← e]
  apply frameCases (A:=A) (B:=B) (v:=fun x => opt (p x)) v f
  · have t : Computes (Computes.extend s (labels A))
        (fun y => pairWords [y.2.1] (ones y.2.2.val)) := Computes.inner s (labels A)
    have z := Computes.outer s (labels A)
    exact swingReader (h.weaken (labels A)) (fun y => ord y.1) (fun y => S y.1)
      (hr.lift Sigma.fst z) (i:=fun y => y.2.2) (b:=fun y => y.2.1) t.snd t.fst
  · have q := hr.lift Sigma.fst (Computes.outer s (labels B))
    exact dock_data ((Scalar.one _).div (q.pow 40)) ((Scalar.one _).div (q.pow 3)) (q.pow 10)

#print axioms supportReader
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
