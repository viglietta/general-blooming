import SolverPairedScene
import SolverPairedOrdinal

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddleShell SaddleShell.DividerMotion
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ}
  {I : ∀ x, SingleCut.Instance (n x)} {B : ∀ x, Model (I x)}
  {i j : ∀ x, Tile (I x)}
  {k : ∀ x, (page (B x) (i x)).original.Edge}

section
variable {n : ℕ} {I : SingleCut.Instance n} (B : Model I) (i : Tile I)

theorem fixed_iff (e : (page B i).original.Edge) :
    (B.g.tree.plate i).fixed = some e ↔
      i = Scheme.root I ∧ raw (page B i) (head B i) e = 0 := by
  by_cases u : i = Scheme.root I
  · subst i
    have z : raw (page B (Scheme.root I)) (head B (Scheme.root I)) B.A.build.spare = 0 := by
      let w := head B (Scheme.root I)
      exact (raw_number (page B (Scheme.root I)) w w).trans
        ((page B (Scheme.root I)).outline.ordinal_base w)
    change B.A.build.fixed B.A.build.hub = some e ↔ _
    rw [B.A.build.fixed_hub]
    simp only [true_and]
    exact ⟨fun h => (congrArg (raw (page B (Scheme.root I)) (head B (Scheme.root I)))
      (Option.some.inj h)).symm.trans z,fun h => congrArg some (raw_inj _ _ (z.trans h.symm))⟩
  change B.A.build.fixed i = some e ↔ _
  rw [B.A.build.fixed_other i u]
  simp [u]

end

theorem Platform.unfixed (h : Platform s B) (a : TileCode s (I:=I) i)
    (b : RawCode s B i k) :
    Flag s (fun x => ((B x).g.tree.plate (i x)).fixed ≠ some (k x)) :=
  (((h.scene.root i a).both (Flag.eq b (Count.const s 0))).iff
    (fun x => (fixed_iff (B x) (i x) (k x)).symm)).neg

#print axioms fixed_iff
#print axioms Platform.unfixed
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
