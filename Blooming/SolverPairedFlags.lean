import SolverPairedTarget

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddleShell SaddleShell.DividerMotion
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 280000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ}
  {I : ∀ x, SingleCut.Instance (n x)} {B : ∀ x, Model (I x)}
  {i j : ∀ x, Tile (I x)}
  {k : ∀ x, (page (B x) (i x)).original.Edge}

namespace Platform
variable (h : Platform s B) (a : TileCode s (I:=I) i)
  (b : RawCode s B i k) (c : TileCode s (I:=I) j)

private theorem vacant {T : Ω → Type}
    [∀ x, Serial.Layout (T x)] [∀ x, SerialTag (T x)]
    (u : Serial.Listed s T) (g : ∀ x, Option (T x))
    (v : Flag (Computes.extend s (Serial.labels T)) (fun y => g y.1 = some y.2)) :
    Flag s (fun x => g x = none) := by
  let : ∀ x, Fintype (T x) := fun x =>
    ⟨(Serial.list (T x)).toFinset,fun i => List.mem_toFinset.mpr (Serial.total i)⟩
  apply (Flag.absent u (F:=fun x j => g x = some j) v).iff
  intro x
  cases g x <;> simp

include h a b in
theorem free : Flag s (fun x => (B x).A.build.hinge (i x) (k x) = none) := by
  let t := Serial.labels (fun x => Tile (I x))
  have d := Computes.outer s t
  have H : Platform (Computes.extend s t) (fun y => B y.1) := h.lift Sigma.fst d
  refine vacant (T:=fun x => Tile (I x)) h.scene.tiles (fun x => (B x).A.build.hinge (i x) (k x)) ?_
  exact H.target (i:=fun y : Σ x, Tile (I x) => i y.1) (j:=fun y => y.2) (k:=fun y => k y.1)
    (a.weaken t) (b.lift Sigma.fst d) (Computes.inner s t)

include h a b in
theorem positive : Flag s (fun x => 0 < (((B x).g.tree.plate (i x)).K (k x)).shift) :=
  (h.free (i:=i) (k:=k) a b).iff (fun x => ((B x).g.positive (i x) (k x)).symm)

#print axioms positive
end Platform
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
