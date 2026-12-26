import SolverPairedTags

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

include h a b in
theorem any_in : Flag s (fun x => ∃ j, into (B x) (i x) (k x) j) := by
  let P := fun x => i x = Scheme.root (I x)
  apply flag_cases (P:=P) (h.scene.root i a)
  · exact (Flag.no _).iff (fun y => ⟨False.elim,
      fun ⟨_,e,_⟩ => (B y.1).Z.child_ne e y.2⟩)
  · let f : {x // ¬P x} → Ω := Subtype.val
    have d := Computes.source (fun y => s (f y))
    have r := h f d
    let j := fun y => ((B (f y)).Z.predecessor (i (f y)) y.2).choose
    have u := r.parent (fun y => i (f y)) (a.lift f d) (fun y => y.2)
    have e := fun y => ((B (f y)).Z.predecessor (i (f y)) y.2).choose_spec
    have g := r.join j (fun y => i (f y)) u (a.lift f d) e
    apply (g.2.same (b.lift f d)).iff
    intro y
    constructor
    · exact fun eq => ⟨j y,e y,eq⟩
    · rintro ⟨m,t,eq⟩
      obtain rfl := (B (f y)).Z.link_unique t (e y)
      exact eq

#print axioms any_in
end Platform
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
