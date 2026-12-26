import SolverPairedTransfer
import SolverShellShiftBranches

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

namespace Platform
variable (h : Platform s B) (a : TileCode s (I:=I) i)
include h a

theorem weights (d : Solved s B i k) :
    Rim.Weights s (fun x => (B x).A.build) i k := by
  intro b
  apply d (fun x u => Rim.weight (B x).A.build (i x) u b)
  intro u w
  let P := fun x => i x = Scheme.root (I x)
  apply Scalar.split (P:=P) (h.scene.root i a).run
  · apply (Scalar.zero _).change
    intro y
    have e : i y.1 = (B y.1).A.build.hub := y.2
    have z {m : Tile (I y.1)} (t : m = (B y.1).A.build.hub)
        (l : ((B y.1).A.build.panel m).Edge) : Rim.weight (B y.1).A.build m l b = 0 := by
      subst m
      exact ite_eq_right (Rim.root_none _ _ _)
    exact (z e (u y.1)).symm
  · let f : {x // ¬P x} → Ω := Subtype.val
    have g := Computes.source (fun y => s (f y))
    have r := h f g
    let m := fun y => ((B (f y)).Z.predecessor (i (f y)) y.2).choose
    have p := r.parent (fun y => i (f y)) (a.lift f g) (fun y => y.2)
    have t := fun y => ((B (f y)).Z.predecessor (i (f y)) y.2).choose_spec
    have v := r.far (i:=m) (j:=fun y => i (f y)) p (a.lift f g) t b
    apply (v.same (w.lift f g).resolve).change
    intro y
    have z := Rim.edge_iff (B (f y)).A.build (i:=m y) (j:=i (f y))
      (t y) (u (f y)) b
    by_cases E : Rim.inherited (B (f y)).A.build (i (f y)) (u (f y)) b
    · exact (ite_eq_left (z.mp E)).trans (ite_eq_left E).symm
    · exact (ite_eq_right (mt z.mpr E)).trans (ite_eq_right E).symm

theorem advance_data (l m : Fin 4) :
    Scalar s (fun x => Rim.advance (B x).A.build (B x).μ (i x) l m) := by
  let P := fun x => i x = Scheme.root (I x)
  apply Scalar.split (P:=P) (h.scene.root i a).run
  · apply (Scalar.zero _).change
    intro y
    have e : i y.1 = (B y.1).A.build.hub := y.2
    rw [Rim.advance,dite_eq_left e]
  · let f : {x // ¬P x} → Ω := Subtype.val
    have g := Computes.source (fun y => s (f y))
    have H : Platform (fun y => s (f y)) (fun y => B (f y)) := h.lift f g
    have r := H.scene
    let j := fun y => ((B (f y)).Z.predecessor (i (f y)) y.2).choose
    have p := r.parent (fun y => i (f y)) (a.lift f g) (fun y => y.2)
    have t := fun y => ((B (f y)).Z.predecessor (i (f y)) y.2).choose_spec
    exact Rim.advance_data (R:=fun y => (B (f y)).A.build)
      (i:=j) (j:=fun y => i (f y)) t
      (fun b => H.weights (i:=j) p
        (r.near (i:=j) (j:=fun y => i (f y)) p (a.lift f g) t b))
      (r.transfer (i:=j) (j:=fun y => i (f y)) p (a.lift f g) t)
      r.params.scale l m

#print axioms weights
#print axioms advance_data
end Platform
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
