import SolverPairedScene
import SolverShellShiftBranches
import DividerPhaseComplete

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

theorem flag_cases {P Q : Ω → Prop} (u : Flag s P)
    (a : Flag (fun y : Subtype P => s y) (fun y => Q y))
    (b : Flag (fun y : {x // ¬P x} => s y) (fun y => Q y)) : Flag s Q :=
  Flag.ofTest (splitWord u.run a.run b.run)

section
variable {n : ℕ} {I : SingleCut.Instance n} (B : Model I) (i : Tile I)
  (k : (page B i).original.Edge)

def out (j : Tile I) := ∃ e : B.Z.link i j, Scheme.Joints.parentEdge B.Z B.S e = k
def into (j : Tile I) := ∃ e : B.Z.link j i, Scheme.Joints.childEdge B.Z B.S e = k

theorem known (j : Tile I) :
    B.A.build.hinge i k = some j ↔ out B i k j ∨ ((∃ m, into B i k m) ∧ i = j) := by
  constructor
  · intro u
    rcases B.A.complete i k (by rw [u]; simp) with ⟨m,e,d⟩|⟨m,e,d⟩
    · obtain rfl : m = j := Option.some.inj
        ((B.A.build.pHinge i m e).symm.trans (by rw [← d,u]))
      exact .inl ⟨e,d.symm⟩
    · exact .inr ⟨⟨m,e,d.symm⟩,Option.some.inj
        ((B.A.build.cHinge m i e).symm.trans (by rw [← d,u]))⟩
  rintro (⟨e,rfl⟩|⟨⟨m,e,rfl⟩,rfl⟩)
  · exact B.A.build.pHinge i j e
  · exact B.A.build.cHinge m i e

end

namespace Platform
variable (h : Platform s B) (a : TileCode s (I:=I) i)
  (b : RawCode s B i k) (c : TileCode s (I:=I) j)

include h a b c in
theorem outgoing : Flag s (fun x => out (B x) (i x) (k x) (j x)) := by
  let P := fun x => (B x).Z.link (i x) (j x)
  apply flag_cases (P:=P) (h.scene.link i j a c)
  · let f : Subtype P → Ω := Subtype.val
    have d := Computes.source (fun y => s (f y))
    have L := h f d
    have E := L.join (fun y => i (f y)) (fun y => j (f y)) (a.lift f d) (c.lift f d) (fun x => x.2)
    apply (E.1.same (b.lift f d)).iff
    intro y
    exact ⟨fun eq => ⟨y.2,eq⟩,fun ⟨_,eq⟩ => eq⟩
  · exact (Flag.no _).iff (fun y => ⟨False.elim,fun ⟨e,_⟩ => y.2 e⟩)

include h a b c in
theorem incoming : Flag s (fun x => into (B x) (i x) (k x) (j x)) := by
  let P := fun x => (B x).Z.link (j x) (i x)
  apply flag_cases (P:=P) (h.scene.link j i c a)
  · let f : Subtype P → Ω := Subtype.val
    have d := Computes.source (fun y => s (f y))
    have L := h f d
    have E := L.join (fun y => j (f y)) (fun y => i (f y))
      (c.lift f d) (a.lift f d) (fun x => x.2)
    apply (E.2.same (b.lift f d)).iff
    intro y
    exact ⟨fun eq => ⟨y.2,eq⟩,fun ⟨_,eq⟩ => eq⟩
  · exact (Flag.no _).iff (fun y => ⟨False.elim,fun ⟨e,_⟩ => y.2 e⟩)

#print axioms outgoing
#print axioms incoming
end Platform
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
