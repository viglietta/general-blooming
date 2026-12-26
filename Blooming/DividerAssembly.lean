import DividerLower
import DividerDevice

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open scoped Classical
set_option maxHeartbeats 260000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n}

set_option genSizeOf false in
set_option genInjectivity false in
structure Model (I : SingleCut.Instance n) where
  Z : Scheme I
  r : ℝ
  D : ℝ
  room : RoomFor I D
  S : Scale I r D
  σ : ℝ
  small : Hinge.small r σ
  A : Z.Joints S
  initial : A.At 0 σ (Front.dial r (home I))
  μ : ℝ
  η : ℝ
  δ : ℝ
  g : A.build.Good μ η δ
  folded : A.build.Safe η 0
  flat : A.build.Safe η 1
  terminal : A.build.Landing η

namespace Model
variable (B : Model I)

def X := B.A.routing.shell B.g B.terminal

def data := B.X.data

theorem counted (i : Tile I) : (B.g.tree.plate i).n+1 ≤ 12 :=
  (B.g.count i).trans_le (B.A.count i)

theorem geometry : B.X.ClosedGeometry where
  ball := B.g.ball B.folded B.A.complete
  exterior := B.X.all_skin
  strict := B.X.strict (B.g.safe B.folded) (B.g.safe B.flat)
  faces := B.X.faces B.g.physical
  twelve d := (DividerTree.Slabs.Actual.exact_degree B.g B.X d).trans_le
    (B.X.twelve B.counted d)
  valence := B.X.valence B.g.physical (B.g.safe B.folded)
  genuine _ _ := B.X.genuine B.g.physical (B.g.safe B.folded)
  retained _ _ := B.X.retained B.g.physical (B.g.safe B.folded)

theorem size_bound : Fintype.card B.X.layout.Face ≤ 700 * (Source.Wire.wiring I).length + 30030 := by
  have h : Fintype.card B.X.layout.Face ≤ 14 * (1 + 2*groups I + Fintype.card (Blade I)) :=
    B.X.linear B.counted
  refine h.trans ?_
  have hG : groups I = 5 * size I + 16 := rfl
  have hB := blades I
  have hS := Twelve.linear I
  omega

def trial : B.data.Attempt first last := B.X.trial (B.g.safe B.folded) (B.g.safe B.flat)

theorem necessary {U : Type} [TopologicalSpace U] [PreconnectedSpace U]
    {u v : U} (M : B.data.Attempt u v) (ok : M.clear) : I.canReverse :=
  B.A.necessary B.g B.X B.room B.initial B.small M ok

local instance : PreconnectedSpace Time :=
  isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc

theorem forced (no : ¬I.canReverse) (M : B.data.Attempt first last) : M.collision :=
  B.X.hit B.g.physical (B.g.safe B.folded) (B.g.safe B.flat) M (fun c => no (B.necessary M c))

theorem sound {rule} (h : B.data.Blooms rule) : I.canReverse := by
  obtain ⟨M,c⟩ := h
  exact B.necessary M (B.X.weakest B.g.physical (B.g.safe B.folded) (B.g.safe B.flat) M c)

theorem enough (ok : B.X.ExactBloom) (rule) : B.data.Blooms rule :=
  B.X.all_rules B.g.physical (B.g.safe B.folded) (B.g.safe B.flat) ok rule

#print axioms geometry
#print axioms size_bound
#print axioms forced
#print axioms sound
end Model
end FreeNet.Distributed.Twelve
