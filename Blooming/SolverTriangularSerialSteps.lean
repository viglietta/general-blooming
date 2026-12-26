import SolverTriangularSerialArm
import SolverTriangularSerialParent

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

variable (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {j : ∀ x, Tile (I x)}
    (b : Computes s (fun x => code (j x)))

include h ord b

theorem stepCodes :
    Computes s (fun x => encodeList ((Paired.steps (schedule ord x) (j x)).map code)) := by
  let A := fun x => Support (groups (I x))
  let B := fun x => Blade (I x)
  have u := phaseCost (n:=fun y : Sigma A => groups (I y.1)) (q:=fun y => y.2)
    (Computes.inner s (labels A))
  have w := Computes.inner s (labels B)
  have v := mountCost (h.weaken (labels B)) (fun y => ord y.1) (j:=fun y => y.2) w
  apply readSum (A:=A) (B:=B) (v:=j) b
    (fun x i => encodeList ((Paired.steps (schedule ord x) i).map code))
  · apply (armCost u).2.change
    intro y
    exact congrArg encodeList (arm_steps (schedule ord y.1) y.2).symm
  · apply (((Computes.const _ [true]).cat w).pair (armCost v).2).change
    intro y
    rw [blade_steps]
    rfl

theorem reverseCodes :
    Computes s (fun x => encodeList ((Paired.steps (schedule ord x) (j x)).reverse.map code)) := by
  let A := fun x => Support (groups (I x))
  let B := fun x => Blade (I x)
  have u := phaseCost (n:=fun y : Sigma A => groups (I y.1)) (q:=fun y => y.2)
    (Computes.inner s (labels A))
  have w := Computes.inner s (labels B)
  have v := mountCost (h.weaken (labels B)) (fun y => ord y.1) (j:=fun y => y.2) w
  apply readSum (A:=A) (B:=B) (v:=j) b
    (fun x i => encodeList ((Paired.steps (schedule ord x) i).reverse.map code))
  · apply (armCost u).1.change
    intro y
    rw [List.map_reverse,arm_steps (schedule ord y.1) y.2,List.reverse_reverse]
  · have d := ((Computes.const _ [true]).cat w).pair (Computes.const _ [])
    apply ((armCost v).1.cat d).change
    intro y
    rw [List.map_reverse,blade_steps (schedule ord y.1) y.2,List.reverse_cons,List.reverse_reverse,
      encodeList_append]
    rfl

#print axioms stepCodes
#print axioms reverseCodes
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
