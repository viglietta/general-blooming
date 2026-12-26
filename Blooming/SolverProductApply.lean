import SolverProductMachine
import SolverProductBlock
import SolverShellShiftRecords

namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity SaddleKin Physical Balanced
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open FiniteDrawing.Compile.Serial (Computes)
noncomputable section

variable {X : Type} {s : X → Word} {A : X → Type}
    {c : ∀ x, A x → Word} {l : ∀ x, List (A x)} {p : X → V}

theorem matrix_run (f : ∀ x, A x → Mat)
    (labels : Computes s (fun x => encodeList ((l x).map (c x))))
    (entry : ∀ i j, Scalar (Computes.extend s c) (fun y => f y.1 y.2 i j))
    (start : VectorData s p) :
    VectorData s (fun x => (l x).foldl (fun z a => act (f x a) z) (p x)) := by
  classical
  choose g cost law using entry
  let u (x : X) (a : A x) : ArrayCode := fun i j => g i j ⟨x,a⟩
  have exact_u (x) (a : A x) : Balanced.value (u x a) = f x a := by
    funext i j
    exact law i j ⟨x,a⟩
  let t (x : X) := (l x).map (u x)
  have data : Computes s (fun x => Balanced.pack encode (t x)) := by
    have step : Computes (Computes.extend s c) (fun y => encode (u y.1 y.2)) :=
      encode_time.mpr cost
    apply (encodeMap (fun x a => encode (u x a)) labels step).change
    intro x
    simp only [Balanced.pack,t,List.map_map,Function.comp_def]
  let answer (x) := (shrink compose (t x).length (t x)).headD identity
  have eq (x) : act (Balanced.value (answer x)) (p x) =
      (l x).foldl (fun z a => act (f x a) z) (p x) := by
    have h := action (m:=compose) (f:=fun z a => act (Balanced.value a) z)
      (fun v a b => composed a b v) identity id_act (t x) (p x)
    simpa only [t,List.foldl_map,exact_u] using h
  have e := funext eq
  rw [← e]
  exact result answer (output compose_time compose_size identity data) start

#print axioms matrix_run
end
end FreeNet.Distributed.Twelve.ShellScale.Code
