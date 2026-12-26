import SolverShellShiftScalar

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.GateInit
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 250000
variable {Ω : Type} {s u : Ω → Word} {f : Ω → ℝ}
  {P : Ω → Prop} [DecidablePred P]

theorem splitWord (test : Computes s (fun x => [decide (P x)]))
    (left : Computes (fun x : Subtype P => s x) (fun x => u x))
    (right : Computes (fun x : {x // ¬ P x} => s x) (fun x => u x)) :
    Computes s u := by
  obtain ⟨t,ht,et⟩ := test
  obtain ⟨a,ha,ea⟩ := left
  obtain ⟨b,hb,eb⟩ := right
  refine ⟨_,cond_poly ht ha hb,fun x => ?_⟩
  by_cases h : P x
  · simpa [et,h,List.headD] using ea ⟨x,h⟩
  · simpa [et,h,List.headD] using eb ⟨x,h⟩

theorem Scalar.split (test : Computes s (fun x => [decide (P x)]))
    (left : Scalar (fun x : Subtype P => s x) (fun x => f x))
    (right : Scalar (fun x : {x // ¬ P x} => s x) (fun x => f x)) :
    Scalar s f := by
  obtain ⟨a,ha,ea⟩ := left
  obtain ⟨b,hb,eb⟩ := right
  refine ⟨fun x => if h : P x then a ⟨x,h⟩ else b ⟨x,h⟩,splitWord test ?_ ?_,?_⟩
  · exact ha.change fun x => by simp only [dite_eq_left x.property]
  · exact hb.change fun x => by simp only [dite_eq_right x.property]
  · intro x
    dsimp only
    split
    · exact ea _
    · exact eb _

#print axioms Scalar.split
end FreeNet.Distributed.Twelve.ShellScale.Code
