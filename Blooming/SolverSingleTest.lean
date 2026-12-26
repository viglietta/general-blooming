import SolverMarked

namespace FiniteDrawing.Compile
open Complexity Bridge.GateInit Occurrence SaddleShell Signs
open Bridge.Succinct Bridge.TapeSpace Bridge.Workspace

variable (r : ContactPolicy) (s : Bool)

theorem port_space (b : Bool) :
    Space Binary.code (fun x => (port r s x b).val) :=
  Space.poly (cat_poly (const_poly [true,b]) (padding_poly r s))

def Recognizes (e : Edge) :=
  ∀ x : Binary.File, ∃ U : Atlas r s x, Marked r s x U ∧
    ∀ i j : Vertex r s x, e (Binary.code x) i.val j.val = true ↔ incident (U i) (U j)

theorem single_test (e : Edge) (cost : Admissible e) (spec : Recognizes r s e) :
    InPSPACE (Affine.onWord r s) := by
  classical
  apply (valid_files_iff r s).mpr
  apply (search_space e cost (fun x => port r s x false) (fun x => port r s x true)
    (Space.id Binary.code) (port_space r s false) (port_space r s true)).change
  intro x
  obtain ⟨U,H,h⟩ := spec x
  have eq : (fun i j : Vertex r s x => e (Binary.code x) i.val j.val = true) =
      (fun i j => incident (U i) (U j)) := funext fun i => funext fun j => propext (h i j)
  simp only [pointAnswer,List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  rw [answer_ok,eq,decide_eq_true_eq,marked_iff r s x H]

#print axioms port_space
#print axioms single_test
end FiniteDrawing.Compile
