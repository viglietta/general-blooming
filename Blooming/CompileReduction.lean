import CompileAssembly
import CompilePairMachine

namespace FiniteDrawing.Compile
open Complexity SaddleShell Bridge.TapeSpace
open Serial Indexed

theorem pair_writers (r : ContactPolicy) :
    ∃ a : Pairs, a.Fast ∧ a.Correct r := by
  obtain ⟨k,pk,hk⟩ := keep_machine
  obtain ⟨a,pa,ha⟩ := safe_machine r
  obtain ⟨g,pg,hg⟩ := goal_machine
  refine ⟨⟨k,a,g⟩,⟨pk,pa,pg⟩,?_⟩
  constructor
  · exact fun x d j => hk ⟨x,d,j⟩
  · exact fun x d j => ha ⟨x,d,j⟩
  · exact fun x d j => hg ⟨x,d,j⟩

theorem compile_poly (r : ContactPolicy) (s : Bool) :
    PolyTime (compile r s) := by
  obtain ⟨a,p,v⟩ := pair_writers r
  exact compile_of_pairs a s p v

theorem reduction (r : ContactPolicy) (s : Bool) :
    PolyRed (Occurrence.Affine.onWord r s) LeanCanny.Connectivity.pointLanguage :=
  ⟨compile r s,compile_poly r s,fun w => (compile_ok r s w).symm⟩

theorem membership_of_connectivity (r : ContactPolicy) (s : Bool)
    (solver : InPSPACE LeanCanny.Connectivity.pointLanguage) :
    InPSPACE (Occurrence.Affine.onWord r s) :=
  of_reduction solver (reduction r s)

#print axioms pair_writers
#print axioms compile_poly
#print axioms reduction
#print axioms membership_of_connectivity
end FiniteDrawing.Compile
