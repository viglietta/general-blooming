import AssemblyJoin

noncomputable section
namespace FreeNet
open SaddlePolygon.Ortho

variable {E V : Type} [Fintype E] [Fintype V]
variable (G : Network E V) (j₀ : V) {a : E → Bool} (ha : G.legal a)

def builtPattern : Pattern G j₀ a :=
  Assembly.pattern (dyadic_scale G j₀ (outlines G j₀)) ha

namespace Program
open Source.Marked Bridge Complexity
variable {n : ℕ} (I : SingleCut.Instance n)

def construct : Build I :=
  assemble I (builtPattern (net I) (selector I) (initial I))

theorem realized : StaticExistence := fun i => ⟨construct i.2⟩

theorem shell_complete :
    TapeSpace.InPSPACE shellTable ∧
    ∀ A, TapeSpace.InPSPACE A → PolyRed A shellTable :=
  if_static realized

#print axioms FreeNet.builtPattern
#print axioms FreeNet.Program.construct
#print axioms FreeNet.Program.realized
#print axioms FreeNet.Program.shell_complete
end Program
end FreeNet
