import SolverSmallArcData
import SolverDeformCompact

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

namespace SweepTest
open SaddleShell (Point)
variable {J ι : Type}

variable [Fintype J]
open Set

def domain (w : Window) := {z : ℝ × ℝ | w.allows z.1 z.2}

theorem compact_good :
    IsCompact {u : J → ℝ | Good u} := by
  have m : {u : J → ℝ | Good u} = Deform.weights {Set.univ} := by
    ext u
    constructor
    · rintro ⟨a,b⟩
      exact ⟨⟨a,_,rfl,fun _ k => (k trivial).elim⟩,b⟩
    exact fun h => ⟨h.1.pos,h.2⟩
  rw [m]
  exact Deform.compact_weights _

theorem compact_sweep {s : Stroke J} (h : IsCompact (domain s.interval)) :
    IsCompact (swept s) := by
  let F := fun z : (ℝ × ℝ) × (J → ℝ) => Deform.place (s.atPair z.1.1 z.1.2) z.2
  have c : Continuous F := by
    refine continuous_finsetSum _ (fun i _ => ?_)
    exact ((continuous_apply i).comp continuous_snd).smul
      ((continuous_const.add ((continuous_fst.comp continuous_fst).smul continuous_const)).add
        ((continuous_snd.comp continuous_fst).smul continuous_const))
  have e : swept s = F '' (domain s.interval ×ˢ {u | Good u}) := by
    ext p
    constructor
    · rintro ⟨x,y,a,b⟩
      obtain ⟨u,m,l⟩ := (placed _ _).mp b
      exact ⟨((x,y),u),⟨a,m⟩,l⟩
    rintro ⟨⟨⟨x,y⟩,u⟩,⟨a,b⟩,rfl⟩
    exact ⟨x,y,a,(placed _ _).mpr ⟨u,b,rfl⟩⟩
  rw [e]
  exact (h.prod compact_good).image c

#print axioms compact_sweep

end SweepTest
end TriangleTree.SmallTest
