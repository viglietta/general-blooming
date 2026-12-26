import SolverFanChain
import SolverWingApply

noncomputable section
namespace TriangleTree.Blade
open SaddleShell (Point)
open SaddleKin (V)
open Scale Crossing

def signed (b : Bool) (p : Point) : V :=
  if b then ⟨p.2.1,p.1,-p.2.2⟩ else ⟨p.1,p.2.1,p.2.2⟩

theorem orient_signed (b : Bool) (p : Point) : orient b (signed b p) = p := by
  cases b <;> simp [orient,signed]

theorem Frame.signed_place (A : Frame) (b : Bool) (v : V) :
    signed b (A.place v) = toWorld (signed b A.e) (signed b A.n) (signed b A.b) v := by
  cases b <;> ext <;> simp [signed,place,toWorld,SaddleKin.add,SaddleKin.sm,
    Prod.smul_fst,Prod.smul_snd]
  ring

end TriangleTree.Blade
