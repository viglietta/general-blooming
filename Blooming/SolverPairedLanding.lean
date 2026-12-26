import SolverPairedMaterial

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddleShell SaddleShell.DividerMotion
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 400000

def land (w t : ℝ) (b : Bool) (P : Point) : Point :=
  if b then (spanLen w t + (w - P.1),0,P.2.2) else P

theorem last_position {w t : ℝ} {P : Point} (ht : 0 < t)
    (a : P.2.1 = 0 ∨ P.2.1 = t) :
    Dock.last w t P 2 = land w t (decide (P.2.1 = t)) P := by
  rcases a with a|a
  · rw [Dock.fixed a]
    simp [land,a,ht.ne]
  · rw [Dock.rear ht a,(bridge_ends w t 0 _).2.1]
    simp [land,a]

theorem net_position {ι : Type} {μ t : ℝ} {T : Tree ι μ t} {i : ι}
    (D : T.Bridge) (p : (T.plate i).Mark) (h : p.ordinary) :
    D.net p = D.frame.symm (land D.line.shift t p.rear (D.frame (T.carry 1 p))) := by
  have g : (D.coord p).2.1 = 0 ∨ (D.coord p).2.1 = t := by rw [D.height]; exact h
  rw [Tree.Bridge.net,Tree.Bridge.releaseAt,last_position (T.plate i).thick g,D.height]
  rfl

variable {Ω : Type} {s : Ω → Word} {w t : Ω → ℝ} {b : Ω → Bool} {P : Ω → Point}

theorem land_read (u : Scalar s w) (v : Scalar s t)
    (h : Computes s (fun x => [b x])) (g : Spatial s P) :
    Spatial s (fun x => land (w x) (t x) (b x) (P x)) := by
  have d := ((u.pow 2).add (v.pow 2)).sqrt
  exact if_point (P:=fun x => (spanLen (w x) (t x) + (w x - (P x).1),0,(P x).2.2))
    h ⟨d.add (u.sub g.fst),Scalar.zero s,g.thd⟩ g

#print axioms net_position
#print axioms land_read
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
