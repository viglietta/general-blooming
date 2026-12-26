import StripTopologyTrack
noncomputable section
namespace PairedInteger.Strip.Topology.Track
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open DividerSpine SaddlePolygon SaddlePolygon.Boundary
open scoped Classical
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {W V : View} {p q : Point}

def Surround (W V : View) (k : Fin W.size) (l : Fin V.size) :=
  W.atNum k.val = V.atNum (step l).val ∧ W.atNum (step k).val = V.atNum l.val ∧
  turn (W.atNum (back k).val) (W.atNum k.val) (V.atNum (step (step l)).val) = 0

theorem goes (W : View) (k : Fin W.size) :
    Consecutive W.P (W.atNum k.val) (W.atNum (step k).val) :=
  ⟨_,(next_number W k.isLt).1, (next_number W k.isLt).2.trans
    (congrArg W.atNum (step_val k).symm)⟩

theorem previous {k : Fin W.size} {x : Point} (g : Consecutive W.P x (W.atNum k.val)) :
    W.atNum (back k).val = x := by
  have u := goes W (back k)
  rw [step_back] at u
  obtain ⟨v,h,r⟩ := g
  obtain ⟨w,a,b⟩ := u
  have t : w = v := by
    have z : W.P.next w = W.P.next v := Subtype.ext (b.trans r.symm)
    simpa only [W.P.prev_next] using congrArg W.P.prev z
  exact a.symm.trans ((congrArg Subtype.val t).trans h)

theorem following {k : Fin W.size} {x : Point} (g : Consecutive W.P (W.atNum k.val) x) :
    W.atNum (step k).val = x := by
  obtain ⟨v,h,r⟩ := g
  obtain ⟨w,a,b⟩ := goes W k
  have t : w = v := Subtype.ext (a.trans h.symm)
  exact b.symm.trans ((congrArg (fun v => (W.P.next v).val) t).trans r)

theorem arrange (k : Fin W.size) (l : Fin V.size) (a : W.atNum k.val = p)
    (b : W.atNum (step k).val = q) (c : V.atNum l.val = q) (d : V.atNum (step l).val = p)
    (t : Through W.P V.P false p) : Surround W V k l := by
  obtain ⟨x,y,h,g,u⟩ := t
  refine ⟨a.trans d.symm,b.trans c.symm,?_⟩
  rw [previous (W:=W) (k:=k) (x:=x) (a.symm ▸ (show Consecutive W.P x p from h)),
    following (W:=V) (k:=step l) (x:=y) (d.symm ▸ (show Consecutive V.P p y from g)),a,u]

theorem coordinate (v : W.P.Vertex) (k : Fin W.size) (h : k.val = W.P.ordinal W.i v) :
    W.atNum k.val = v.val ∧ W.atNum (step k).val = (W.P.next v).val := by
  rw [step_val,h]
  exact (directed W v).2

#print axioms arrange
end PairedInteger.Strip.Topology.Track
end
