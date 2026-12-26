import SolverAddressLayer

namespace Bridge.Workspace.Param.Address
open Complexity FiniteDrawing.FiniteZero Thom Sweep Flexible
open SourceSpace (Bits)
noncomputable section

variable {r : Query} (d : SweepData r)

theorem root (v : ℕ) (b : Bool) :
    d.q.eval ((trace d v).edge b) = 0 := by
  unfold trace
  generalize recover d v = t
  rcases t with e|⟨s,j⟩
  · cases e
    · cases b <;> exact d.a
    · cases b <;> exact d.b
  · cases b
    · exact s.val.lo_root
    · exact s.val.hi_root

theorem member (v : ℕ) (b : Bool) : (trace d v).port b ∈ layer r d.q := by
  have h := (trace d v).port_mem b
  exact ⟨h.1,by rw [show altitude r ((trace d v).port b) = _ from h.2,root]⟩

theorem link_iff (u v : ℕ) (a b : Bool) :
    Link (r:=r) (trace d u) (trace d v) a b ↔
    JoinedIn (layer r d.q) ((trace d u).port a) ((trace d v).port b) := by
  rw [← layer_path d.q d.atlas.nonzero (root d u a) ((trace d u).port_mem a)]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  have x := (connectedComponentIn_subset _ _ h).2
  exact x.symm.trans ((trace d v).port_mem b).2

def anchor (i : Bits (d.w+1)) :=
  (trace d (Controller.value (body i).val)).port (side i)

def allowed (i : Bits (d.w+1)) := usable d (Controller.value (body i).val)

theorem anchor_mem (i : Bits (d.w+1)) : anchor d i ∈ layer r d.q :=
  member d _ _

def descend (i j : Bits (d.w+1)) :=
  body i = body j ∨ allowed d i ∧ allowed d j ∧
    JoinedIn (layer r d.q) (anchor d i) (anchor d j)

theorem same_layer : r.path ↔ SingleCut.Reach (descend d)
    (tip d.source false) (tip d.target false) := by
  have e : expand (selectedLink d) = descend d := by
    funext i j
    apply propext
    exact or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (link_iff d _ _ _ _)))
  rw [expanded d,e]

#print axioms anchor_mem
#print axioms same_layer
end
end Bridge.Workspace.Param.Address
