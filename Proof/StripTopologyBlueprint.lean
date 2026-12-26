import StripTopologyIndices
import DividerSpineRouting
import DividerMotionIncidenceComplete
import DividerMotionSolid

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 240000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}

def linked (J : SingleCut.Instance m) (i : Tile J) (k : ℕ) : Option (Tile J) :=
  if h : ∃ j, Hinge J i k j then some h.choose else none

theorem linked_iff {i j : Tile J} {k : ℕ} :
    linked J i k = some j ↔ Hinge J i k j := by
  unfold linked
  split
  · rename_i h
    exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,fun a => congrArg some (unique h.choose_spec a)⟩
  rename_i h
  exact ⟨fun e => (by cases e),fun a => (h ⟨j,a⟩).elim⟩

theorem free_iff {i : Tile J} {k : ℕ} :
    linked J i k = none ↔ Free J i k := by
  unfold linked Free
  split <;> rename_i h
  · exact ⟨fun e => (by cases e),fun a => (a h.choose h.choose_spec).elim⟩
  exact ⟨fun _ j a => (h ⟨j,a⟩).elim,fun _ => rfl⟩

structure Order (i : Tile J) (P : Original) where
  addr : P.Edge ≃ Fin (sideCount J i)
  neighbor : ∀ k b,
    (addr (P.angle k b)).val = ((addr k).val+1)%sideCount J i ∨
    (addr k).val = ((addr (P.angle k b)).val+1)%sideCount J i

namespace Order
variable {i j : Tile J} {P : Original}

theorem count (u : Order i P) : P.polygon.verts.card = sideCount J i := by
  rw [←P.polygon.size P.start]
  exact (Fintype.card_fin _).symm.trans ((Fintype.card_congr u.addr).trans (Fintype.card_fin _))

theorem around (u : Order i P) (k : P.Edge) (h : Hinge J i (u.addr k).val j) (b : Bool) :
    linked J i (u.addr (P.angle k b)).val = none := by
  apply free_iff.mpr
  rcases u.neighbor k b with e|e
  · rw [e]
    exact separate h
  intro l g
  exact separate g j (e ▸ h)
end Order

structure Assembly (J : SingleCut.Instance m) where
  surface : Tile J → Original
  cyclic : ∀ i, Order i (surface i)
  joint : Tile J → Joint
  pair : ∀ i j, (build J).link i j → (surface i).Pair (surface j) (joint j)
  parentSide : ∀ i j h, ((cyclic i).addr (pair i j h).i).val = (sides J j).1
  childSide : ∀ i j h, ((cyclic j).addr (pair i j h).j).val = (sides J j).2

namespace Assembly
variable (A : Assembly J) {i j : Tile J}
def rootEdge : (A.surface (Scheme.root J)).Edge :=
  (A.cyclic _).addr.symm ⟨0,by have := (sizes J (Scheme.root J)).1; omega⟩

theorem root_index : ((A.cyclic _).addr A.rootEdge).val = 0 := by
  rw [rootEdge,Equiv.apply_symm_apply]

theorem parent_mark (h : (build J).link i j) :
    Hinge J i ((A.cyclic i).addr (A.pair i j h).i).val j :=
  ⟨(parent_iff.mp h).1,.inl ⟨(parent_iff.mp h).2,(A.parentSide i j h).symm⟩⟩

theorem child_mark (h : (build J).link i j) :
    Hinge J j ((A.cyclic j).addr (A.pair i j h).j).val j :=
  ⟨(parent_iff.mp h).1,.inr ⟨rfl,(A.childSide i j h).symm⟩⟩

def blueprint : Blueprint (Tile J) where
  panel := A.surface
  hub := Scheme.root J
  spare := A.rootEdge
  edge := (build J).link
  parent := (build J).predecessor
  unique := fun _ _ _ => (build J).link_unique
  joint := A.joint
  path := (build J).walk [] (fun j l => A.joint j :: l)
  root := (build J).walk_root _ _
  path_eq := fun _ _ h => (build J).walk_edge _ _ h
  pair := A.pair
  hinge i k := linked J i ((A.cyclic i).addr k).val
  pHinge _ _ h := linked_iff.mpr (A.parent_mark h)
  cHinge _ _ h := linked_iff.mpr (A.child_mark h)
  pFree i _ h b := (A.cyclic i).around _ (A.parent_mark h) b
  cFree _ j h b := (A.cyclic j).around _ (A.child_mark h) _
  bridge := by rw [A.root_index]; exact free_iff.mpr (bridge J)

theorem complete : A.blueprint.Complete := by
  intro i k ne
  change linked J i ((A.cyclic i).addr k).val ≠ none at ne
  have z := mt free_iff.mpr ne
  unfold Free at z
  push Not at z
  obtain ⟨j,a,b⟩ := z
  have h := (incidence J j a).1
  rcases b with ⟨rfl,e⟩|⟨rfl,e⟩
  · exact .inl ⟨j,h,(A.cyclic _).addr.injective
      (Fin.ext (e.symm.trans (A.parentSide _ _ h).symm))⟩
  exact .inr ⟨_,h,(A.cyclic _).addr.injective
    (Fin.ext (e.symm.trans (A.childSide _ _ h).symm))⟩

theorem routing : DividerTree.Slabs.Routing (build J).D.mount A.blueprint := by
  refine ⟨rfl,?_⟩
  intro i j
  change (build J).link i j ↔ _
  rcases i with p|b <;> rcases j with t|c
  · exact Scheme.ordered_iff p t
  · exact eq_comm
  · rfl
  rfl

theorem bound (i : Tile J) : (A.blueprint.panel i).polygon.verts.card ≤ 12 :=
  (A.cyclic i).count.trans_le (sizes J i).2

#print axioms blueprint
#print axioms complete
#print axioms routing
end Assembly
end PairedInteger.Strip.Topology
end
