import StripPositiveCycle
import DividerMotionPair

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleShell.DividerMotion
open SaddlePolygon SaddlePolygon.Boundary
open scoped Classical
set_option maxHeartbeats 350000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {d m : ℕ} {J : SingleCut.Instance m} {i : Tile J}

namespace Cycle
open SaddleShell (Placement mix3)
variable (C : Cycle d) (F : Placement)

def originIndex : C.outline.Vertex := C.vertex ⟨0,by have := C.count; omega⟩
def original : Original := ⟨C.hull,C.outline,C.originIndex,F⟩
def spatial (i : Fin d) := F.f ((C.p i).1,(C.p i).2,0)

def tag : (C.original F).Edge ≃ Fin d := (C.outline.labels C.originIndex).trans C.vertex.symm
def addr : (C.original F).Edge ≃ Fin d := (C.tag F).trans (first C.rev).symm

theorem tag_eq (k : (C.original F).Edge) :
    C.vertex (C.tag F k) = C.outline.labels C.originIndex k :=
  C.vertex.apply_symm_apply _

theorem tag_read (k : (C.original F).Edge) :
    (C.original F).corner k false = C.spatial F (C.tag F k) := by
  change F.f (((C.outline.labels C.originIndex k).val).1,((C.outline.labels C.originIndex k).val).2,0) = _
  rw [← C.tag_eq F k]
  rfl

theorem starting (k : (C.original F).Edge) : first C.rev (C.addr F k) = C.tag F k :=
  (first C.rev).apply_symm_apply _

theorem ending (k : (C.original F).Edge) : last C.rev (C.addr F k) = C.tag F (k+1) := by
  apply C.vertex.injective
  exact (C.consecutive (C.addr F k)).symm.trans ((congrArg C.outline.next
    ((congrArg C.vertex (C.starting F k)).trans (C.tag_eq F k))).trans
    ((C.outline.labels_next C.originIndex k).symm.trans (C.tag_eq F (k+1)).symm))

theorem direction (k : (C.original F).Edge) :
    C.addr F (k+1) = step (C.addr F k) ∨ C.addr F k = step (C.addr F (k+1)) := by
  have h := (C.ending F k).trans (C.starting F (k+1)).symm
  cases e : C.rev <;> rw [e] at h
  · exact .inl h.symm
  exact .inr h

theorem corners (k : (C.original F).Edge) :
    (C.original F).corner k false = C.spatial F (first C.rev (C.addr F k)) ∧
    (C.original F).corner k true = C.spatial F (last C.rev (C.addr F k)) := by
  rw [C.starting F k,C.ending F k]
  exact ⟨C.tag_read F k,C.tag_read F (k+1)⟩

def order (i : Tile J) (C : Cycle (sideCount J i)) (F : Placement) : Order i (C.original F) where
  addr := C.addr F
  neighbor k b := by
    cases b
    · change (C.addr F (k-1)).val = _ ∨ _ = ((C.addr F (k-1)).val+1)%_
      have h := C.direction F (k-1)
      rw [sub_add_cancel] at h
      rcases h with h|h
      · exact .inr ((congrArg Fin.val h).trans (step_val _))
      exact .inl ((congrArg Fin.val h).trans (step_val _))
    change (C.addr F (k+1)).val = _ ∨ _ = ((C.addr F (k+1)).val+1)%_
    rcases C.direction F k with h|h
    · exact .inl ((congrArg Fin.val h).trans (step_val _))
    exact .inr ((congrArg Fin.val h).trans (step_val _))

def edge (k : Fin d) : (C.original F).Edge := (C.addr F).symm k
theorem edge_addr (k : Fin d) : C.addr F (C.edge F k) = k :=
  (C.addr F).apply_symm_apply _

theorem edge_spec (k : Fin d) :
    ((C.original F).corner (C.edge F k) false = C.spatial F k ∧
      (C.original F).corner (C.edge F k) true = C.spatial F (step k)) ∨
    ((C.original F).corner (C.edge F k) true = C.spatial F k ∧
      (C.original F).corner (C.edge F k) false = C.spatial F (step k)) := by
  have h := C.corners F (C.edge F k)
  rw [C.edge_addr F] at h
  cases e : C.rev <;> rw [e] at h
  · exact .inl h
  exact .inr h.symm

#print axioms order
#print axioms edge_spec
end Cycle
end PairedInteger.Strip.Topology
end
