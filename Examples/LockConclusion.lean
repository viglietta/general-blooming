import Extract
import LockFile
import SepTable
import NumericInit
import Verify13
import Verify16

noncomputable section
namespace SmallLock
open SaddleShell FiniteDrawing ContinuousBlooming.Drawings.Integer
open Triangles (solid)
open scoped Classical

set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

def ThreeFaces {α : Type} (D : Data α) : Prop :=
  ∃ i j k : α, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ∀ N : Flattening D, N.Collision i j ∨ N.Collision j k ∨ N.Collision i k

def Statement (m : Gate.Model) (n triangles quadrilaterals : ℕ) (f : File) : Prop :=
  Gate.Legal m f ∧ f.length = n ∧ (Gate.nodes (solid f)).card = 10 ∧
  (Finset.univ.filter (fun i => (Gate.corners (solid f) i).card = 3)).card = triangles ∧
  (Finset.univ.filter (fun i => (Gate.corners (solid f) i).card = 4)).card = quadrilaterals ∧
  (∀ i j, i ≠ j → ¬PlanarFace (polygon (solid f) i ∪ polygon (solid f) j)) ∧
  (∀ r : ContactPolicy, ¬Nonempty (Motion (solid f) r)) ∧ ThreeFaces (solid f)

namespace Ex13

theorem small : Statement .general 13 10 3 tab.file := by
  have eq : solid tab.file = tab.pts := funext fun i => tab.represented i
  obtain ⟨p,q,z,c⟩ := tab.verified distinct rows pairs
  obtain ⟨g,nf⟩ := c.geo
  let P := fun i => toPt (tab.P i)
  let Q := fun i => toPt (tab.Q i)
  have data : ∀ i, tab.pts i = ((rows13 i).map (fun a => (P a.1,Q a.2))).toFinset := fun _ => rfl
  obtain ⟨s,l,t,n,k,u,v⟩ := incidence13 P Q p q data
  have ok : Gate.Legal .general tab.file := by
    refine ⟨?_,by rw [eq]; exact g.surface,by rw [eq]; exact s,
      by rw [eq]; exact l,by rw [eq]; exact t⟩
    intro i
    unfold Gate.rowOK
    rw [eq,tab.rowLen]
    exact ⟨(k i).1,(k i).2,z i,trivial⟩
  unfold Statement
  rw [eq]
  have a := Table.strip13 (P := P) (Q := Q) data
  have pos : 0 < (scale : ℝ) := Int.cast_pos.mpr initial.1
  refine ⟨ok,rfl,n,u,v,nf,locked (α := Fin 13) (D := tab.pts) P Q _ pos g.surface z
    0 1 1 2 3 3 4 a initial.2,?_⟩
  exact ⟨(0 : Fin 13),(2 : Fin 13),(4 : Fin 13),a.n03,a.n06,a.n36,
    three_face_collision (α := Fin 13) (D := tab.pts) P Q _ pos g.surface 0 1 1 2 3 3 4 a initial.2⟩

end Ex13

namespace Ex16

theorem small : Statement .triangular 16 16 0 tab.file := by
  have eq : solid tab.file = tab.pts := funext fun i => tab.represented i
  obtain ⟨p,q,z,c⟩ := tab.verified distinct rows pairs
  obtain ⟨g,nf⟩ := c.geo
  let P := fun i => toPt (tab.P i)
  let Q := fun i => toPt (tab.Q i)
  have data : ∀ i, tab.pts i = ((rows16 i).map (fun a => (P a.1,Q a.2))).toFinset := fun _ => rfl
  obtain ⟨s,l,t,n,k,u,v,tri⟩ := incidence16 P Q p q data
  have ok : Gate.Legal .triangular tab.file := by
    refine ⟨?_,by rw [eq]; exact g.surface,by rw [eq]; exact s,
      by rw [eq]; exact l,by rw [eq]; exact t⟩
    intro i
    unfold Gate.rowOK
    rw [eq,tab.rowLen]
    exact ⟨(k i).1,(k i).2,z i,tri i⟩
  unfold Statement
  rw [eq]
  have a := Table.strip16 (P := P) (Q := Q) data
  have pos : 0 < (scale : ℝ) := Int.cast_pos.mpr initial.1
  refine ⟨ok,rfl,n,u,v,nf,locked (α := Fin 16) (D := tab.pts) P Q _ pos g.surface z
    0 1 2 3 4 5 6 a initial.2,?_⟩
  exact ⟨(0 : Fin 16),(3 : Fin 16),(6 : Fin 16),a.n03,a.n06,a.n36,
    three_face_collision (α := Fin 16) (D := tab.pts) P Q _ pos g.surface 0 1 2 3 4 5 6 a initial.2⟩

end Ex16

end SmallLock
