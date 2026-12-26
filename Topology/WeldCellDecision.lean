import WeldCellMotion

noncomputable section
namespace Welded
open SaddleShell SaddleShell.Crease SaddleShell.ActualFaces SaddleShell.DividerMotion FiniteDrawing
open ContinuousBlooming.Drawings.Integer
open ContinuousBlooming.Drawings.Integer.Triangles (solid)
open ContinuousBlooming.Drawings.Integer.Gate
open SurfaceExact.Polygon
open scoped Classical
open Set Relation Filter Topology
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500

variable {f : File} {i j k : Rows f} {p x y : Point}
variable {m : Gate.Model}

theorem geometric_language (r : ContactPolicy) (b : Bool) (w : Complexity.Word) :
    problem r b w ↔ ∃ f : File, code f = w ∧ Valid f ∧
      ∃ M : Motion (solid f) r, RigidFaces f M.send ∧ DisjointInteriors f M.send ∧
        (b = true → M.Strict) := by
  constructor
  · intro h
    obtain ⟨f,rfl,g⟩ := h
    exact ⟨f,rfl,(geometric_decision r b f).mp ⟨f,rfl,g⟩⟩
  rintro ⟨f,rfl,g⟩
  exact (geometric_decision r b f).mpr g

theorem cell_only (h : Legal m f) (s : sameFace f i j) : i = j := by
  unfold sameFace at s
  induction s with
  | refl => rfl
  | @tail a b _ k _ => exact (h.faces.nonflat a b k.1 k.2).elim

theorem no_diagonal (h : Legal m f) (i : Rows f) : wholeFace f i = polygon (solid f) i := by
  apply Set.Subset.antisymm _ (cell_subset ReflTransGen.refl)
  rintro x ⟨j,s,k⟩
  exact (cell_only h s).symm ▸ k

theorem forced_cell_collision (h : Legal m f) (no : ¬Gate.problem m .openFaces false (code f))
    (M : Attempt f) :
    ∃ t ∈ Corner.Time, ∃ i j, i ≠ j ∧
      ∃ p q, RelativeInterior (polygon (solid f) i) p ∧ RelativeInterior (polygon (solid f) j) q ∧
        M.send i p t = M.send j q t := by
  have ng : ¬problem .openFaces false (code f) := by
    intro u
    obtain ⟨_,N,_,_,g⟩ := (geometric_decision .openFaces false f).mp u
    exact no ⟨f,rfl,h,N,g⟩
  obtain ⟨t,ht,i,j,n,p,_,q,_,a,b,e⟩ := forced_interior_collision (valid_of_legal h.general) ng M
  rw [no_diagonal h] at a b
  exact ⟨t,ht,i,j,fun eq => n (eq ▸ ReflTransGen.refl),p,q,a,b,e⟩

end Welded
