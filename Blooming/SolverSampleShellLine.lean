import SolverSampleShellDrive

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 340000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}

open Growth Growth.Cover Output Set
open TriangleTree.Blade.Joint (Corner)
open FanSample.Deck (vertices)
set_option synthInstance.maxHeartbeats 100000

namespace Station
variable {n : ℕ} {C : Profile n μ} {B : Option (Fin (n+1))}
    {m : Slot (Fin (n+1))} {p : Point} {z : ℝ}

theorem cap_face {ι : Type} (D : Fill.Mesh ι n) (j : ι)
    (a : z = 0 ∨ z = 1)
    (h : p ∈ convexHull ℝ (vertices (Block.tile C D z j))) :
    (Station.mk _ C B none).carries p := by
  have b : p ∈ Block.caps C := by
    rw [Block.cap_union C D]
    rcases a with rfl|rfl
    · exact .inl (mem_iUnion.mpr ⟨j,h⟩)
    exact .inr (mem_iUnion.mpr ⟨j,h⟩)
  obtain ⟨q,w,rfl⟩ := b
  let U := Station.mk _ C B none
  change U.contains (U.pull (U.base q))
  rw [U.pull_base]
  exact .inl w

theorem wall_face (i : Fin (n+1)) (j : Fin 2)
    (a : ∀ q, RimAt C.K i q → Part C.K B μ q m)
    (h : p ∈ convexHull ℝ (vertices (Block.strip C i j))) :
    (Station.mk _ C B m).carries p := by
  have b : p ∈ Block.wall C i := by
    rw [Block.strip_image]
    exact mem_iUnion.mpr ⟨j,h⟩
  obtain ⟨u,v,z,t,rfl⟩ := b
  let U := Station.mk _ C B m
  change U.contains (U.pull (U.base (C.A.edge i u z)))
  rw [U.pull_base]
  exact a _ (Block.along C i v t)

theorem tip (i : Fin (n+1)) (u z : ℝ) (b : Bool) :
    (Station.mk _ C B (some (b,i))).leverage (Block.mark C i u z) =
      if b then 1-z else z := by
  let U := Station.mk _ C B (some (b,i))
  change U.arm (U.pull (U.base (C.A.edge i u z))) = _
  rw [U.pull_base]
  rfl

theorem strip_load (C : Profile n μ) (B : Option (Fin (n+1)))
    (i : Fin (n+1)) (b : Bool) (j : Fin 2) (c : Corner) :
    (Station.mk _ C B (some (b,i))).leverage
      (c.get (Block.strip C i (Casing.orient b j))) =
      if b then 1-Casing.depth (Casing.rowPair (fun _ => false) (fun _ => true)
        false (Casing.orient b j) c) else
        Casing.depth (Casing.rowPair (fun _ => false) (fun _ => true)
          false (Casing.orient b j) c) := by
  generalize Casing.orient b j = k
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) k with rfl|rfl <;>
    cases c <;> exact tip _ _ _ _

#print axioms cap_face
#print axioms wall_face
#print axioms strip_load
end Station
end TriangleTree.Book.Jacket
