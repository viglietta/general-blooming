import SolverFanBridgeCells

noncomputable section
namespace TriangleTree.SmallTest
open scoped Classical
open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open SaddleShell (Point ContactPolicy Placement)
open Book Book.Jacket Book.Development Book.Development.Address Book.BridgeMotion
open Growth.Cover (Skin net)
open Bridge FiniteDrawing
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 260000

open Blade.Joint (Corner starts)
open Deform (Gap)
open Growth.Cover (hinges)
open Relation
open FanSample.Deck (vertices)
open Output (data)
variable {n : ℕ} {I : SingleCut.Instance n} {q : Casing.Site I → Point}
    {f g : Skin I → Face} {D : Type}

namespace Drawing
variable {F : FiniteDrawing.Data D} {P : D → Placement}

def Follows (F : FiniteDrawing.Data D) (P : D → Placement) := ∀ i, ∀ p ∈ F i, (P i).f p.1 = p.2

private theorem linear (E : Placement) (x y : Point) {a b : ℝ}
    (l : a + b = 1) :
    E.f (a • x + b • y) = a • E.f x + b • E.f y :=
  FiniteDrawing.weighted (s:=Set.univ) (f:=E.f) (fun x _ y _ => E.rigid x y)
    (Set.mem_univ _) (Set.mem_univ _) l (Set.mem_univ _)

theorem Follows.moved (w : Follows F P) (i : D) (x : Point) (h : x ∈ polygon F i) :
    (P i).f x ∈ outline F i := by
  suffices polygon F i ⊆ (P i).f ⁻¹' outline F i from this h
  apply convexHull_min
  · rintro _ ⟨p,u,rfl⟩
    show (P i).f p.1 ∈ outline F i
    rw [w i p u]
    exact subset_convexHull ℝ _ ⟨p,u,rfl⟩
  intro x hx y hy a b X Y l
  rw [Set.mem_preimage,linear _ _ _ l]
  exact convex_convexHull ℝ _ hx hy X Y l

theorem Follows.common (w : Follows F P)
    (pins : ∀ i j, ∀ p ∈ F i, ∀ q ∈ F j, p.2 = q.2 → p = q)
    (meet : ∀ i j, outline F i ∩ outline F j ⊆ convexHull ℝ (stops F i ∩ stops F j))
    (i j : D) {x y : Point} (hx : x ∈ polygon F i) (hy : y ∈ polygon F j)
    (same : (P i).f x = (P j).f y) : x = y := by
  let K := {z : Point | ∃ p, (P i).f p = z ∧ (P j).f p = z}
  have inc : stops F i ∩ stops F j ⊆ K := by
    rintro _ ⟨⟨p,u,rfl⟩,⟨q,v,e⟩⟩
    obtain rfl := pins i j p u q v e.symm
    exact ⟨_,w i _ u,w j _ v⟩
  have cv : Convex ℝ K := by
    rintro _ ⟨a,m,n⟩ _ ⟨b,h,k⟩ s t _ _ l
    exact ⟨s • a + t • b,by rw [linear _ _ _ l,m,h],by rw [linear _ _ _ l,n,k]⟩
  have h : (P i).f x ∈ K := convexHull_min inc cv
    (meet i j ⟨w.moved i _ hx,same.symm ▸ w.moved j _ hy⟩)
  obtain ⟨z,h,k⟩ := h
  exact ((P i).injective h.symm).trans ((P j).injective (k.trans same))

#print axioms Follows.common
end Drawing
end TriangleTree.SmallTest
