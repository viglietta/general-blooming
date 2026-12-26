import SolverFanBridgePins
import SolverFanBridgeWhole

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

structure Genuine (F : FiniteDrawing.Data D) : Prop where
  ball : Deform.BoundsBall (⋃ i, polygon F i)
  three : ∀ i, Growth.triangle (starts F i)
  original : ∀ i j, polygon F i ∩ polygon F j ⊆
    convexHull ℝ (starts F i ∩ starts F j)
  distinct : Function.Injective (starts F)
  noncoplanar : ∀ i j, i ≠ j → ∃ x ∈ starts F i, ∃ y ∈ starts F i, ∃ z ∈ starts F i,
    ∃ w ∈ starts F j, Deform.orient x y z w ≠ 0
  rigid : ∃ P, Follows F P
  plane : ∃ n c, 0 < Spine.sq n ∧ ∀ i, ∀ x ∈ stops F i, Spine.ip n x = c
  developed : ∀ i j, outline F i ∩ outline F j ⊆ convexHull ℝ (stops F i ∩ stops F j)
  connected : ∀ i j, ReflTransGen (adjacent F) i j
  acyclic : ∀ h : ℕ → D, (∀ i, adjacent F (h i) (h (i+1))) → ∃ i, h i = h (i+2)
  pins : ∀ i j, ∀ p ∈ F i, ∀ q ∈ F j, p.2 = q.2 →
    p = q ∧ ReflTransGen (attached F p) i j

theorem Genuine.common {F : FiniteDrawing.Data D} (w : Genuine F) {P : D → Placement}
    (k : Follows F P) (i j : D) {x y : Point} (hx : x ∈ polygon F i)
    (hy : y ∈ polygon F j) (same : (P i).f x = (P j).f y) : x = y :=
  k.common (fun i j _ a _ b e => (w.pins i j _ a _ b e).1) w.developed i j hx hy same

theorem intrinsic (u : SoundPair I f g) : Genuine (data f g) := by
  refine ⟨u.surface.body,u.surface.three,u.surface.meet,u.surface.distinct,
    u.surface.genuine,?_,?_,flat_meet u,?_,?_,
    fun _ _ _ a _ b e => pinned u a b e⟩
  · obtain ⟨_,b,_,rfl⟩ := u.developed
    refine ⟨b.linkage.placed b.linkage.goal b.linkage.finish,?_⟩
    intro i p k
    obtain ⟨v,rfl⟩ := (record _ _).mp k
    cases v <;> rfl
  · obtain ⟨n,c,a,b⟩ := u.flat
    refine ⟨n,c,a,?_⟩
    rintro i _ ⟨p,k,rfl⟩
    obtain ⟨v,rfl⟩ := (record _ _).mp k
    exact b _ _
  · rw [adj_eq]
    exact u.connected
  rw [adj_eq]
  exact u.tree

#print axioms Genuine.common
#print axioms intrinsic
end Drawing
end TriangleTree.SmallTest
