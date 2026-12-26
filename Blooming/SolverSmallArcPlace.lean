import SolverSmallArcLibrary
import SolverBookDevelopFrame
import SolverSampleShellInner
import SolverFanWriteMounted

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

namespace SweepTest
open SaddleShell (Point)
variable {J ι : Type}

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
open SaddleKin (V)
open Book.Attach.Backbone (direction)
variable {X : Type} {s : X → Word}
set_option synthInstance.maxSize 512

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout Listed labels)

open SaddleShell (Placement)
open Book.Development
open Book.Jacket (FrameData)

def placed (E : Placement) (t : Stroke J) : Stroke J :=
  ⟨t.interval,E.f ∘ t.base,Frame.linear E ∘ t.first,Frame.linear E ∘ t.second⟩

theorem placed_pair (E : Placement) (t : Stroke J) (u v : ℝ) :
    (placed E t).atPair u v = E.f ∘ t.atPair u v := by
  funext i
  have k := Frame.add E (t.base i + u • t.first i) (v • t.second i)
  rw [Frame.add E (t.base i) (u • t.first i),Frame.smul,Frame.smul] at k
  simp only [placed,Stroke.atPair,Function.comp_apply]
  simp only [Frame.linear] at k ⊢
  rw [sub_eq_iff_eq_add.mp k]
  abel

theorem region_image (E : Placement) (p : J → Point) :
    region (E.f ∘ p) = E.f '' region p := by
  rw [region,Set.range_comp,region,(Book.Jacket.Grid.blend E).hull]

theorem swept_placed (E : Placement) (t : Stroke J) :
    swept (placed E t) = E.f '' swept t := by
  ext p
  constructor
  · rintro ⟨x,y,u,a⟩
    rw [placed_pair,region_image] at a
    obtain ⟨q,v,rfl⟩ := a
    exact ⟨q,⟨x,y,u,v⟩,rfl⟩
  rintro ⟨q,⟨x,y,u,a⟩,rfl⟩
  exact ⟨x,y,u,by rw [placed_pair,region_image]; exact ⟨_,a,rfl⟩⟩

variable {E : X → Placement} {t : X → Stroke J}

theorem read_point {p : X → Point} (a : ∀ k, Scalar s (fun x => coord (p x) k)) :
    Spatial s p := ⟨a none,a (some false),a (some true)⟩

theorem frame_point (f : FrameData s E) {p : X → Point} (a : Spatial s p) :
    Spatial s (fun x => (E x).f (p x)) := f.read id (Computes.source s) (p:=p) a

theorem frame_linear (f : FrameData s E) {p : X → Point} (a : Spatial s p) :
    Spatial s (fun x => Frame.linear (E x) (p x)) :=
  (frame_point f a).minus (frame_point f (p:=fun _ => 0)
    ⟨Scalar.zero s,Scalar.zero s,Scalar.zero s⟩)

theorem place_data (f : FrameData s E) (h : StrokeData s t) :
    StrokeData s (fun x => placed (E x) (t x)) := by
  rintro (j|⟨(_|(_|_)),i,k⟩)
  · exact h (.inl j)
  · exact vector_coordinate (frame_point f (read_point (p:=fun x => (t x).base i)
      (fun j => h (.inr (none,i,j))))) k
  · exact vector_coordinate (frame_linear f (read_point (p:=fun x => (t x).first i)
      (fun j => h (.inr (some false,i,j))))) k
  · exact vector_coordinate (frame_linear f (read_point (p:=fun x => (t x).second i)
      (fun j => h (.inr (some true,i,j))))) k

#print axioms place_data
#print axioms swept_placed

end SweepTest
end TriangleTree.SmallTest
