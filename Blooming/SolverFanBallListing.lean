import SolverFanBallProperties
import SolverTreeCoverage
import SolverBookOutputTags
import SolverSampleClipHull

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

open Growth Growth.Cover Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open FanSample.Deck (vertices)
open Clear.Order.Layout (Tile)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

open TriangleTree.Blade.Joint (Corner)
namespace Casing
variable {k : ℕ} {I : SingleCut.Instance k}

open Crossing (transport)
open SaddleKin (coords)
open Clear.Order.Layout (valid face indices labels)
open Fill (hubs index index_value)
variable {n : ℕ}

theorem top_set (p : Site I → Point) (t : Piece I) :
    p '' patches I (Rim.top (tag I t)) = range (fun c => p (false,pieceIDs I t c)) := by
  rw [patches,← range_comp]
  apply congrArg Set.range
  funext c
  rw [Function.comp_apply,site_top,face_tag]

theorem transport_set (E : Placement) (x : Face) :
    vertices (transport E x) = E.f '' vertices x := by
  simp [vertices,transport]

theorem page_set {d : SaddleKin.Side} (h : 0 < n) (E : Placement)
    (u : ℕ → Point) (t : Tile d n) :
    vertices (transport E (face u t)) =
      range (fun c => E.f (u (node (hubs d h) t c).val)) := by
  obtain ⟨x,y,z⟩ := valid h t
  rw [transport_set,Clear.Order.Layout.labels,Set.image_insert_eq,Set.image_insert_eq,
    Set.image_singleton]
  have a : (node (hubs d h) t .apex).val = (indices t).a :=
    index_value (x.le.trans (y.le.trans (by omega)))
  have b : (node (hubs d h) t .lo).val = (indices t).b := index_value (y.le.trans (by omega))
  have e : (node (hubs d h) t .hi).val = (indices t).c :=
    index_value (j:=(indices t).c) (by omega)
  ext p
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨.apex,congrArg (fun j => E.f (u j)) a⟩
    · exact ⟨.lo,congrArg (fun j => E.f (u j)) b⟩
    exact ⟨.hi,congrArg (fun j => E.f (u j)) e⟩
  rintro ⟨(_|_|_),rfl⟩
  · exact .inl (congrArg (fun j => E.f (u j)) a)
  · exact .inr (.inl (congrArg (fun j => E.f (u j)) b))
  exact .inr (.inr (congrArg (fun j => E.f (u j)) e))

theorem ray_read (D : Chart n) (i : Fin (n+1)) (c : Corner) :
    c.get (D.chain.face i) = coords (D.corners (Node.ray i c)) := by
  cases c
  · rw [Node.ray_zero]
    rfl
  · rw [show Node.ray i .lo = i.succ.castSucc from Fin.ext (Node.ray_one i),Clip.preceding]
    rfl
  rw [show Node.ray i .hi = i.succ.succ from Fin.ext (Node.ray_two i),Clip.station]
  rfl

theorem fan_set (D : Chart n) (i : Fin (n+1)) (E : Placement) :
    vertices (transport E (D.chain.face i)) =
      range (fun c => E.f (coords (D.corners (Node.ray i c)))) := by
  have w (c) := congrArg E.f (ray_read D i c)
  ext p
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨.apex,(w .apex).symm⟩
    · exact ⟨.lo,(w .lo).symm⟩
    exact ⟨.hi,(w .hi).symm⟩
  rintro ⟨(_|_|_),rfl⟩
  · exact .inl (w .apex).symm
  · exact .inr (.inl (w .lo).symm)
  exact .inr (.inr (w .hi).symm)

#print axioms page_set
#print axioms fan_set
end Casing
end TriangleTree.Book.Jacket
