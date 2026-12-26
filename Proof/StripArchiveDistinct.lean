import StripArchiveShape
noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open FiniteDrawing
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {μ t : ℝ}
  {T : Tree (Tile J) μ t}

open TriangleTree.Book.Jacket.Repaired (Frame)
open ContinuousBlooming.Drawings.Integer (File embed code language)
open ContinuousBlooming.Drawings.Integer.Triangles (solid)

def Unique {α : Type} (r : List (α × α)) := r.Nodup ∧ (r.map Prod.fst).Nodup ∧ (r.map Prod.snd).Nodup

namespace Archive
variable (B : Archive T) (U : Frame)

theorem transferred (d : B.X.layout.Face) {x y : Point × Point}
    (a : x ∈ U.rows B.corners d) (b : y ∈ U.rows B.corners d) :
    (x.1 = y.1 ∨ x.2 = y.2) → x = y := by
  obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨q,k,rfl⟩ := Finset.mem_image.mp b
  have u := (B.pair.mp h).2
  have v := (B.pair.mp k).2
  intro e
  have g : p.1 = q.1 := by
    rcases e with e|e
    · exact U.f.injective e
    have z : p.2 = q.2 := U.f.injective e
    apply Placement.dist_zero
    rw [← B.X.net_rigid (B.corner_point h) (B.corner_point k),←u,←v,z]
    simp [sqDist]
  exact congrArg U.pair (Prod.ext g (by rw [u,v,g]))

theorem cardinal (d : B.X.layout.Face) :
    (U.rows B.corners d).card = (vertices (B.X.polygon d)).ncard := by
  rw [Frame.rows,Finset.card_image_of_injective _ (show Function.Injective U.pair from
    fun _ _ e => Prod.ext (U.f.injective (congrArg Prod.fst e)) (U.f.injective (congrArg Prod.snd e))),
    corners,Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)]
  exact (Set.ncard_eq_toFinset_card _ _).symm

theorem unique (d : B.X.layout.Face) (r : List (Point × Point))
    (e : r.toFinset = U.rows B.corners d)
    (h : r.length = (vertices (B.X.polygon d)).ncard) : Unique r := by
  have c : r.Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m:=(r : Multiset (Point × Point)))).mp
    change r.toFinset.card = r.length
    rw [e,h,B.cardinal]
  have k (x) (hx : x ∈ r) : x ∈ U.rows B.corners d := by rwa [←e,List.mem_toFinset]
  exact ⟨c,c.map_on (fun x a y b w => B.transferred U d (k x a) (k y b) (.inl w)),
    c.map_on (fun x a y b w => B.transferred U d (k x a) (k y b) (.inr w))⟩

#print axioms unique
end Archive
end PairedInteger.Strip.Topology
end
