import SolverFanGapRecord
import SolverFanBallPatch
import SolverDeformUniform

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
variable {k : ℕ} {I : SingleCut.Instance k} {μ z : ℝ} (C : Casing I μ)

open Quilt (Local Share)
variable {y : Point} {R U : Set (Site I)}

theorem record_cover (a : C.Closed) (b : Bool) (t : Tag I) :
    C.records (fun c => (b,faceIDs I t c)) := by
  unfold faceIDs
  rcases piece I t with (i|j)|(i|j)
  · exact C.record_cap (C.namesRow a i.1) b i.2
  · exact C.record_cap (C.namesCol a j.1) b j.2
  · exact C.record_cap C.namesL b i
  exact C.record_cap (C.namesR a) b j

theorem record_rim (a : C.Closed) (p : Outer I) (j : Fin 2) :
    C.records (pairIDs (rimIDs I p) j) := by
  rcases p with ((u|v)|(i|k))|(l|r)
  · exact C.record_wall (C.namesRow a u.1) (Border.turn u.2)
      ((Border.fan_iff _).mpr (.inr ⟨_,rfl⟩)) j
  · exact C.record_wall (C.namesCol a v.1) (Border.turn v.2)
      ((Border.fan_iff _).mpr (.inr ⟨_,rfl⟩)) j
  · exact C.record_wall (C.namesRow a i) (Fin.last _) ((Border.fan_iff _).mpr (.inl rfl)) j
  · exact C.record_wall (C.namesCol a k) (Fin.last _) ((Border.fan_iff _).mpr (.inl rfl)) j
  · exact C.record_wall C.namesL (Border.left l)
      ((Border.left_iff (orderL I) _).mpr ⟨l,rfl⟩) j
  exact C.record_wall (C.namesR a) (Border.right r)
    ((Border.right_iff (orderR I) _).mpr (.inr ⟨r,rfl⟩)) j

theorem records_all (a : C.Closed) (i : Skin I) : C.records (siteIDs I i) := by
  rcases i with ((i|j)|i)|⟨p,j⟩
  · exact C.record_cover a false i
  · change C.records (siteIDs I (Rim.link j))
    rw [funext (site_bridge I j)]
    exact C.record_wall (C.namesR a) (Border.bridge _)
      ((Border.right_iff (orderR I) _).mpr (.inl rfl)) j
  · exact C.record_cover a true i
  change C.records (siteIDs I (Rim.strip p j))
  rw [funext (site_strip I p j)]
  exact C.record_rim a _ _

open Deform (Allowed total place Gap)

theorem located_mass (a : C.Closed) {u : Site I → ℝ}
    (m : Allowed (complex I) u) (b : total u = 1) :
    ∃ s, (∀ i ∈ s, u i ≠ 0) ∧ C.Located (place C.position u) s := by
  obtain ⟨_,⟨t,rfl⟩,l⟩ := m.localize
  let S := {i | u i ≠ 0}
  have c : S ⊆ patches I t := fun i h => by
    by_contra k
    exact h (l i k)
  have e : place C.position u ∈ Quilt.hull C.position S :=
    Deform.hull_of_mass m.pos (fun _ h => not_not.mp h) b
  obtain ⟨v,k,p⟩ := Quilt.reduce e
  exact ⟨v,fun _ r => k r,C.records_all a t _ _ p (k.trans c)⟩

theorem positive_gap (a : C.Closed) : ∃ d > 0, Gap (complex I) C.position d := by
  apply Deform.exists_gap
  intro u v h k dis l m e
  obtain ⟨s,b,p⟩ := C.located_mass a h l
  obtain ⟨t,f,q⟩ := C.located_mass a k m
  rw [e] at p
  obtain ⟨w,x,y⟩ := C.common_site a p q
  exact (dis w).elim (b w x) (f w y)

#print axioms positive_gap
end Casing
end TriangleTree.Book.Jacket
