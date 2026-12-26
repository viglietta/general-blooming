import SolverSmallMesh
import SolverFanBallSingleton
import SolverTreeTriples

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open SaddleShell (Point)
open Deform (Gap)
open Growth (edge)
variable {α : Type} [Fintype α] {p : α → Point} {K : Set (Set α)}
    {U V : Set α} {δ : ℝ}

def sheet (p : α → Point) (U : Set α) := convexHull ℝ (p '' U)

theorem meet (g : Gap K p δ) (l : 0 < δ) (a : U ∈ K) (b : V ∈ K) :
    sheet p U ∩ sheet p V = sheet p (U ∩ V) := by
  apply Set.Subset.antisymm
  · rintro x ⟨h,k⟩
    obtain ⟨u,m,o,e,z⟩ := Deform.of_hull a h
    obtain ⟨v,n,w,f,y⟩ := Deform.of_hull b k
    have q := g.mass_unique l m n (o.trans w.symm) (e.trans f.symm)
    subst v
    rw [← e]
    apply Deform.hull_of_mass m.pos _ o
    intro i k
    by_cases r : i ∈ U
    · exact y i (fun t => k ⟨r,t⟩)
    exact z i r
  exact Set.subset_inter
    (convexHull_mono (Set.image_mono Set.inter_subset_left))
    (convexHull_mono (Set.image_mono Set.inter_subset_right))

theorem contact (g : Gap K p δ) (l : 0 < δ) (a : U ∈ K) (b : V ∈ K) :
    edge (sheet p U) (sheet p V) ↔ edge U V := by
  unfold edge
  rw [meet g l a b]
  constructor
  · rintro ⟨x,y,w,h,k⟩
    by_contra j
    rcases (U ∩ V).eq_empty_or_nonempty with e|⟨i,r⟩
    · simp [sheet,e] at h
    have u : U ∩ V = {i} := Set.Subset.antisymm
      (fun z m => Classical.byContradiction (fun t => j ⟨z,i,t,m,r⟩))
      (Set.singleton_subset_iff.mpr r)
    simp only [sheet,u,Set.image_singleton,convexHull_singleton,Set.mem_singleton_iff] at h k
    exact w (h.trans k.symm)
  rintro ⟨x,y,w,h,k⟩
  exact ⟨p x,p y,fun e => w (g.vertex l a b h.1 k.2 e),
    subset_convexHull ℝ _ (Set.mem_image_of_mem p h),
    subset_convexHull ℝ _ (Set.mem_image_of_mem p k)⟩

#print axioms meet
#print axioms contact

end TriangleTree.SmallTest
