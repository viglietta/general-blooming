import SolverBookProjected
import SolverSampleBase

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet.Distributed.Twelve hiding reach
open SaddleKin SaddleMount SaddleMount.DividerPose
open Attach Backbone Real
open scoped Classical
set_option maxHeartbeats 610000
set_option synthInstance.maxSize 512
variable {a b p q : V} {r θ : ℝ}

open FanSample.Deck
open SaddleKin (point)

variable {L R : Set Pt}

def pins (a b : V) : Set Pt := {coords a,coords b}

theorem area_test (a b : V) : LinearTest (fun q => projected a b (SaddleKin.point q)) := by
  intro x y e p q
  simp only [projected,cross,sub,SaddleKin.point,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linarith only [congrArg (· * (a.x*b.y-a.y*b.x)) e]

theorem depth_test (r : ℝ) : LinearTest (fun q => Front.depth r (SaddleKin.point q)) := by
  intro x y e p q
  simp only [Front.depth,Q,SaddleKin.point,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul]
  linarith only [congrArg (· * (1/r^3)) e]

theorem support_plane {z : Pt} (m : z ∈ convexHull ℝ L)
    (s : ∀ x ∈ L, Front.depth r (SaddleKin.point x) = 0) :
    Front.depth r (SaddleKin.point z) = 0 :=
  le_antisymm (neg_nonneg.mp (nonneg (negative (depth_test r)) (fun q h =>
    neg_nonneg.mpr (s q h).le) m)) (nonneg (depth_test r) (fun q h => (s q h).ge) m)

theorem on_axis (m : coords p ∈ convexHull ℝ L)
    (s : ∀ x ∈ L, projected a b (SaddleKin.point x) ≤ 0 ∧
      (projected a b (SaddleKin.point x) = 0 → x ∈ pins a b)) :
    projected a b p ≤ 0 ∧
    (projected a b p = 0 → coords p ∈ convexHull ℝ (L ∩ pins a b)) := by
  have e := constrained (negative (area_test a b)) (s:=L) (t:=pins a b)
    (fun x h => ⟨neg_nonneg.mpr (s x h).1,fun f => (s x h).2 (neg_eq_zero.mp f)⟩) m
  exact ⟨neg_nonneg.mp e.1,fun f => e.2 (neg_eq_zero.mpr f)⟩

theorem pins_fixed (h : Backbone r a b) (m : coords p ∈ convexHull ℝ (pins a b)) (θ : ℝ) :
    (swing a b θ).move p = p := by
  rw [pins,convexHull_pair] at m
  obtain ⟨x,y,_,_,e,m⟩ := m
  have z : coords p = SaddleShell.mix3 (coords a) (coords b) y := by
    rw [← m,show x = 1-y by linarith only [e]]
    rfl
  suffices v : (opened h θ).f (coords p) = coords p from
    congrArg SaddleKin.point v
  rw [z,(opened h θ).affine,opened_apply,opened_apply,(fixed a b θ).1,(fixed a b θ).2]

private theorem both {a b z : Pt} (v : z ∉ ({a,b} : Set Pt))
    (m : z ∈ convexHull ℝ (L ∩ {a,b})) : a ∈ L := by
  by_contra h
  have s : L ∩ {a,b} ⊆ ({b} : Set Pt) := by
    rintro _ ⟨x,e|e⟩
    · exact (h (e ▸ x)).elim
    exact e
  have q := convexHull_mono s m
  rw [convexHull_singleton,Set.mem_singleton_iff] at q
  exact v (.inr q)

theorem shared {z : Pt} (l : z ∈ convexHull ℝ (L ∩ pins a b))
    (u : z ∈ convexHull ℝ (R ∩ pins a b)) :
    z ∈ convexHull ℝ (L ∩ R) := by
  by_cases v : z ∈ pins a b
  · exact subset_convexHull ℝ _ ⟨endpoint v l,endpoint v u⟩
  apply convexHull_mono _ l
  rintro y ⟨p,e|e⟩
  · exact ⟨p,e ▸ both v u⟩
  rw [pins,Set.pair_comm] at v u
  exact ⟨p,(show y = coords b from e) ▸ both v u⟩

#print axioms on_axis
#print axioms shared
#print axioms pins_fixed
end TriangleTree.Book.Clear
