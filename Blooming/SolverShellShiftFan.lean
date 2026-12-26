import DividerSpineOriginal
import PolygonBoundarySides

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Local
open SaddlePolygon SaddlePolygon.Boundary SaddlePolygon.Ortho
open SaddleShell (mix3)
open Set
open scoped Classical
set_option maxHeartbeats 500000

private def rays (a : Point) (K : Set Point) :=
  {p | ∃ x ∈ K, p ∈ _root_.segment ℝ a x}

private theorem rays_convex (a : Point) {K : Set Point} (cv : Convex ℝ K) :
    Convex ℝ (rays a K) := by
  rintro _ ⟨x,hx,u,v,hu,hv,e,rfl⟩ _ ⟨y,hy,r,s,hr,hs,f,rfl⟩ g h hg hh t
  obtain ⟨z,hz,eq⟩ := cv.exists_mem_add_smul_eq hx hy (mul_nonneg hg hv) (mul_nonneg hh hs)
  refine ⟨z,hz,g*u+h*r,g*v+h*s,by positivity,by positivity,?_,?_⟩
  · linarith only [t,congrArg (g * ·) e,congrArg (h * ·) f]
  rw [eq]
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem interpolate {a b c z : Point} (h : z ∈ convexHull ℝ ({a,b,c} : Set Point)) :
    ∃ u ∈ Icc (0:ℝ) 1, ∃ v ∈ Icc (0:ℝ) 1, Ortho.mix a (Ortho.mix b c v) u = z := by
  have sub : ({a,b,c} : Set Point) ⊆ rays a (_root_.segment ℝ b c) := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨⟨b,left_mem_segment _ _ _,left_mem_segment _ _ _⟩,
      ⟨b,left_mem_segment _ _ _,right_mem_segment _ _ _⟩,
      ⟨c,right_mem_segment _ _ _,right_mem_segment _ _ _⟩⟩
  have e := convexHull_min sub (rays_convex a (convex_segment b c)) h
  obtain ⟨x,⟨v',v,hv',hv,ev,rfl⟩,u',u,hu',hu,eu,rfl⟩ := e
  refine ⟨u,⟨hu,by linarith only [hu',eu]⟩,v,⟨hv,by linarith only [hv',ev]⟩,?_⟩
  rw [show u' = 1-u by linarith only [eu],show v' = 1-v by linarith only [ev]]
  rfl

theorem fan {K : Set Point} (A : Outline K) {z : Point} (hz : z ∈ K) :
    ∃ a b c : A.Vertex, ∃ u ∈ Icc (0:ℝ) 1, ∃ v ∈ Icc (0:ℝ) 1,
      Ortho.mix a.val (Ortho.mix b.val c.val v) u = z := by
  obtain ⟨i⟩ := A.inhabited
  obtain ⟨j,_,_,_,h⟩ := A.fan i (A.support hz)
  exact ⟨i,j,A.next j,interpolate h⟩

theorem in_fan {K : Set Point} (A : Outline K) (a b c : A.Vertex) {u v : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    Ortho.mix a.val (Ortho.mix b.val c.val v) u ∈ K := by
  have cv : Convex ℝ K := A.hull ▸ convex_convexHull ℝ (A.verts : Set Point)
  have w : Ortho.mix b.val c.val v ∈ K :=
    cv (A.mem b) (A.mem c) (sub_nonneg.mpr hv.2) hv.1 (sub_add_cancel 1 v)
  exact cv (A.mem a) w (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)

theorem world_fan (A : DividerSpine.Sheet) (a b c : Point) (u v : ℝ) :
    A.world (Ortho.mix a (Ortho.mix b c v) u) =
      mix3 (A.world a) (mix3 (A.world b) (A.world c) v) u := by
  rw [A.world_mix,A.world_mix]

#print axioms fan
#print axioms in_fan
end FreeNet.Distributed.Twelve.ShellScale.Local
