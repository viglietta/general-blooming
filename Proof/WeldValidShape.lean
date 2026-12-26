import WeldValidSeam
import GateGeoEdge
noncomputable section
namespace Welded
open SaddleShell FiniteDrawing SaddleShell.DividerMotion SaddleShell.ActualFaces
open ContinuousBlooming.Drawings.Integer
open ContinuousBlooming.Drawings.Integer.Triangles (solid)
open ContinuousBlooming.Drawings.Integer.Gate
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Complexity
open Bridge.Emit (ones)
open FreeNet.Distributed.Twelve.ShellScale.Code (Flag Count)
open FiniteDrawing.Compile.Serial (Computes)
open PairedInteger FiniteDrawing.Compile
variable {X Y : Type} {s : X → Word} {t : Y → Word} {n : X → ℕ}
variable {f : X → File}
variable {i j : ∀ x, Rows (f x)}

open Set
def retained (g : File) (d e : Rows g) : Prop :=
  (common (solid g) d e).card = 2 ∧ hinge (solid g) d e ∧
    ∀ p ∈ solid g d, ∀ q ∈ solid g e, sqDist p.1 q.1 = sqDist p.2 q.2

structure Valid (g : File) : Prop where
  listed : ∀ d, rowOK .general g d
  cells : ∀ d, localCell (solid g) d
  exactJoint : ∀ d e, d ≠ e → CommonFace (polygon (solid g) d) (polygon (solid g) e)
  developed : ∀ d e, d ≠ e → sheet (solid g) true d ∩ sheet (solid g) true e ⊆
    convexHull ℝ (points (solid g) true d ∩ points (solid g) true e)
  welded : ∀ d e, seam g d e → retained g d e
  closed : Sphere (solid g)
  links : Links (solid g)
  net : Net (solid g)

theorem valid_of_legal {f : File} (h : Legal .general f) : Valid f :=
  ⟨h.listed,fun d => ⟨h.faces.planar d,h.faces.three d,h.faces.extreme d,h.faces.rigid d⟩,
    h.faces.exactJoint,h.faces.developed,
    fun i j hj => (h.faces.nonflat i j hj.1 hj.2).elim,
    h.closed,h.links,h.net⟩

theorem Valid.seam_points {g : File} (h : Valid g) {d e : Rows g}
    (a : seam g d e) {p q : Point × Point}
    (u : p ∈ solid g d) (v : q ∈ solid g e) (w : p.1 = q.1) : p = q := by
  have l := (h.welded d e a).2.2 p u q v
  refine Prod.ext w (FiniteDrawing.equal ?_)
  rw [←l,w]
  simp [sqDist]

def pairTest (g : File) (d e : Rows g) :=
  ProperFace (polygon (solid g) d) (polygon (solid g) d ∩ polygon (solid g) e) ∧
  ProperFace (polygon (solid g) e) (polygon (solid g) d ∩ polygon (solid g) e) ∧
  (polygon (solid g) d ∩ polygon (solid g) e ⊆
    convexHull ℝ (points (solid g) false d ∩ points (solid g) false e)) ∧
  (sheet (solid g) true d ∩ sheet (solid g) true e ⊆
    convexHull ℝ (points (solid g) true d ∩ points (solid g) true e)) ∧
  (seam g d e → retained g d e)

theorem flat_pair {g : File} {d e : Rows g}
    (a : localCell (solid g) d) (b : localCell (solid g) e)
    (v : pairTest g d e) (r : retained g d e) :
    CommonFace (polygon (solid g) d) (polygon (solid g) e) := by
  obtain ⟨p,q,n,k⟩ := Finset.card_eq_two.mp r.1
  have cap : points (solid g) false d ∩ points (solid g) false e = {p,q} := by
    rw [←corner_set,←corner_set,←Finset.coe_inter,←show common (solid g) d e =
      corners (solid g) d ∩ corners (solid g) e from rfl,k]
    simp
  have u : p ∈ points (solid g) false d ∩ points (solid g) false e := by rw [cap];simp
  have w : q ∈ points (solid g) false d ∩ points (solid g) false e := by rw [cap];simp
  have p₁ := a.2.2.1 p u.1
  have p₂ := b.2.2.1 p u.2
  have q₁ := a.2.2.1 q w.1
  have q₂ := b.2.2.1 q w.2
  refine ⟨v.1,v.2.1,Or.inr (Or.inr ⟨p,q,n,?_,p₁,q₁,p₂,q₂,
    fun _ t => ⟨no_mid_corner n p₁.1 q₁.1 t,no_mid_corner n p₂.1 q₂.1 t⟩⟩)⟩
  have cov := v.2.2.1
  rw [cap] at cov
  refine Subset.antisymm (cov.trans (convexHull_min ?_ (edge_convex p q))) ?_
  · exact insert_subset (edge_ends p q).1 (singleton_subset_iff.mpr (edge_ends p q).2)
  rintro _ ⟨t,h,rfl⟩
  exact ⟨mix_in (convex_convexHull ℝ _) p₁.1 q₁.1 h,mix_in (convex_convexHull ℝ _) p₂.1 q₂.1 h⟩

theorem pair_iff (g : File)
    (h : ∀ d, localCell (solid g) d) {d e : Rows g}
    (ne : d ≠ e) (v : pairTest g d e) :
    CommonFace (polygon (solid g) d) (polygon (solid g) e) := by
  by_cases r : joint (solid g) d e
  · by_cases pl : PlanarFace (polygon (solid g) d ∪ polygon (solid g) e)
    · exact flat_pair (h d) (h e) v (v.2.2.2.2 ⟨r,pl⟩)
    have fin (i : Rows g) : IsCompact (polygon (solid g) i) :=
      ((solid g i).finite_toSet.image Prod.fst).isCompact_convexHull ℝ
    exact classify (h d).1 (h e).1 (fin d) (fin e) (fun _ => pl) ⟨v.1,v.2.1⟩
  exact one_corner ((small_joint ne).mp r) v.2.2.1
    (fun p l => ⟨(h d).2.2.1 p l.1,(h e).2.2.1 p l.2⟩) v.1 v.2.1

end Welded
end
