import AxisChart
import IntegerTrianglePosition

noncomputable section
namespace TriangleTree.Book.Attach.AxisChart
open SaddleKin FreeNet Backbone
open FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleShell (Point sqDist)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
variable {r : ℝ} {a b : V} (h : Data r a b)

theorem injective : Function.Injective (forward h) :=
  Function.LeftInverse.injective (back_read h)

theorem yaxis (x : ℝ) :
    backward h (x,0,0) = coords (trim a b (x/span a b)) := by
  apply injective h
  rw [read_back,edge,div_mul_cancel₀ _ h.segment.positive.ne']

def apex (x y : ℝ) := point (backward h (x,y,0))

theorem planar (x y : ℝ) : Front.depth r (apex h x y) = 0 := by
  have g := tip_plane h (apex h x y)
  change (forward h (backward h (x,y,0))).2.2 = _ at g
  rw [read_back] at g
  exact (mul_eq_zero.mp g.symm).resolve_left (one_div_ne_zero (Real.sqrt_pos.mpr (q_pos _)).ne')

theorem sign (x : ℝ) {y : ℝ} (pos : 0 < y) : projected a b (apex h x y) < 0 := by
  apply (tip_side h (planar h x y)).mp
  change 0 < (forward h (backward h (x,y,0))).2.1
  rw [read_back]
  exact pos

theorem apex_turn (x y θ : ℝ) :
    backward h (x,Real.cos θ*y,Real.sin θ*y) =
      coords (turnAt (direction a b) (Clear.spin θ) a (apex h x y)) := by
  apply injective h
  rw [read_back,unturn]
  have v : forward h (coords (apex h x y)) = (x,y,0) := read_back h _
  rw [v]
  simp

def pair (x u : ℝ) {y w : ℝ} (p : 0 < y) (q : 0 < w) : Crossing.HubPair r a b :=
  ⟨apex h x y,apex h u w,planar h x y,planar h u w,sign h x p,sign h u q⟩

theorem coords_tip {p : V} (d : Front.depth r p = 0) (s : projected a b p < 0) :
    ∃ x y : ℝ, 0 < y ∧ forward h (coords p) = (x,y,0) := by
  refine ⟨(forward h (coords p)).1,_,(tip_side h d).mpr s,?_⟩
  exact Prod.ext rfl (Prod.ext rfl ((tip_plane h p).trans (by rw [d,mul_zero])))

theorem read_swing {p : V} (d : Front.depth r p = 0) (s : projected a b p < 0) (θ : ℝ) :
    ∃ x y : ℝ, 0 < y ∧ forward h (coords (turnAt (direction a b) (Clear.spin θ) a p)) =
      (x,Real.cos θ*y,Real.sin θ*y) := by
  obtain ⟨x,y,pos,e⟩ := coords_tip h d s
  refine ⟨x,y,pos,?_⟩
  rw [unturn,e]
  simp

open Comparisons Comparisons.Wing
variable {k : ℕ} (I : SingleCut.Instance k)
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))

theorem supports : Data r (footL I S) (footR I T) :=
  ⟨binding I S T,vertex_on _ _ _ _,vertex_on _ _ _ _⟩

open Clear (ambient)
open Crossing (transport)

theorem placePair (l u x y v w θ : ℝ) (yp : 0 < y) (wp : 0 < w)
    (z : Blade I → ℝ) :
    let j := supports I S T
    let P := pair j x v yp wp
    let a := l/span (footL I S) (footR I T)
    let b := u/span (footL I S) (footR I T)
    let g := backward j
    transport (ambient S T z θ (.inl none)) (P.left a b) =
      ⟨g (x,Real.cos θ*y,Real.sin θ*y),g (l,0,0),g (u,0,0)⟩ ∧
    transport (ambient S T z θ (.inr none)) (P.right a b) =
      ⟨g (v,w,0),g (l,0,0),g (u,0,0)⟩ := by
  intro j P a b g
  unfold g
  rw [apex_turn,yaxis,yaxis]
  change (⟨(ambient S T z θ (.inl none)).f (coords P.first),(ambient S T z θ (.inl none)).f (coords (rim I S T a)),
    (ambient S T z θ (.inl none)).f (coords (rim I S T b))⟩ : TriangleTree.Face) = _ ∧ _
  have same (i : ℝ) : (ambient S T z θ (.inl none)).f (coords (rim I S T i)) =
      (ambient S T z θ (.inr none)).f (coords (rim I S T i)) := Clear.spine_hinge S T z θ i
  rw [same a,same b]
  exact ⟨rfl,rfl⟩

#print axioms placePair
#print axioms read_swing
end TriangleTree.Book.Attach.AxisChart
end
