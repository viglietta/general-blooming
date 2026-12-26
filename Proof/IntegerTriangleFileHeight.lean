import IntegerTriangleFrameRational
noncomputable section
namespace TriangleTree.Book.Jacket.Repaired.Transfer
open SaddleShell (Point Placement sqDist)
open Blade.Joint (Corner)
open SaddleMount.ExplicitNormal
open SaddleMount.EffectivePlane (lift)
open Development Development.Reader
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Spine

structure Page where
  a : V
  l : V
  h : V
  n : V

namespace Page

def mass (u : Page) := |vol (u.l-u.h) (u.a-u.h) u.n|
def proj (u : Page) := dot (u.a-u.h) (u.l-u.h)
def base (u : Page) := distSq u.l u.h

structure Reads (u : Page) (f : Face) : Prop where
  height : (u.mass:ℝ)^2 = Spine.size f
  dotp : (u.proj:ℝ) = ip (radial f) (edge f)
  side : (u.base:ℝ) = Spine.sq (edge f)

theorem atPage {u : Page} {f : Face}
    (n : SaddleMount.TrianglePair.Face u.h u.l u.a u.n)
    (x : (distSq u.l u.h:ℝ) = sqDist f.lo f.hi)
    (y : (distSq u.a u.h:ℝ) = sqDist f.apex f.hi)
    (z : (distSq u.a u.l:ℝ) = sqDist f.apex f.lo) :
    u.Reads f := by
  have p : (u.proj:ℝ) = ip (radial f) (edge f) := by
    simp only [proj,distSq,dot,Prod.fst_sub,Prod.snd_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,
      sqDist,ip,radial,edge] at x y z ⊢
    linarith only [x,y,z]
  have h (a b : Point) : sqDist a b = Spine.sq (a-b) := by
    simp only [sqDist,Spine.sq,ip,Prod.fst_sub,Prod.snd_sub,pow_two]
  refine ⟨?_,p,x.trans (h _ _)⟩
  rw [h] at x y
  have d : dot (u.l-u.h) (u.a-u.h) = u.proj := by simp [proj,dot,mul_comm]
  rw [mass,Rat.cast_abs,sq_abs,← Rat.cast_pow,SaddleMount.TrianglePair.Flat.area n,d]
  change ((distSq u.l u.h * distSq u.a u.h - u.proj^2 : ℚ) : ℝ) = _
  rw [Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,p,x,y,size,lagrange,Blade.ip_swap (radial f)]
  rfl

end Page

def a (u v : Page) := -v.mass / u.mass
def b (u v : Page) := (v.proj - a u v * u.proj) / u.base
def weights (u v : Page) : Weights := ⟨(a u v:ℝ),(b u v:ℝ)⟩

variable {f g : Face} {u v : Page}

theorem area_ratio (x : u.Reads f) (y : v.Reads g) (p : 0 < size f)
    {r : ℝ} (neg : r * size f < 0) (e : r^2 * size f = size g) :
    r = (a u v:ℝ) := by
  have n : r < 0 := neg_of_mul_neg_left neg p.le
  have w : 0 < (u.mass:ℝ) := by
    have j : 0 ≤ (u.mass:ℝ) := by unfold Page.mass; positivity
    have l := x.height
    exact j.lt_of_ne (fun z => by rw [← z] at l; nlinarith)
  rw [a,Rat.cast_div,Rat.cast_neg,eq_div_iff w.ne']
  have e' : (r*(u.mass:ℝ))^2 = (v.mass:ℝ)^2 := by rw [mul_pow,x.height,e,y.height]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e' with h|h
  · have k : 0 ≤ (v.mass:ℝ) := by unfold Page.mass; positivity
    exact (not_lt_of_ge (k.trans_eq h.symm) (mul_neg_of_neg_of_pos n w)).elim
  exact h

theorem corner_formula (j : Development.Joint f g) (x : u.Reads f) (y : v.Reads g) :
    j.result.apex = f.atPoint (weights u v) := by
  have p : turn (edge f) (radial f) (j.result.apex - f.hi) = 0 := by
    have e := j.opened.1
    simpa only [opening,radial,j.shared.2] using e
  obtain ⟨⟨r,s⟩,e⟩ := Blade.Joint.in_plane j.first p
  have l : radial j.result = r • radial f + s • edge f := by
    rw [radial,j.shared.2,e,bary]
  have k : edge j.result = edge f := by rw [edge,edge,j.shared.1,j.shared.2]
  have z : r * size f < 0 := by
    have w := j.opened.2
    rw [Spine.aligned,l,side_weight] at w
    exact w
  have q : r^2 * size f = size g := by
    have w := (Blade.Joint.same_lengths (P:=j.placement) (a:=j.result) (b:=g) rfl).size_eq
    rw [size,k,l,add_comm,area_axis] at w
    exact w
  have ra := area_ratio x y j.first z q
  have s₀ : ip (radial j.result) (edge j.result) = ip (radial g) (edge g) :=
    j.placement.polarized g.apex g.lo g.hi
  rw [l,k,Blade.ip_sum,Blade.ip_scale,Blade.ip_scale,ra] at s₀
  have sb : s = (b u v:ℝ) := by
    rw [b,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,x.dotp,y.dotp,x.side,
      eq_div_iff (Spine.edge_pos j.first).ne']
    unfold Spine.sq
    linarith only [s₀]
  rw [e,ra,sb]
  rfl

end TriangleTree.Book.Jacket.Repaired.Transfer
end


