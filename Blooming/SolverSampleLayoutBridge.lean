import SolverSampleLayoutLine

noncomputable section
namespace TriangleTree.Book.Clear.Order
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount Crossing FanSample Deck Attach Balance.Zigzag
open scoped Classical
set_option maxHeartbeats 440000
set_option synthInstance.maxSize 512

namespace Layout
variable {n : ℕ} {d : Side}
variable {p q a b c : V} {x y z : ℝ} {i j k : ℕ} {v : ℕ → V}
open SaddleShell (mix3)

open SaddleKin (sm add)

def combine (o a b : V) (x z : ℝ) :=
  add (add (sm x o) (sm (1-x-z) a)) (sm z b)

def bridge (o a b : V) (g : ℝ) (f : Bool) :=
  if f then combine o a b (1/8) (3*g/8) else combine o a b (1/4) (g/4)

theorem sample (d : Side) (p q o a b : V) (x z : ℝ) :
    det d p q (combine o a b x z) =
      x * det d p q o + (1-x-z) * det d p q a + z * det d p q b := by
  cases d <;> simp only [combine,sm,add,det,Side.base,projected,SaddleKin.cross,SaddleKin.sub] <;>
    ring

theorem minor (d : Side) (p o a b : V) (g : ℝ) :
    det d p (bridge o a b g false) (bridge o a b g true) =
      (2-g)/16 * det d p o a + (g/16) * det d p o b + (g/16) * det d p a b := by
  change det d p (combine o a b (1/4) (g/4)) (combine o a b (1/8) (3*g/8)) = _
  cases d <;> simp only [combine,sm,add,
    det,Side.base,projected,SaddleKin.cross,SaddleKin.sub] <;> ring

theorem three_terms {x y z u v w : ℝ} (a : 0 < x) (b : 0 < y) (c : 0 < z)
    (p : u ≤ 0) (q : v ≤ 0) (r : w ≤ 0) (f : u < 0 ∨ v < 0 ∨ w < 0) :
    x*u + y*v + z*w < 0 := by
  have i := mul_nonpos_of_nonneg_of_nonpos a.le p
  have j := mul_nonpos_of_nonneg_of_nonpos b.le q
  have k := mul_nonpos_of_nonneg_of_nonpos c.le r
  rcases f with h|h|h
  · exact add_neg_of_neg_of_nonpos (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg a h) j) k
  · exact add_neg_of_neg_of_nonpos (add_neg_of_nonpos_of_neg i (mul_neg_of_pos_of_neg b h)) k
  exact add_neg_of_nonpos_of_neg (add_nonpos i j) (mul_neg_of_pos_of_neg c h)

theorem one_bridge {o : V} {g : ℝ} (f : Bool) (l : 0 < g) (u : g < 1)
    (x : det d p q o ≤ 0) (y : det d p q a ≤ 0) (z : det d p q b ≤ 0)
    (w : det d p q o < 0 ∨ det d p q a < 0 ∨ det d p q b < 0) :
    det d p q (bridge o a b g f) < 0 := by
  unfold bridge
  split <;> rw [sample] <;> exact three_terms (by norm_num) (by linarith) (by linarith) x y z w

theorem two_bridge {o : V} {g : ℝ} (l : 0 < g) (u : g < 1)
    (x : det d p o a ≤ 0) (y : det d p o b ≤ 0) (z : det d p a b ≤ 0)
    (w : det d p o a < 0 ∨ det d p o b < 0 ∨ det d p a b < 0) :
    det d p (bridge o a b g false) (bridge o a b g true) < 0 := by
  rw [minor]
  exact three_terms (by linarith) (by linarith) (by linarith) x y z w

#print axioms one_bridge
#print axioms two_bridge
end Layout
end TriangleTree.Book.Clear.Order
