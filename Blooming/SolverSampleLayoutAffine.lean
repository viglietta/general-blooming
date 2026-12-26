import SolverSampleLayout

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

theorem dup (d : Side) (p q : V) : det d p p q = 0 := by
  cases d <;> simp [det,Side.base,projected,SaddleKin.cross,SaddleKin.sub]

theorem dup' (d : Side) (p q : V) : det d p q q = 0 := by
  rw [cycle,cycle,dup]

theorem end0 (a b : V) : trim a b 0 = a := by
  ext <;> simp [trim,SaddleKin.point,coords,mix3]

theorem reverse (a b : V) (x : ℝ) : trim b a (1-x) = trim a b x := by
  ext <;> simp only [trim,SaddleKin.point,coords,mix3] <;> ring

theorem affine (d : Side) (p q a b : V) (x : ℝ) :
    det d p q (trim a b x) = (1-x)*det d p q a + x*det d p q b := by
  cases d <;> simp only [trim,SaddleKin.point,coords,mix3,det,Side.base,
    projected,SaddleKin.cross,SaddleKin.sub] <;> ring

theorem affineA (d : Side) (p q a b : V) (x : ℝ) :
    det d (trim a b x) p q = (1-x)*det d a p q + x*det d b p q := by
  simpa only [cycle d p q] using affine d p q a b x

theorem affineB (d : Side) (p q a b : V) (x : ℝ) :
    det d p (trim a b x) q = (1-x)*det d p a q + x*det d p b q := by
  rw [cycle,cycle d p a,cycle d p b,affine]

theorem pair (d : Side) (a b c : V) (x y : ℝ) :
    det d (trim a b x) (trim a b y) c = (y-x)*det d a b c := by
  cases d <;> simp only [trim,SaddleKin.point,coords,mix3,det,Side.base,
    projected,SaddleKin.cross,SaddleKin.sub] <;> ring

theorem weak (l : 0 ≤ x) (u : x ≤ 1) (a : y ≤ 0) (b : z ≤ 0) :
    (1-x)*y + x*z ≤ 0 :=
  add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr u) a)
    (mul_nonpos_of_nonneg_of_nonpos l b)

theorem strong (l : 0 ≤ x) (u : x < 1) (a : y < 0) (b : z ≤ 0) :
    (1-x)*y + x*z < 0 :=
  add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr u) a)
    (mul_nonpos_of_nonneg_of_nonpos l b)

theorem strong' (l : 0 < x) (u : x ≤ 1) (a : y ≤ 0) (b : z < 0) :
    (1-x)*y + x*z < 0 :=
  add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr u) a)
    (mul_neg_of_pos_of_neg l b)

structure Original (d : Side) (n : ℕ) (v : ℕ → V) : Prop where
  pos : 0 < n
  edge : ∀ {i j k}, i < j → j < k → k ≤ n+1 → det d (v i) (v j) (v k) < 0
  wrap : v (n+2) = v 0

theorem Original.closed (h : Original d n v) (l : i ≤ j) (m : j ≤ k) (g : k ≤ n+2) :
    det d (v i) (v j) (v k) ≤ 0 := by
  rcases l.eq_or_lt with rfl|l
  · exact (dup _ _ _).le
  rcases m.eq_or_lt with rfl|m
  · exact (dup' _ _ _).le
  rcases g.eq_or_lt with rfl|g
  · rw [h.wrap,cycle]
    rcases (Nat.zero_le i).eq_or_lt with w|w
    · rw [← w,dup]
    exact (h.edge w l (by omega)).le
  exact (h.edge l m (by omega)).le

#print axioms Original.closed
end Layout
end TriangleTree.Book.Clear.Order
