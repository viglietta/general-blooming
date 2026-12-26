import SolverSampleShellStand

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 340000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}

open Growth Growth.Cover Output Set
open TriangleTree.Blade.Joint (Corner)
open FanSample.Deck (vertices)
set_option synthInstance.maxHeartbeats 100000

open TriangleTree.Blade.Joint.Error (Close)
open Quilt (hull)

namespace Gauge
variable {R g u : ℝ} {P Q X Y : Point}
variable (h : μ ∈ Ioo (0:ℝ) (1/100)) (r : 0 < R) (q : 0 < g) (z : u ∈ Icc (0:ℝ) 1)

include h r q z

theorem short : rate μ R g * u ≤ g/2 := by
  have l := (mul_le_of_le_one_right (positive h r q).le z.2).trans
    (mul_le_mul (tiny h R) (arm_le r q).2 (radius_pos r q).le (by norm_num))
  exact l.trans_eq (by ring)

theorem anchored (a : dist P X ≤ 4*R*arm R g)
    (b : dist Q Y ≤ 4*R*arm R g) (l : g ≤ dist X Y) :
    rate μ R g * u ≤ dist P Q := by
  have e := arm_eq r q
  have m : arm R g ≤ dist P Q := by
    rw [dist_comm P X] at a
    linarith only [e,a,b,l,dist_triangle X P Y,dist_triangle P Q Y,
      mul_pos q (radius_pos r q)]
  have h' : force μ R ≤ 1 := by linarith only [tiny h R]
  exact (mul_le_of_le_one_right (positive h r q).le z.2).trans
    ((mul_le_of_le_one_left (radius_pos r q).le h').trans m)

end Gauge

namespace Template
open Casing
variable (M : Template I) (f : M.Fits μ) (d : M.Room μ)
    {R g u : ℝ} {s t : Set (Cut I)} {i j : Skin I} {P Q : Point}
    (r : 0 < R) (q : 0 < g)
    (b : (M.wrap f).extent R) (z : u ∈ Icc (0:ℝ) 1)

include d r q b z

theorem small_arm (a : s ⊆ (net I).corners i) (p : P ∈ hull (M.parked f) s)
    (l : (M.station f i).leverage P < Gauge.arm R g) :
    ∃ y ∈ hull (M.parked f) {x ∈ s | Casing.index x = 0},
      dist ((M.travel f i u).f P) y ≤ 4*R*Gauge.arm R g := by
  have k (x) (h : x ∈ s) : (M.station f i).leverage (M.parked f x) = Casing.index x :=
    M.latch f d (a h)
  obtain ⟨y,m,h⟩ := Gauge.near (p:=M.parked f) (U:=M.station f i) r (fun x _ => b (sew I x))
    (fun _ c => M.carries_vertex f d (a c)) (fun x c => by
      rw [k x c]
      cases x <;> simp [Casing.index]) p (l.trans_le (Gauge.arm_le r q).1) z
  have sub : {x ∈ s | (M.station f i).leverage (M.parked f x) = 0} ⊆
      {x ∈ s | Casing.index x = 0} :=
    fun x c => ⟨c.1,(k x c.1).symm.trans c.2⟩
  exact ⟨y,convexHull_mono (image_mono sub) m,
    h.trans (mul_le_mul_of_nonneg_left l.le (by positivity))⟩

omit r q in
theorem long_arm (w : Gauge.Strong (M.station f i) (M.station f j))
    (p : (M.station f i).carries P) (t : (M.station f j).carries Q)
    (l : Gauge.arm R g ≤ (M.station f i).leverage P) :
    Gauge.rate μ R g*u ≤ dist ((M.travel f i u).f P) ((M.travel f j u).f Q) := by
  have x := Casing.sized (M.closure f (M.apart f d)) b (Bay.ofFace i)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l
    (Gauge.force_pos f.L.small R).le) z.1).trans (Station.measured w x p t z)

#print axioms small_arm
#print axioms long_arm
end Template
end TriangleTree.Book.Jacket
