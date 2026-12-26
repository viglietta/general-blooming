import SolverSampleClipMeet
import SolverBookCrossing

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing
variable {n : ℕ} {I : SingleCut.Instance n} {r δ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {v : Blade I → ℝ} {P Q : V}

open Attach Deck

namespace Bevel
variable {θ : ℝ} {a b : V} (s : Clip.Interval)
    {L R : Set Pt} (h : Spine r a b)

def ends (a b : V) := pins (trim a b s.l) (trim a b s.u)
def cut (L : Set Pt) (a b : V) := ∀ z ∈ L, z ∈ convexHull ℝ (pins a b) → z ∈ ends s a b

variable (lo : 0 < s.l) (hi : s.u < 1)
include h lo hi in
theorem openX {z : Pt} (m : z ∈ convexHull ℝ (ends s a b)) : b.x < z.1 ∧ z.1 < a.x := by
  have p : b.x < a.x := by
    linarith only [h.bx,abs_le.mp h.ax,reach_pos h.pos]
  have q (t : ℝ) (l : 0 < t) (u : t < 1) :
      b.x < (coords (trim a b t)).1 ∧ (coords (trim a b t)).1 < a.x := by
    simp only [trim,SaddleKin.point,coords,SaddleShell.mix3]
    constructor <;> linarith only [mul_pos l (sub_pos.mpr p),
      mul_pos (sub_pos.mpr u) (sub_pos.mpr p)]
  have v : LinearTest (fun x => x.1 - b.x) := by
    intro i j e f g
    simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    linarith only [congrArg (· * b.x) e]
  have w : LinearTest (fun x => a.x-x.1) := by
    intro i j e f g
    simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    linarith only [congrArg (· * a.x) e]
  have k : ∀ y ∈ ends s a b, b.x < y.1 ∧ y.1 < a.x := by
    rintro y (rfl|e)
    · exact q s.l lo (s.lt.trans hi)
    rw [show y = coords (trim a b s.u) from e]
    exact q s.u (lo.trans s.lt) hi
  exact ⟨sub_pos.mp (Clip.positive v (fun y u => sub_pos.mpr (k y u).1) m),
    sub_pos.mp (Clip.positive w (fun y u => sub_pos.mpr (k y u).2) m)⟩

def Mask (L : Set Pt) (a b : V) (r : ℝ) :=
  ∀ z ∈ L, Supported r a b (SaddleKin.point z) (pins a b)

theorem mask {F : Set Pt} (old : ∀ z ∈ convexHull ℝ F, Supported r a b (SaddleKin.point z) F)
    (sub : L ⊆ convexHull ℝ F) : Mask L a b r := by
  intro z k
  have p := old z (sub k)
  have g : F ∩ pins a b ⊆ pins a b ∩ pins a b := fun _ q => ⟨q.2,q.2⟩
  exact ⟨p.level,p.side,fun e => convexHull_mono g (p.labels e)⟩

theorem lift (w : cut s L a b) (u : Mask L a b r) (m : coords P ∈ convexHull ℝ L) :
    Front.depth r P = 0 ∧ projected a b P ≤ 0 ∧
      (projected a b P = 0 → coords P ∈ convexHull ℝ (L ∩ ends s a b)) := by
  have v := constrained (negative (area_test a b)) (s:=L) (t:=ends s a b) (fun z k =>
    ⟨neg_nonneg.mpr (u z k).side, fun e => w z k
      (convexHull_mono Set.inter_subset_left ((u z k).labels (neg_eq_zero.mp e)))⟩) m
  exact ⟨support_plane m (fun z k => (u z k).level),neg_nonneg.mp v.1,
    fun e => v.2 (neg_eq_zero.mpr e)⟩

theorem inside : ends s a b ⊆ convexHull ℝ (pins a b) := by
  have t (x : ℝ) (l : 0 ≤ x) (g : x ≤ 1) : coords (trim a b x) ∈ convexHull ℝ (pins a b) := by
    have y : coords a ∈ convexHull ℝ (pins a b) := subset_convexHull ℝ _ (.inl rfl)
    have z : coords b ∈ convexHull ℝ (pins a b) := subset_convexHull ℝ _ (.inr rfl)
    exact convex_convexHull ℝ _ y z (sub_nonneg.mpr g) l (by ring)
  rintro y (rfl|e)
  · exact t _ s.low (s.lt.le.trans s.high)
  rw [show y = coords (trim a b s.u) from e]
  exact t _ (s.low.trans s.lt.le) s.high

include h in
theorem contact (lo : 0 < θ) (hi : θ ≤ Real.pi)
    (w : cut s L a b) (w' : cut s R a b) (u : Mask L a b r) (u' : Mask R a b r)
    (m : coords P ∈ convexHull ℝ L) (n : coords Q ∈ convexHull ℝ R)
    (eq : (swing a b θ).move P = Q) :
    P = Q ∧ coords P ∈ convexHull ℝ (L ∩ R) := by
  obtain ⟨f,l,_⟩ := lift s w u m
  obtain ⟨g,j,_⟩ := lift s w' u' n
  obtain ⟨x,y⟩ := only_axis h.toBackbone h.start h.stop f g l j lo hi eq
  have p := (lift s w u m).2.2 x
  have q := (lift s w' u' n).2.2 y
  have r := convexHull_min (inside (a:=a) (b:=b) s) (convex_convexHull ℝ _) (convexHull_mono Set.inter_subset_right p)
  rw [pins_fixed h.toBackbone r] at eq
  rw [← eq] at q
  exact ⟨eq,shared p q⟩

#print axioms contact
end Bevel
end TriangleTree.Book.Clear
