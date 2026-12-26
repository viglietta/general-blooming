import SolverBookReaderLink

noncomputable section
namespace TriangleTree.Book.BridgeMotion
open SaddleShell Set Real
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512
variable {S t x d p u : ℝ}

open Blade.Joint (ContinuousAtPoints Corner)
open Development Development.Reader
open Growth (Patch)
open Deform (Gap Slow)
variable {ι α : Type} [Fintype α] {P : Patch ι α}
    {D : Diagram P} {p q : α → Point} {f g : ι → Face}
    {Q : ι → ℝ → Placement} {A F B δ c M v : ℝ}

open Blade.Joint.Error (Close)

def stretch : Clock (0:ℝ) 4 where
  value y := max 0 (min 1 (y-1))
  cont := by fun_prop
  lo _ := le_max_left _ _
  hi _ := max_le zero_le_one (min_le_left _ _)
  first := by norm_num
  last := by norm_num

theorem early (m : u ≤ 1) : stretch.value u = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr m))

theorem path_limit [Fintype ι] (T : Growth.Rooted ι) (i : ι) :
    (descend T i).length ≤ Fintype.card ι := by
  have l := Fintype.card_le_of_injective (climb T i).get
    (List.nodup_iff_injective_get.mp (Address.ranks T i).1)
  simpa only [Fintype.card_fin,descend,List.length_reverse] using l

theorem limit {n m : ℕ} (r : 0 < A) (j : 0 < F) (e : 0 ≤ B)
    (y : 0 ≤ δ) (h : n ≤ m) :
    Tolerance.cost A F B δ n ≤ Tolerance.cost A F B δ m := by
  have k : (n:ℝ) ≤ m := by exact_mod_cast h
  have a : 0 ≤ axisFee A δ := by unfold axisFee; positivity
  have b : 0 ≤ angleFee A F B δ := by unfold angleFee normalFee; positivity
  unfold Tolerance.cost price
  gcongr

variable [Fintype ι]

structure Budget (P : Patch ι α) (p q : α → Point) (f : ι → Face)
    (A F B δ d : ℝ) : Prop where
  edge : 0 < A
  area : 0 < F
  small : 2*δ ≤ B
  bounded : ∀ x, Close (p x) B
  nearby : ∀ x, dist (q x) (p x) ≤ δ
  size : ∀ i, F ≤ radius (normal (f i))
  between : ∀ i c d, c ≠ d → A ≤ radius (Corner.get c (f i) - Corner.get d (f i))
  angles : angleFee A F B δ < 1
  shifts : Tolerance.cost A F B δ (Fintype.card ι) ≤ d/48

namespace Budget
variable (Z : Budget P p q f A F B δ d)

include Z in
omit [Fintype α] in
theorem tight (a : Rows D p f) (b : Rows D q g) :
    Tolerance a.linkage b.linkage A F B δ :=
  a.tolerance b Z.nearby Z.edge Z.area Z.small Z.bounded Z.size Z.between

include Z in
omit [Fintype α] in
theorem reaches (i : ι) :
    Tolerance.cost A F B δ (descend P.toRooted i).length ≤ (d/6)/8 :=
  (limit Z.edge Z.area (Z.bounded (P.tip i)).nonneg
    (dist_nonneg.trans (Z.nearby (P.tip i))) (path_limit _ _)).trans
    (Z.shifts.trans_eq (by ring))

structure Robust (P : Patch ι α) (p q : α → Point) (A F B δ M c v : ℝ) : Prop where
  lo : 0 ≤ v
  hi : v ≤ 1
  frame : Slow (range P.corners) p q v
  survives : 0 < (1-v)*c - 2*v*M - 2*speedFee A F B δ M

#print axioms tight
#print axioms reaches
end Budget
end TriangleTree.Book.BridgeMotion
