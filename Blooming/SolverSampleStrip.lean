import SolverSampleGap

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open SaddleMount

abbrev Index (n : ℕ) := Fin (2*n)
variable {m : ℕ}

def cell (z : Index m) : Fin m := ⟨z.val / 2,by have := z.isLt; omega⟩

def upper (z : Index m) := decide (z.val % 2 = 1)

def low (k : Fin m) : Index m := ⟨2*k.val,by omega⟩
def high (k : Fin m) : Index m := ⟨2*k.val+1,by omega⟩

theorem low_index (k : Fin m) : cell (low k) = k ∧ upper (low k) = false := by
  simp [low,cell,upper]

theorem high_index (k : Fin m) : cell (high k) = k ∧ upper (high k) = true := by
  constructor
  · apply Fin.ext
    change (2*k.val+1)/2 = k.val
    omega
  · exact decide_eq_true (show (2*k.val+1)%2 = 1 by omega)

theorem unique_index (z : Index m) : z = low (cell z) ∨ z = high (cell z) := by
  simp only [low,high,cell,Fin.ext_iff]
  omega

structure Strip (m : ℕ) where
  station : Fin m → ℕ
  profile : Fin m → Profile
  ordered : StrictMono station

namespace Strip
variable (L : Strip m) {x y z : Index m}

def node (d : Side) (r : ℝ) (i : ℕ) (a : ℝ) (z : Index m) :=
  let p := L.profile (cell z)
  point d r i (L.station (cell z)) a p (atEnd p (upper z))

theorem successive (l : x < y) :
    (cell x = cell y ∧ upper x = false ∧ upper y = true) ∨ cell x < cell y := by
  rw [Fin.lt_def] at l
  simp only [cell,Fin.lt_def,Fin.ext_iff,upper,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem distant (u : x < y) (w : y < z) : L.station (cell x) < L.station (cell z) := by
  apply L.ordered
  rw [Fin.lt_def] at u w
  change x.val/2 < z.val/2
  omega

theorem gap (d : Side) {r : ℝ} (i : ℕ) (a : ℝ) (s : Pair.Small r)
    (ok : ∀ i, Fits (L.profile i)) (l : x < y) :
    r^24/16 ≤ d.Y (L.node d r i a y) - d.Y (L.node d r i a x) := by
  simp only [node,along]
  rcases successive l with ⟨c,f,g⟩|c
  · rw [c,f,g]
    exact width s (ok _) _
  · have b := spaced s (L.ordered c) (ok (cell x)) (ok (cell y)) (upper x) (upper y)
    linarith only [b,tiny s]

theorem along_strict (d : Side) {r : ℝ} (i : ℕ) (a : ℝ) (s : Pair.Small r)
    (ok : ∀ i, Fits (L.profile i)) : StrictMono (fun x => d.Y (L.node d r i a x)) :=
  fun _ _ lt => sub_pos.mp ((div_pos (pow_pos s.pos 24) (by norm_num : (0:ℝ)<16)).trans_le
    (L.gap d i a s ok lt))

theorem apart (d : Side) {r : ℝ} (i : ℕ) (a : ℝ) (s : Pair.Small r)
    (ok : ∀ i, Fits (L.profile i)) (l : x < y) :
    (r^24/16)^2 ≤ SaddleKin.sq (SaddleKin.sub (L.node d r i a y) (L.node d r i a x)) :=
  distance (div_nonneg (pow_nonneg s.pos.le 24) (by norm_num)) (L.gap d i a s ok l)

#print axioms apart
end Strip

end TriangleTree.FanSample
