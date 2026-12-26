import SolverShellShiftClear
import DividerPoseAffine
import SectionBasis

noncomputable section
namespace SaddleMount.Strip.Positive
open SaddleKin SaddleMount.DividerPose
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

def len (p : V) := Real.sqrt (sq p)
def sep (p q : V) := len (sub p q)

variable {p q u v : V} {a b m : ℝ}

theorem nonneg (p : V) : 0 ≤ len p := Real.sqrt_nonneg _
theorem sep_nonneg (p q : V) : 0 ≤ sep p q := nonneg _
theorem len_sq (p : V) : (len p)^2 = sq p := Real.sq_sqrt (sq_nn p)
theorem sep_sq (p q : V) : (sep p q)^2 = SaddleShell.sqDist (coords p) (coords q) := by
  rw [sep,len_sq]
  simp [SaddleKin.sq,dot,coords,sub,SaddleShell.sqDist,pow_two]

theorem sep_le_iff (hm : 0 ≤ m) :
    sep p q ≤ m ↔ SaddleShell.sqDist (coords p) (coords q) ≤ m^2 := by
  rw [← sep_sq]
  exact (sq_le_sq₀ (sep_nonneg _ _) hm).symm

theorem dot_le (p q : V) : |dot p q| ≤ len p * len q := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (nonneg _) (nonneg _))).mp
  rw [sq_abs,mul_pow,len_sq,len_sq]
  have h := sq_nn (cross p q)
  rw [Frame.cross_length] at h
  linarith only [h]

theorem cross_le (p q : V) : len (cross p q) ≤ len p * len q := by
  apply (sq_le_sq₀ (nonneg _) (mul_nonneg (nonneg _) (nonneg _))).mp
  rw [mul_pow,len_sq,len_sq,len_sq,Frame.cross_length]
  exact sub_le_self _ (sq_nonneg _)

theorem add_le (p q : V) : len (add p q) ≤ len p + len q := by
  apply (sq_le_sq₀ (nonneg _) (add_nonneg (nonneg _) (nonneg _))).mp
  rw [len_sq,add_sq,len_sq,len_sq]
  have h := (le_abs_self (dot p q)).trans (dot_le p q)
  rw [show sq (add p q) = sq p + 2*dot p q + sq q by simp [SaddleKin.sq,add,dot]; ring]
  linarith only [h]

theorem sub_le (p q : V) : len (sub p q) ≤ len p + len q := by
  apply (sq_le_sq₀ (nonneg _) (add_nonneg (nonneg _) (nonneg _))).mp
  rw [len_sq,add_sq,len_sq,len_sq]
  have h := (neg_le_abs (dot p q)).trans (dot_le p q)
  rw [show sq (sub p q) = sq p - 2*dot p q + sq q by simp [SaddleKin.sq,sub,dot]; ring]
  linarith only [h]

theorem sm_len (m : ℝ) (p : V) : len (sm m p) = |m| * len p := by
  apply (sq_eq_sq₀ (nonneg _) (mul_nonneg (abs_nonneg _) (nonneg _))).mp
  rw [len_sq,mul_pow,sq_abs,len_sq]
  simp [SaddleKin.sq,dot,sm]
  ring

theorem unit_len (h : sq p = 1) : len p = 1 := by simp [len,h]
theorem sep_comm (p q : V) : sep p q = sep q p := by
  apply (sq_eq_sq₀ (sep_nonneg _ _) (sep_nonneg _ _)).mp
  rw [sep_sq,sep_sq,SaddleShell.sq_symm]

@[simp] theorem sep_self (p : V) : sep p p = 0 := by simp [sep,len,SaddleKin.sq,dot,sub]

theorem triangle (p q v : V) : sep p v ≤ sep p q + sep q v := by
  refine le_trans (le_of_eq ?_) (add_le (sub p q) (sub q v))
  unfold sep
  congr 1
  ext <;> simp [add,sub]

theorem norm_diff (p q : V) : len p ≤ sep p q + len q := by
  refine le_trans (le_of_eq ?_) (add_le (sub p q) q)
  congr 1
  ext <;> simp [add,sub]

theorem plus (p q u v : V) :
    sep (add p u) (add q v) ≤ sep p q + sep u v := by
  refine le_trans (le_of_eq ?_) (add_le (sub p q) (sub u v))
  unfold sep
  congr 1
  ext <;> simp [add,sub] <;> ring

theorem minus (p q u v : V) :
    sep (sub p u) (sub q v) ≤ sep p q + sep u v := by
  refine le_trans (le_of_eq ?_) (sub_le (sub p q) (sub u v))
  unfold sep
  congr 1
  ext <;> simp [sub] <;> ring

theorem scaled (a b : ℝ) (p q : V) :
    sep (sm a p) (sm b q) ≤ |a| * sep p q + |a-b| * len q := by
  rw [sep,sep,← sm_len,← sm_len]
  refine le_trans (le_of_eq ?_) (add_le _ _)
  congr 1
  ext <;> simp [add,sm,sub] <;> ring

theorem crossed (p q u v : V) :
    sep (cross p u) (cross q v) ≤ len p * sep u v + sep p q * len v := by
  refine le_trans (le_of_eq ?_) ((add_le _ _).trans
    (add_le_add (cross_le p (sub u v)) (cross_le (sub p q) v)))
  unfold sep
  congr 1
  ext <;> simp [add,cross,sub] <;> ring

theorem coord_error (p q : V) : Stability.Near (sep p q) p q := by
  have a := sep_sq p q
  simp only [SaddleShell.sqDist,coords] at a
  have h := sep_nonneg p q
  unfold Stability.Near
  refine ⟨?_,?_,?_⟩ <;> apply (sq_le_sq₀ (abs_nonneg _) h).mp <;> rw [sq_abs,a] <;>
    linarith only [sq_nonneg (p.x-q.x),sq_nonneg (p.y-q.y),sq_nonneg (p.z-q.z)]

theorem len_box (h : Stability.Within m p) : len p ≤ 2*m := by
  apply (sq_le_sq₀ (nonneg _) (mul_nonneg (by norm_num) h.pos)).mp
  have e {x : ℝ} (b : |x| ≤ m) : x^2 ≤ m^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) b _
  rw [len_sq,SaddleKin.sq,dot]
  linarith only [e h.1,e h.2.1,e h.2.2,sq_nonneg m]

end SaddleMount.Strip.Positive
end
