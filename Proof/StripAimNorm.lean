import StripGraphNegative

noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge
open SaddleKin SaddleMount SaddleMount.DividerPose DividerTree DividerSpine
open SaddleShell
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {U : Type} [TopologicalSpace U]

namespace Align
open Travel SaddleMount.Strip.Positive
variable {p q v w : V} {ε M : ℝ}

theorem normalizes (h : 0 < len v) : sq (SaddleKin.normalized v) = 1 :=
  norm_unit (by rw [← len_sq];positivity)

theorem scaled_normal (h : 0 < len v) : sm (len v) (SaddleKin.normalized v) = v :=
  (norm_times (by rw [← len_sq];positivity)).symm

theorem sep_scale (k : ℝ) (a b : V) : sep (sm k a) (sm k b) = |k| * sep a b := by
  unfold sep
  rw [← sm_len]
  congr 1
  ext <;> simp [sub,sm] <;> ring

theorem sep_own (k j : ℝ) (a : V) : sep (sm k a) (sm j a) = |k-j| *len a := by
  rw [← sm_len]
  unfold sep
  congr 1
  ext <;> simp [sub,sm] <;> ring

theorem variation (a b : V) : |len a-len b| ≤ sep a b := by
  rw [abs_le]
  constructor <;> linarith only [norm_diff a b,norm_diff b a,sep_comm a b]

theorem normalize_bound (a : 0 < len v) (b : 0 < len w) :
    len v * sep (SaddleKin.normalized v) (SaddleKin.normalized w) ≤ 2 * sep v w := by
  rw [← abs_of_pos a,← sep_scale,scaled_normal a]
  apply (triangle _ w _).trans
  have e := sep_own (len w) (len v) (SaddleKin.normalized w)
  rw [scaled_normal b,unit_len (normalizes b),mul_one,abs_sub_comm] at e
  linarith only [variation v w,e]

theorem halfway (hv : sq v = 1) (hw : sq w = 1) (h : sep v w ≤ 1) :
    0 < len (add v w) ∧ sep (SaddleKin.normalized (add v w)) v ≤ sep v w := by
  have eq : sep (sm 2 v) (add v w) = sep v w := by
    unfold sep
    congr 1
    ext <;> simp [sm,sub,add] <;> ring
  have a : len (sm 2 v) = 2 := by norm_num [sm_len,unit_len hv]
  have b : 0 < len (add v w) := by
    linarith only [a,eq,h,norm_diff (sm 2 v) (add v w)]
  have p : 0 < len (sm 2 v) := by linarith
  have c : SaddleKin.normalized (sm 2 v) = v := by
    have e := scaled_normal p
    rw [a] at e
    generalize SaddleKin.normalized (sm 2 v) = z at *
    have e' := V.ext_iff.mp e
    simp only [sm] at e'
    ext <;> linarith
  have n := normalize_bound p b
  rw [c,a,eq,sep_comm v (SaddleKin.normalized _)] at n
  exact ⟨b,by linarith⟩

end Align
end FreeNet.Distributed.Twelve.Hinge
end
