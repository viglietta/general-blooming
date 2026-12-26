import StripAimNorm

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

def reflect (v x : V) := sub x (sm (2*dot v x) v)

theorem twice (h : sq v = 1) (x : V) : reflect v (reflect v x) = x := by
  have e : dot v (reflect v x) = -dot v x := by
    simp only [reflect,sub,sm,dot]
    simp only [SaddleKin.sq,dot] at h
    linear_combination -2*(v.x*x.x+v.y*x.y+v.z*x.z)*h
  rw [reflect,e,reflect]
  ext <;> simp [sub,sm] <;> ring

theorem reflect_len (h : sq v = 1) (x : V) : len (reflect v x) = len x := by
  apply (sq_eq_sq₀ (nonneg _) (nonneg _)).mp
  rw [len_sq,len_sq]
  simp only [reflect,sub,sm,SaddleKin.sq,dot] at h ⊢
  linear_combination 4*(v.x*x.x+v.y*x.y+v.z*x.z)^2*h

theorem reflect_sep (h : sq v = 1) (x y : V) : sep (reflect v x) (reflect v y) = sep x y := by
  rw [sep,sep,show sub (reflect v x) (reflect v y) = reflect v (sub x y) by
    ext <;> simp [reflect,sub,sm,dot] <;> ring,reflect_len h]

def mirror (h : sq v = 1) : Carrier where
  f := let g := fun p => coords (reflect v (Frame.xyz p))
       have c : Continuous g := by simp only [g,coords,reflect,sm,sub,dot,Frame.xyz];fun_prop
       ⟨⟨g,g,fun p => congrArg coords (twice h (Frame.xyz p)),
          fun p => congrArg coords (twice h (Frame.xyz p))⟩,c,c⟩
  isom := by
    intro p q
    rw [← square,← square p q]
    exact congrArg (fun a : ℝ => a^2) (reflect_sep h (Frame.xyz p) (Frame.xyz q))

theorem reflect_error (hv : sq v = 1) (hw : sq w = 1) (x : V) :
    sep (reflect v x) (reflect w x) ≤ 4 * len x * sep v w := by
  have hp := dot_le v x
  rw [unit_len hv,one_mul] at hp
  have hq : |dot v x-dot w x| ≤ sep v w * len x := by
    rw [show dot v x-dot w x = dot (sub v w) x by simp [dot,sub];ring]
    exact dot_le _ _
  have c := scaled (2*dot v x) (2*dot w x) v w
  rw [show 2*dot v x-2*dot w x = 2*(dot v x-dot w x) by ring,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),unit_len hw] at c
  rw [show sep (reflect v x) (reflect w x) =
      sep (sm (2*dot w x) w) (sm (2*dot v x) v) by
        unfold sep
        congr 1
        ext <;> simp [reflect,sub] <;> ring,sep_comm]
  linarith only [c,hq,mul_le_mul_of_nonneg_right hp (sep_nonneg v w)]

theorem along (hv : sq v = 1) (hw : sq w = 1) (p : 0 < len (add v w)) :
    reflect (SaddleKin.normalized (add v w)) (reflect v v) = sm 1 w := by
  have tv : reflect v v = sm (-1) v := by
    change dot v v = 1 at hv
    rw [reflect,hv]
    ext <;> simp [sm,sub] <;> ring
  have a : 2*dot (add v w) (sm (-1) v) = -(len (add v w))^2 := by
    rw [len_sq]
    simp only [SaddleKin.sq,dot,add,sm] at hv hw ⊢
    linear_combination hw - hv
  have b : 2*dot (SaddleKin.normalized (add v w)) (sm (-1) v) = -len (add v w) := by
    have e : 2*dot (add v w) (sm (-1) v) = len (add v w) *
        (2*dot (SaddleKin.normalized (add v w)) (sm (-1) v)) := by
      conv => lhs; arg 2;arg 1;rw [← scaled_normal p]
      simp [dot,sm]
      ring
    apply mul_left_cancel₀ p.ne'
    linarith only [e,a]
  rw [tv,reflect,b]
  have e : sm (-len (add v w)) (SaddleKin.normalized (add v w)) = sm (-1) (add v w) := by
    conv => rhs;arg 2;rw [← scaled_normal p]
    ext <;> simp [sm]
  rw [e]
  ext <;> simp [sub,sm,add] <;> ring

end Align
end FreeNet.Distributed.Twelve.Hinge
end
