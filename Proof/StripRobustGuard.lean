import StripRobustCross
import DividerObstruction

noncomputable section
namespace FreeNet.Distributed.Twelve.Pose
open SaddleMount.DividerPose
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  {Z : Scheme I} {S : Scale I r D} {P : Pose I}

def Buffered (P : Pose I) (B : Board Z r) : Prop :=
  ∀ l k, k ∈ Z.P.totalL l → l ∈ Z.P.totalR k →
    (fstBand (entry I l k)).Contains (P.s l) →
    (sndBand (entry I l k)).Contains (P.t k) →
    ∃ a : Scene.Patch (P.scene B l k), ¬ a.Hit (B.shift l k)

namespace Buffered

theorem guard {B : Board Z r} (h : P.Buffered B) (l k)
    {T : ℕ → ℝ} (u : (P.scene B l k).Ready D T) (test : Z.P.guard l k) :
    ∃ a : Scene.Patch (P.scene B l k), ¬ a.Hit (B.wall l k / 40) := by
  have v : entry I l k = none := Z.P.unused test
  have p := h l k (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,test⟩))
    (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,test⟩))
    (by rw [v]; exact abs_le.mp u.left.signal)
    (by rw [v]; exact abs_le.mp u.right.signal)
  rwa [Board.shift,ite_eq_left test] at p

theorem contactL (h : P.Prepared Z S) (i : Fin (groups I))
    (wall : |(P.L (2*i.val)).sn| = levels r D (2*i.val)) :
    ¬ P.Buffered (Z.board S) := by
  intro safe
  obtain ⟨c,lever⟩ : ∃ c, (P.L (2*i.val)).sn*P.armL Z S i c ≤
      -(49/100)*levels r D (2*i.val) := by
    rcases le_total 0 (P.L (2*i.val)).sn with hs|hs
    · refine ⟨true,?_⟩
      rw [abs_of_nonneg hs] at wall
      rw [← wall,mul_comm (-(49/100):ℝ)]
      exact mul_le_mul_of_nonneg_left (h.left i).2 hs
    · refine ⟨false,?_⟩
      rw [abs_of_nonpos hs] at wall
      linarith only [mul_le_mul_of_nonpos_left (h.left i).1 hs,wall]
  let l := Z.P.left (i,c)
  let k := Z.P.right (i.castSucc,c)
  let C := P.scene (Z.board S) l k
  have m : C.m = 2*i.val+1 := by simp only [C,scene,l,Z.D.left_phase]
  have n : C.n = 2*i.val := by simp only [C,scene,k,Z.D.right_phase,Fin.val_castSucc]
  have b : (Z.board S).wall l k = levels r D (2*i.val) := by
    simp only [Scheme.board,l,k,Z.in_level]
  have test : Z.P.guard l k := ⟨i,c,rfl,.inl rfl⟩
  obtain ⟨a,q⟩ := safe.guard l k (h.ready l k) test
  rw [b] at q
  apply q
  have w := a.left_wall (h.ready l k) (m.trans (congrArg (·+1) n.symm)) (floor S _)
  rw [show (P.scene (Z.board S) l k).n = _ from n] at w
  apply w
  simp only [Scheme.board,l,k,armL,armR] at lever ⊢
  exact lever

theorem contactR (h : P.Prepared Z S) (i : Fin (groups I))
    (wall : |(P.R (2*i.val+1)).sn| = levels r D (2*i.val+1)) :
    ¬ P.Buffered (Z.board S) := by
  intro safe
  obtain ⟨c,lever⟩ : ∃ c, (P.R (2*i.val+1)).sn*P.armR Z S i c ≥
      (49/100)*levels r D (2*i.val+1) := by
    rcases le_total 0 (P.R (2*i.val+1)).sn with hs|hs
    · refine ⟨true,?_⟩
      rw [abs_of_nonneg hs] at wall
      rw [← wall,mul_comm (49/100:ℝ)]
      exact mul_le_mul_of_nonneg_left (h.right i).2 hs
    · refine ⟨false,?_⟩
      rw [abs_of_nonpos hs] at wall
      linarith only [mul_le_mul_of_nonpos_left (h.right i).1 hs,wall]
  let l := Z.P.left (i,c)
  let k := Z.P.right (i.succ,c)
  let C := P.scene (Z.board S) l k
  have m : C.m = 2*i.val+1 := by simp only [C,scene,l,Z.D.left_phase]
  have n : C.n = 2*i.val+1+1 := by
    simp only [C,scene,k,Z.D.right_phase,Fin.val_succ]
    omega
  have b : (Z.board S).wall l k = levels r D (2*i.val+1) := by
    simp only [Scheme.board,l,k,Z.out_level]
  have test : Z.P.guard l k := ⟨i,c,rfl,.inr rfl⟩
  obtain ⟨a,q⟩ := safe.guard l k (h.ready l k) test
  rw [b] at q
  apply q
  have w := a.right_wall (h.ready l k) (n.trans (congrArg (·+1) m.symm)) (floor S _)
  rw [show (P.scene (Z.board S) l k).m = _ from m] at w
  apply w
  simp only [Scheme.board,l,k,armL,armR] at lever ⊢
  exact lever


end Buffered
#print axioms Buffered.contactL
#print axioms Buffered.contactR
end FreeNet.Distributed.Twelve.Pose
end
