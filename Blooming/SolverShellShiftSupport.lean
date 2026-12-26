import SolverShellShiftMotion
import SolverShellShiftLaunch

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale
open SaddleKin SaddleMount.DividerPose SaddleMount.DividerPose.Stability
open Real Set
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {k : ℕ} {D σ M : ℝ}
    {Z : Scheme I} {S : Scale I (front (bound I)) D}

private theorem control {i j t : ℝ} {p : Pivot}
    (v : SaddleMount.DividerPose.Valid (front (bound I)) i j D t p) (e : 2/(front (bound I))^3 ≤ M)
    (s : |p.sn| ≤ 2*tiny k) : Calm M (2*tiny k) p :=
  ⟨v.direction,⟨v.ox.trans e,v.oy.trans e,v.oz.trans e⟩,v.circle,v.cosine,s⟩

private theorem wave (I : SingleCut.Instance n) (h : |sin σ| ≤ 2*tiny k) (j : ℕ) :
    |(Scheme.bent I σ).sn j| ≤ 2*tiny k := by
  change |sin (Scheme.direction j * σ)| ≤ _
  unfold Scheme.direction
  split <;> simp only [one_mul,neg_mul,sin_neg,abs_neg] <;> exact h

private theorem calmL (Z : Scheme I) (S : Scale I (front (bound I)) D)
    (room : RoomFor I D) (e : 2/(front (bound I))^3 ≤ M)
    (hk : 45*bits (bound I)+1 ≤ k) (h : σ ∈ Icc (0:ℝ) (bend k))
    (j : ℕ) (hj : j < 2*groups I) :
    Calm M (2*tiny k) ((Scheme.bent I σ).L Z S j) := by
  obtain ⟨sn,sm⟩ := gentle hk h
  have closed := Hinge.locked Z S sm
  have v := (Scheme.bent I σ).validL Z S room (home I) closed .s .g j hj.le
  apply control v e
  unfold Angles.L
  split
  · exact wave I sn (2*(j/2))
  · change |(0:ℝ)| ≤ _
    rw [abs_zero]
    exact (abs_nonneg _).trans sn

private theorem calmR (Z : Scheme I) (S : Scale I (front (bound I)) D)
    (room : RoomFor I D) (e : 2/(front (bound I))^3 ≤ M)
    (hk : 45*bits (bound I)+1 ≤ k) (h : σ ∈ Icc (0:ℝ) (bend k))
    (j : ℕ) (hj : j < 2*groups I) :
    Calm M (2*tiny k) ((Scheme.bent I σ).R Z S j) := by
  obtain ⟨sn,sm⟩ := gentle hk h
  have closed := Hinge.locked Z S sm
  have v := (Scheme.bent I σ).validR Z S room (home I) closed .s .g j hj.le
  apply control v e
  unfold Angles.R
  split
  · exact wave I sn (2*(j/2)+1)
  · change |(0:ℝ)| ≤ _
    rw [abs_zero]
    exact (abs_nonneg _).trans sn

def drift (b k : ℕ) (M : ℝ) : ℝ := 32^(2*b)*M*(2*tiny k)

theorem follow_near (Z : Scheme I) (S : Scale I (front (bound I)) D)
    (room : RoomFor I D) (e : 2/(front (bound I))^3 ≤ M)
    (hk : 45*bits (bound I)+1 ≤ k) (h : σ ∈ Icc (0:ℝ) (bend k))
    (s : DividerTree.Support (groups I)) {P : V} (p : Within M P) :
    Stability.Near (drift (bound I) k M) (Z.follow S (Scheme.bent I σ) s P) P := by
  have mt := p.pos
  have t := tiny_pos k
  have a : 2*tiny k ≤ 1 := by
    have u := enough hk
    have g := tiny_anti (show 1 ≤ k by omega)
    linarith only [g,show tiny 1 = 1/2 by norm_num [tiny]]
  have g := (dimensions I).2.2
  have aux {j : ℕ} (hj : j ≤ 2*groups I) {L : ℕ → Pivot}
      (ok : ∀ m < 2*groups I, Calm M (2*tiny k) (L m)) :
      Stability.Near (drift (bound I) k M) (path L j P) P := by
    refine (path_near (n:=j) (by positivity) a p (fun m hm => ok m (hm.trans_le hj))).mono ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (show j ≤ 2*bound I by omega)) mt) (by positivity)
  rcases s with _|⟨_|_,i⟩
  · have z : 0 ≤ drift (bound I) k M := by unfold drift; positivity
    simpa only [Scheme.follow,Stability.Near,id_eq,sub_self,abs_zero,and_self] using z
  · exact aux (j:=2*i.val+1) (by omega) (calmL Z S room e hk h)
  · exact aux (j:=2*i.val+2) (by omega) (calmR Z S room e hk h)

#print axioms follow_near
end FreeNet.Distributed.Twelve.ShellScale
