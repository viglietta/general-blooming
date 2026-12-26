import StripPositiveAxes
import DividerSpineFaces

noncomputable section
namespace SaddleMount.Strip.Positive
open SaddleKin SaddleMount.DividerPose
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleShell (Point UnitRange sqDist)
open SaddleShell.DividerMotion (Initial Active Joint Shallow Tree Plate)
open Real
variable {n : ℕ} {I : SingleCut.Instance n} {r D ε M μ t η u : ℝ}
    {Z : Scheme I} {S : Scale I r D}

theorem dot_diff (x y w : V) : dot w (sub x y) = dot w x - dot w y := by
  simp only [dot,sub]
  ring

theorem dot_times (x y : V) (a : ℝ) : dot x (sm a y) = a * dot x y := by
  simp only [dot,sm]
  ring

theorem normal_unique {x y u v z : V} (t : 0 < len (cross x y))
    (a : sq u = 1) (b : sq v = 1)
    (f : dot x u = 0) (g : dot y u = 0)
    (i : dot x v = 0) (j : dot y v = 0)
    (s : dot z u < 0) (h : dot z v ≤ 0) : u = v := by
  have p : 0 < sq x * sq y - dot x y ^ 2 := by
    rw [←Frame.cross_length,←len_sq]
    exact sq_pos_of_pos t
  have eq {u v : V} (f : dot x u = 0) (g : dot y u = 0)
      (i : dot x v = 0) (j : dot y v = 0) (l : dot (cross x y) u = dot (cross x y) v) : u = v := by
    have c := Frame.norm_id x y (sub u v)
    rw [dot_diff,dot_diff,dot_diff,f,g,i,j,l] at c
    have d : sq (sub u v) = 0 := by
      apply mul_left_cancel₀ p.ne'
      linarith only [c]
    exact congrArg point (SaddleShell.Placement.dist_zero (P:=coords u) (Q:=coords v)
      (by rw [←sep_sq,sep,len_sq,d]))
  have w₁ := Frame.norm_id x y u
  have w₂ := Frame.norm_id x y v
  rw [f,g,a] at w₁
  rw [i,j,b] at w₂
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
    (show dot (cross x y) u ^ 2 = dot (cross x y) v ^ 2 by linarith only [w₁,w₂]) with e|e
  · exact eq f g i j e
  have k : u = sm (-1) v := eq f g (by rw [dot_times,i,mul_zero])
    (by rw [dot_times,j,mul_zero]) (by rw [dot_times,e,neg_one_mul])
  rw [k,dot_times,neg_one_mul] at s
  linarith only [s,h]

theorem on_rail {d : Side} {R : Rail r} (H : Front.Sound d R) (q : ℝ)
    (x : SaddlePolygon.Point) :
    dot (bladeN H.sectionFrame (Front.inclination d R q)) (Front.move d R q x) =
      dot (bladeN H.sectionFrame (Front.inclination d R q)) H.sectionFrame.origin := by
  rw [←sub_eq_zero,←dot_diff,show Front.move d R q x = point (coords (Front.move d R q x)) from rfl,
    bladeN_read,←H.place_read,H.reflected]
  exact neg_zero

theorem on_blade (Z : Scheme I) (S : Scale I r D) (b : Blade I)
    (q : Blade I → ℝ) (x : SaddlePolygon.Point) :
    let F := Z.frame S (.inr b)
    let α := Z.angle S 0 q (.inr b)
    dot (bladeN F α) (point (Z.spatial S q (.inr b) x)) = dot (bladeN F α) F.origin := by
  intro F α
  unfold F α
  rcases b with l|k <;> simp only [Scheme.frame,Scheme.angle,Scheme.spatial,Sum.elim_inr,
      Front.put,Sum.elim_inl]
  · exact on_rail (Front.soundL Z S l) (q (.inl l)) x
  exact on_rail (Front.soundR Z S k) (q (.inr k)) x

theorem above_parent (Z : Scheme I) (S : Scale I r D) (b : Blade I)
    {w : Point} (p : w ∈ (Z.planar S (.inl (Z.D.mount b))).front) :
    let F := Z.frame S (.inr b)
    let α := Z.angle S 0 (homeAt I r) (.inr b)
    dot (bladeN F α) (point w) ≤ dot (bladeN F α) F.origin := by
  intro F α
  rw [←sub_nonpos,←dot_diff,bladeN_read]
  have m := home_margin Z S b
  have a : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi (by
    exact le_trans (by positivity) m.1) (m.2.trans (by linarith only [pi_pos]))
  have y : (F.basis w).2.1 = 0 := by
    obtain ⟨z,_,rfl⟩ := p
    exact (Z.section_height S (.inr b) _).trans (Z.planar_height S _ _)
  have x : 0 ≤ (F.basis w).1 := Z.parent_sign S (i:=.inl (Z.D.mount b)) (j:=.inr b) rfl p
  simp only [SaddleShell.Placement.reflected,SaddleShell.inLeaf,y,zero_mul,sub_zero]
  exact neg_nonpos.mpr (mul_nonneg x a)

#print axioms normal_unique
#print axioms on_blade
#print axioms above_parent
end SaddleMount.Strip.Positive
end
