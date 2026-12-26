import AxisLocated
import AxisTransfer

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FanSample Attach Comparisons Comparisons.Wing
open Clear.Order.Layout (build realized spine)
open Output Casing CutBook AxisChart
open SaddleShell (Point)
open SaddleKin (coords)
open scoped Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {k : ℕ} (I : SingleCut.Instance k)

open SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open SaddleMount.TrianglePair.Approx
open TriangleTree.Deform


open Crossing (HubPair transport)
open Blade.Joint (unplace_transport)
open SaddleMount.TrianglePair (start inPage)

theorem corners_eq {A B : Face} (p : A.apex = B.apex) (q : A.lo = B.lo) (s : A.hi = B.hi) : A = B := by
  cases A
  cases B
  simp_all

structure Anchors (Q : Points I) (x : Tag I → Face) : Prop where
  low : (x (hubR I)).lo = locatedAt I Q (false,lowID I)
  high : (x (hubR I)).hi = locatedAt I Q (false,highID I)
  west : (x (hubL I)).apex = locatedAt I Q (false,westID I)
  east : (x (hubR I)).apex = locatedAt I Q (false,eastID I)
  base : (x (hubL I)).lo = (x (hubR I)).lo
  tip : (x (hubL I)).hi = (x (hubR I)).hi

theorem anchors_read {Q : Points I} {x : Tag I → Face} {Y W : ℝ}
    (fixed : Anchors I Q x) (y : 0 < Y) (w : 0 < W) (stay : Preserved I Q Y W) :
    let S := (ref I).S
    let T := (ref I).T
    let v := Front.dial (Crossing.Canonical.parameter I) (home I)
    ∃ (P : HubPair (Crossing.Canonical.parameter I) (footL I S) (footR I T)) (l u : ℝ),
      l < u ∧
      x (hubL I) = transport (Clear.ambient S T v (angle I) (.inl none)) (P.left l u) ∧
      x (hubR I) = transport (Clear.ambient S T v (angle I) (.inr none)) (P.right l u) := by
  intro S T v
  obtain ⟨s,c,a,b,j,z,k,d,hs,hc,ab,hz,hd,e,f,g,l⟩ := stay
  have z0 : 0 < (z:ℝ) := pos_of_mul_pos_left hz y.le
  have d0 : 0 < (d:ℝ) := pos_of_mul_pos_left hd w.le
  have ord : (a:ℝ) < b := by exact_mod_cast ab
  have m := (binding I S T).positive
  have u := placePair I S T a b j z k d (angle I) z0 d0 v
  refine ⟨AxisChart.pair (system I) j k z0 d0,_,_,div_lt_div_of_pos_right ord m,?_,?_⟩
  · rw [u.1]
    apply corners_eq
    · rw [fixed.west]
      simp only [locatedAt,Function.comp_apply,g,inPage,SaddleMount.EffectivePlane.lift,hc,hs,Rat.cast_mul]
    · rw [fixed.base,fixed.low]
      simp only [locatedAt,Function.comp_apply,e,SaddleMount.TrianglePair.start,SaddleMount.EffectivePlane.lift,Rat.cast_zero]
    · rw [fixed.tip,fixed.high]
      simp only [locatedAt,Function.comp_apply,f,SaddleMount.TrianglePair.start,SaddleMount.EffectivePlane.lift,Rat.cast_zero]
  · rw [u.2]
    apply corners_eq
    · rw [fixed.east]
      simp only [locatedAt,Function.comp_apply,l,inPage,SaddleMount.EffectivePlane.lift,Rat.cast_one,Rat.cast_zero,
        Rat.cast_mul,one_mul,zero_mul]
    · rw [fixed.low]
      simp only [locatedAt,Function.comp_apply,e,SaddleMount.TrianglePair.start,SaddleMount.EffectivePlane.lift,Rat.cast_zero]
    · rw [fixed.high]
      simp only [locatedAt,Function.comp_apply,f,SaddleMount.TrianglePair.start,SaddleMount.EffectivePlane.lift,Rat.cast_zero]

#print axioms anchors_read
end TriangleTree.Book.Jacket.Repaired
end
