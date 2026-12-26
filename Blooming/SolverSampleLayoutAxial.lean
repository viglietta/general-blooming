import SolverSampleLayoutAxis
import SolverWingWidth

noncomputable section
namespace TriangleTree.Book.Clear.Order
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount Crossing FanSample Deck Attach Balance.Zigzag
open scoped Classical
set_option maxHeartbeats 440000
set_option synthInstance.maxSize 512

namespace Layout
variable {n : ℕ} {d : Side}

open Comparisons Comparisons.Wing
open FanSample.Clip (Interval)
variable {I : SingleCut.Instance n} {r δ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {w : |δ| ≤ 3} {s : Interval} {l : A I → Interval} {t : B I → Interval} {u : ℕ → Pt}

namespace Axis
open SaddleKin (dot sub Q)
variable {a c p : V} {i : ℕ}

theorem right_axis (b : Backbone r a c)
    (u : Q (1/r^3) (r^10) a = 0) (v : Q (1/r^3) (r^10) p = 0)
    (f : p.x < a.x) (g : c.y ≤ p.y) : reach r/4 ≤ depth a c p := by
  rw [depth_eq u v]
  obtain ⟨x,_,y,_⟩ := coefficients b
  have pos := reach_pos b.pos
  have w : 1 ≤ reach r := by
    obtain ⟨h,j,_⟩ := reach_large b.toSmall
    linarith only [h,j,show 6/r = 6*(1/r) by ring]
  have a' := mul_nonneg ((show 0 < reach r/2 by positivity).le.trans x) (sub_pos.mpr f).le
  have c' : 1/2 ≤ p.y-a.y := by linarith only [g,b.ay,abs_le.mp b.bySide,w]
  linarith only [a',mul_le_mul y c' (by norm_num) ((show 0 < reach r/2 by positivity).le.trans y)]

theorem left_axis (b : Backbone r a c)
    (u : Q (1/r^3) (r^10) a = 0) (v : Q (1/r^3) (r^10) p = 0)
    (f : 1 ≤ p.y-a.y) (g : p.x-a.x ≤ (p.y-a.y)/100) : reach r/4 ≤ depth a c p := by
  rw [depth_eq u v]
  obtain ⟨x,y,z,_⟩ := coefficients b
  have pos := reach_pos b.pos
  have lo := mul_le_mul_of_nonneg_left g ((show 0 < reach r/2 by positivity).le.trans x)
  have yy := mul_le_mul_of_nonneg_right y (by linarith only [f] : 0 ≤ p.y-a.y)
  have zz := mul_le_mul_of_nonneg_right z (by linarith only [f] : 0 ≤ p.y-a.y)
  linarith only [lo,yy,zz,mul_le_mul_of_nonneg_left f pos.le,pos]

theorem drift {E : Type} [Fintype E] {m : ℕ} (G : Incidence E m) (P : Space r m)
    (k : i < m) :
    let C := G.track P (sign .left)
    C.place i - C.place m ≤ (travel r (C.time i) - travel r (C.time m))/100 := by
  let C := G.track P (sign .left)
  have p := reach_pos P.pos
  have u : C.chordSlope i m / reach r ≤ 1/100 := by
    have a := abs_le.mp (chord_rate G P (sign .left) k le_rfl)
    exact a.2.trans (by linarith only [P.drop 39 0,pow_pos P.pos 39])
  have t := mul_le_mul_of_nonneg_right ((div_le_iff₀ p).mp u) (sub_nonneg.mpr (C.increasing k le_rfl).le)
  obtain ⟨l,w⟩ := C.chord k le_rfl
  change C.place i - C.place m ≤ (-reach r * C.time i - -reach r * C.time m)/100
  linarith only [l,w,t]

variable (I : SingleCut.Instance n) (S : Space r (Fintype.card (A I)))
    (T : Space r (Fintype.card (B I)))

theorem right_pin (k : i ≤ Fintype.card (B I)) :
    reach r/4 ≤ depth (footL I S) (footR I T) (vertex (rightChain (K:=I) T) .right r i) :=
  right_axis (binding I S T) (vertex_on _ _ _ _) (vertex_on _ _ _ _)
    (sub_neg.mp (farX .left (rows I) S (rightChain (K:=I) T)
      (d':=.right) (by intro e; cases e) ⟨i,k,rfl⟩))
    (foot_le _ .right r k)

theorem left_pin (b : ∀ j < Fintype.card (A I), r ≤ (leftChain (K:=I) S).w j) (k : i < Fintype.card (A I)) :
    reach r/4 ≤ depth (footL I S) (footR I T) (vertex (leftChain (K:=I) S) .left r i) :=
  left_axis (binding I S T) (vertex_on _ _ _ _) (vertex_on _ _ _ _)
    (separation _ b S.toSmall k le_rfl) (drift (rows I) S k)

#print axioms left_pin
#print axioms right_pin
end Axis
end Layout
end TriangleTree.Book.Clear.Order
