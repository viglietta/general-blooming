import StripSocketMargin
import StripPositivePinBoth
import StripPositiveSeedAll

namespace SaddleMount.Strip.Source
open ExplicitNormal EffectivePlane
set_option maxHeartbeats 250000

theorem advance_inverse {A p : Plane} {r : ℚ} (ha : dot A.1 A.1 = 1)
    (hp : dot p.1 p.1 = 1) (hs : dot p.1 A.1 = 0) (hr : 1 ≤ r^2) :
    advance (rootHinge A p r) (fresh r A (-p)) = A := by
  let B := fresh r A p
  let C := fresh r A (-p)
  have f := turn ha hp hs hr
  have unit : dot B.1 B.1 = 1 := f.1
  have rho : reflect A.1 C.1 = -B.1 := by
    have q : dot C.1 A.1 = (r^2-1)/(r^2+1) := by
      simp only [C,fresh,Prod.fst_add,Prod.smul_fst,Prod.fst_neg,dot_add,dot_scale,ha]
      rw [show dot (-p.1) A.1 = 0 by simp [dot] at hs ⊢;linarith]
      ring
    rw [reflect,ha,q,div_one]
    simp only [B,C,fresh,Prod.fst_add,Prod.smul_fst,Prod.fst_neg,smul_neg]
    module
  have e : rotate A.1 B.1 C.1 = A.1 := by
    have y : B.1+A.1 ≠ 0 := by rw [add_comm];exact sum_ne f.2.1
    have w := rotate_normal unit ha y
    rw [rotate,reflect_self (unit_ne unit),add_comm] at w
    rw [rotate,rho,w]
  have o := (anchor_eval ha hp hs r).1
  have u : dot C.1 (anchor A p) = C.2 := by
    have w : dot p.1 (anchor A p) = p.2 := by
      rw [dot_comm,anchor,dot_add,dot_scale,dot_scale,dot_comm A.1,hs,hp];ring
    have d : dot (-p.1) (anchor A p) = -p.2 := by
      simp [dot] at w ⊢;linarith
    simp only [C,fresh,Prod.fst_add,Prod.smul_fst,Prod.fst_neg,dot_add,dot_scale,o,d,
      Prod.snd_add,Prod.smul_snd,Prod.snd_neg,smul_eq_mul]
  refine Prod.ext e ?_
  change C.2 + dot (rotate A.1 B.1 C.1-C.1) (anchor A p) = _
  rw [e,dot_sub,o,u];ring

end SaddleMount.Strip.Source

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.DividerSpine (before)
open SaddleMount.Strip.Source
open SaddleMount.Strip (fresh)
open Socket (march_pre)
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 512
variable {m : ℕ} (J : SingleCut.Instance m) (j : ℕ)

theorem across_stands (d : Bool) (i : Fin (groups J)) :
    let k := accuracy J j
    let p := series J j d i
    let a := originPlane J j
    stand J j (some (d,i)) = carryPlanes (march J j (before d i)) (fresh (crease k) a p) ∧
    stand J j (before d i) = carryPlanes (march J j (some (d,i))) (fresh (crease k) a (-p)) := by
  intro k p a
  have t := series_arm J j d
  have g : march J j (some (d,i)) = rootHinge a p (crease k) :: march J j (before d i) := by
    rw [march_pre]
    exact hinges_cons a (series J j d) (fun _ => crease k) i.isLt
  rw [stand,stand,g,carryPlanes,carryPlanes]
  exact ⟨congrArg _ (advance_base t.base (t.unit i) (t.surface i) (crease_square k)),
    congrArg _ (advance_inverse t.base (t.unit i) (t.surface i) (crease_square k)).symm⟩

#print axioms across_stands
end PairedInteger.Strip.Topology
end
