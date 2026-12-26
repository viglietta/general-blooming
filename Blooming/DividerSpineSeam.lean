import DividerSpineEdge
import DividerSpineFull

noncomputable section
namespace FreeNet.Distributed.DividerSpine
open DividerTree (Support)
open SaddlePolygon SaddlePolygon.Boundary
open scoped Classical
set_option maxHeartbeats 900000

variable {q : ℕ} {C D : Chain} {u v : ℝ} {p : Support q}
    (A : Cuts C q) (B : Cuts D q)

def Cuts.cutPoint (L : Cuts C q) (right : Bool) (i : Fin q) (t : ℝ) : Point :=
  let z := C.crossAt (C.cut (L.mark i) t)
  if right then (z,t) else (t,z)

def Cuts.beginPoint (L : Cuts C q) (right : Bool) (i : Fin q) : Point :=
  L.cutPoint right i (mid (L.mark i))

def Cuts.endPoint (L : Cuts C q) (right : Bool) (i : Fin q) : Point :=
  L.cutPoint right i (C.exit (L.mark i))

theorem left_seam (i : Fin q)
    (P : Outline (region A B (before false i))) (Q : Outline (region A B (some (false,i)))) :
    Consecutive P (A.beginPoint false i) (A.endPoint false i) ∧
    Consecutive Q (A.endPoint false i) (A.beginPoint false i) := by
  let a := A.beginPoint false i
  let b := A.endPoint false i
  let m := A.mark i
  have e := (C.exit_range (A.within i)).1
  have la : -C.T*a.2 = C.cut m a.1 := C.crossAt_mul _
  have lb : -C.T*b.2 = C.cut m b.1 := C.crossAt_mul _
  have ha := (left_edge A B (u:=a.1) (v:=a.2) i).mpr ⟨la,le_refl _,e.le⟩
  have hb := (left_edge A B (u:=b.1) (v:=b.2) i).mpr ⟨lb,e.le,le_refl _⟩
  have fv (z : Point) : (A.divider i).val z = A.gap i z.1 z.2 := A.divider_val i
  have fa : (A.divider i).val a = 0 := (fv a).trans (sub_eq_zero.mpr la)
  have fb : (A.divider i).val b = 0 := (fv b).trans (sub_eq_zero.mpr lb)
  have span (z : Point) (hz : C.Frame D z.1 z.2) (f : (A.divider i).val z = 0) :
      coord false z ∈ Set.Icc (coord false a) (coord false b) :=
    (C.chord_frame D (A.within i) (sub_eq_zero.mp ((fv z).symm.trans f))).mp hz
  constructor
  · have pos : 0 < (A.divider i).rev.normal false := by
      change 0 < - -C.T
      simpa using C.T_pos
    apply (actual_edge P (A.divider i).rev false (a:=a) (b:=b) ha.1 hb.1
      (by rw [Form.rev_val,fa,neg_zero]) (by rw [Form.rev_val,fb,neg_zero])
      e pos.ne' ?_ ?_).1 pos
    · intro z hz
      have f := hz.2.1
      rw [index_before] at f
      rw [Form.rev_val,neg_nonneg,fv]
      exact f.2 i le_rfl
    · intro z hz f
      rw [Form.rev_val,neg_eq_zero] at f
      exact span z hz.1 f
  · have neg : (A.divider i).normal false < 0 := neg_neg_of_pos C.T_pos
    apply (actual_edge Q (A.divider i) false (a:=a) (b:=b) ha.2 hb.2
      fa fb e neg.ne ?_ ?_).2 neg
    · intro z hz
      rw [fv]
      exact hz.2.1.1 i (Nat.lt_succ_self _)
    · exact fun z hz => span z hz.1

theorem right_seam (eq : C.w = D.w) (i : Fin q)
    (P : Outline (region A B (before true i))) (Q : Outline (region A B (some (true,i)))) :
    Consecutive P (B.endPoint true i) (B.beginPoint true i) ∧
    Consecutive Q (B.beginPoint true i) (B.endPoint true i) := by
  let a := B.beginPoint true i
  let b := B.endPoint true i
  let m := B.mark i
  have e := (D.exit_range (B.within i)).1
  have la : -D.T*a.1 = D.cut m a.2 := D.crossAt_mul _
  have lb : -D.T*b.1 = D.cut m b.2 := D.crossAt_mul _
  have ha := (right_edge A B (u:=a.1) (v:=a.2) i eq).mpr ⟨la,le_refl _,e.le⟩
  have hb := (right_edge A B (u:=b.1) (v:=b.2) i eq).mpr ⟨lb,e.le,le_refl _⟩
  have fv (z : Point) : (B.divider i).swap.val z = B.gap i z.2 z.1 :=
    ((B.divider i).swap_val z.1 z.2).trans (B.divider_val _)
  have fa : (B.divider i).swap.val a = 0 := (fv a).trans (sub_eq_zero.mpr la)
  have fb : (B.divider i).swap.val b = 0 := (fv b).trans (sub_eq_zero.mpr lb)
  have span (z : Point) (hz : C.Frame D z.1 z.2) (f : (B.divider i).swap.val z = 0) :
      coord true z ∈ Set.Icc (coord true a) (coord true b) :=
    (D.chord_frame C (B.within i) (sub_eq_zero.mp ((fv z).symm.trans f))).mp ((C.flip D eq).mp hz)
  constructor
  · have neg : (B.divider i).swap.rev.normal true < 0 := by
      change - - -D.T < 0
      simpa using D.T_pos
    apply (actual_edge P (B.divider i).swap.rev true (a:=a) (b:=b) ha.1 hb.1
      (by rw [Form.rev_val,fa,neg_zero]) (by rw [Form.rev_val,fb,neg_zero])
      e neg.ne ?_ ?_).2 neg
    · intro z hz
      have f := hz.2.2
      rw [index_before] at f
      rw [Form.rev_val,neg_nonneg,fv]
      exact f.2 i le_rfl
    · intro z hz f
      rw [Form.rev_val,neg_eq_zero] at f
      exact span z hz.1 f
  · have pos : 0 < (B.divider i).swap.normal true := neg_pos.mpr (neg_neg_of_pos D.T_pos)
    apply (actual_edge Q (B.divider i).swap true (a:=a) (b:=b) ha.2 hb.2
      fa fb e pos.ne' ?_ ?_).1 pos
    · intro z hz
      rw [fv]
      exact hz.2.2.1 i (Nat.lt_succ_self _)
    · exact fun z hz => span z hz.1

#print axioms left_seam
#print axioms right_seam
end FreeNet.Distributed.DividerSpine
