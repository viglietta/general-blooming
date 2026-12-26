import DividerSpinePolygon
import DividerSpineSeam

noncomputable section
namespace FreeNet.Distributed
open DividerSpine SaddlePolygon SaddlePolygon.Boundary
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace DividerSpine
namespace Chain
variable (C : Chain)

def anchor (right : Bool) (i : ℕ) (u : ℝ) : Point :=
  let v := C.crossAt (C.rail i u)
  if right then (v,u) else (u,v)

theorem left_anchor (i : ℕ) {u : ℝ} (h : u ∈ Set.Icc (C.lo i) (C.hi i)) :
    C.Attached i (-C.T*(C.anchor false i u).2) (C.anchor false i u).1 :=
  ⟨h,C.crossAt_mul _⟩

theorem right_anchor (i : ℕ) {u : ℝ} (h : u ∈ Set.Icc (C.lo i) (C.hi i)) :
    C.Attached i (-C.T*(C.anchor true i u).1) (C.anchor true i u).2 :=
  ⟨h,C.crossAt_mul _⟩

end Chain

theorem bridge_edge {q : ℕ} {C D : Chain} (A : Cuts C q) (B : Cuts D q)
    (eq : C.w = D.w) (P : Outline (region A B none)) :
    Consecutive P (9/10,8/10) (8/10,9/10) := by
  have h : (9/10,8/10) ∈ region A B none := by
    obtain ⟨p,h⟩ := (partition A B).mp (C.bridge_corner D)
    rwa [hub_bridge A B h (by norm_num)] at h
  have g : (8/10,9/10) ∈ region A B none := by
    obtain ⟨p,h⟩ := (partition A B).mp ((C.flip D eq).mpr (D.bridge_corner C))
    rwa [hub_bridge A B h (by norm_num)] at h
  let F := test A B none (.inr true)
  have f (z : Point) : F.val z = 17/10-(z.1+z.2) := test_bridge A B
  have neg : F.normal false < 0 := by change (-1:ℝ) < 0; norm_num
  apply (actual_edge P F false g h (by rw [f]; norm_num) (by rw [f]; norm_num)
    (by norm_num [coord]) neg.ne ?_ ?_).2 neg
  · intro z hz
    rw [f]
    exact sub_nonneg.mpr hz.1.2.2.2
  · intro z hz e
    rw [f,sub_eq_zero] at e
    exact (C.bridge_exact D eq e.symm).mp hz.1
end DividerSpine

namespace Twelve.Scheme
variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
    (Z : Scheme I) (S : Scale I r D)

theorem row_consecutive (l : Row I)
    (P : Outline (Z.support S (Z.D.mount (.inl l)))) :
    let C := S.leftChain
    let k := Z.rowNum l - 1
    Consecutive P (C.anchor false k (C.lo k)) (C.anchor false k (C.hi k)) := by
  intro C k
  have hk : k ≤ C.n := Nat.sub_le_sub_right (place_le Z.rowKey l) 1
  let i : Fin (C.n+1) := ⟨k,by omega⟩
  let a := C.anchor false k (C.lo k)
  let b := C.anchor false k (C.hi k)
  have ha : a ∈ Z.support S (Z.D.mount (.inl l)) :=
    (Z.row_owner S l (u:=a.1) (v:=a.2) (C.left_anchor k ⟨le_rfl,(C.lo_lt_hi _).le⟩)).mpr rfl
  have hb : b ∈ Z.support S (Z.D.mount (.inl l)) :=
    (Z.row_owner S l (u:=b.1) (v:=b.2) (C.left_anchor k ⟨(C.lo_lt_hi _).le,le_rfl⟩)).mpr rfl
  let F := (Z.rowCuts S).line 0 (.inl (.inl i))
  have f (z : Point) : F.val z = C.rail k z.1 - -C.T*z.2 :=
    (Z.rowCuts S).rail_val 0 i
  have fa : F.val a = 0 := (f a).trans (sub_eq_zero.mpr (C.crossAt_mul _).symm)
  have fb : F.val b = 0 := (f b).trans (sub_eq_zero.mpr (C.crossAt_mul _).symm)
  have pos : 0 < F.normal false := C.T_pos
  apply (actual_edge P F false ha hb fa fb (C.lo_lt_hi _) pos.ne' ?_ ?_).1 pos
  · intro z hz
    rw [f]
    exact sub_nonneg.mpr (hz.1.1.1.1 _ hk)
  · intro z hz e
    rw [f,sub_eq_zero] at e
    exact ((C.attach_frame S.rightChain hk).mp ⟨hz.1,e.symm⟩).1

theorem col_consecutive (k : Col I)
    (P : Outline (Z.support S (Z.D.mount (.inr k)))) :
    let C := S.rightChain
    let j := Z.colNum k - 1
    Consecutive P (C.anchor true j (C.hi j)) (C.anchor true j (C.lo j)) := by
  intro C j
  have hj : j ≤ C.n := Nat.sub_le_sub_right (place_le Z.colKey k) 1
  let i : Fin (C.n+1) := ⟨j,by omega⟩
  let a := C.anchor true j (C.lo j)
  let b := C.anchor true j (C.hi j)
  have ha : a ∈ Z.support S (Z.D.mount (.inr k)) :=
    (Z.col_owner S k (u:=a.1) (v:=a.2) (C.right_anchor j ⟨le_rfl,(C.lo_lt_hi _).le⟩)).mpr rfl
  have hb : b ∈ Z.support S (Z.D.mount (.inr k)) :=
    (Z.col_owner S k (u:=b.1) (v:=b.2) (C.right_anchor j ⟨(C.lo_lt_hi _).le,le_rfl⟩)).mpr rfl
  let G := (Z.colCuts S).line 0 (.inl (.inl i))
  let F := G.swap
  have f (z : Point) : F.val z = C.rail j z.2 - -C.T*z.1 :=
    (G.swap_val z.1 z.2).trans ((Z.colCuts S).rail_val 0 i)
  have fa : F.val a = 0 := (f a).trans (sub_eq_zero.mpr (C.crossAt_mul _).symm)
  have fb : F.val b = 0 := (f b).trans (sub_eq_zero.mpr (C.crossAt_mul _).symm)
  have neg : F.normal true < 0 := neg_neg_of_pos C.T_pos
  apply (actual_edge P F true ha hb fa fb (C.lo_lt_hi _) neg.ne ?_ ?_).2 neg
  · intro z hz
    rw [f]
    exact sub_nonneg.mpr (hz.1.2.1.1.1 _ hj)
  · intro z hz e
    rw [f,sub_eq_zero] at e
    exact ((C.attach_frame S.leftChain hj).mp
      ⟨(S.leftChain.flip S.rightChain S.width_eq).mp hz.1,e.symm⟩).1

#print axioms bridge_edge
#print axioms row_consecutive
#print axioms col_consecutive
end Twelve.Scheme
end FreeNet.Distributed
