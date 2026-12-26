import SolverFanCarrier
import SolverFanMatch
import SolverFanBack
import SolverBookPose
import SolverWingMoving

noncomputable section
namespace TriangleTree.Blade
open Crossing
open SaddleShell (Placement)
variable {m : ℕ} {C D : Chain m} {r H T u : ℝ} {b : Bool} {P Q E : Placement}

theorem Matches.restore (h : Matches C.pose D.pose E) (b : Bool) (i : Fin m) :
    C.face i.succ = transport E (moved (D.face i.succ) b
      ((C.back E).pose.pull D.pose b i.castSucc)
      ((C.back E).pose.pull D.pose b i.succ)) := by
  have id (f : Face) : transport ((C.back E).pose.placement D.pose) f = f := by
    change Face.mk ((C.back E).pose.carry D.pose f.apex)
      ((C.back E).pose.carry D.pose f.lo) ((C.back E).pose.carry D.pose f.hi) = f
    rw [h.fixed,h.fixed,h.fixed]
  have g := (C.back E).pull D b i
  rw [id] at g
  rw [← C.forward E i.succ,g]

theorem Pose.prefix_bounds {R : Pose m} (p : 0 < r) (t : 0 < T) (v : 0 ≤ u)
    (w : |u| ≤ 2) (h : R.cost T (r^44) ≤ 10000) (j : Fin (m+1)) :
    0 ≤ R.prefix T u j ∧ R.prefix T u j ≤ 20000*r^44 := by
  obtain ⟨l,b⟩ := R.cost_box t.le (pow_pos p 44) h j.val (Nat.le_of_lt_succ j.isLt)
  exact ⟨mul_nonneg v l,(mul_le_mul (le_trans (le_abs_self _) w) b l
    (by norm_num)).trans_eq (by ring)⟩

theorem Chain.back_prefix (C : Chain m) (E : Placement) (p : 0 < r)
    (T u : ℝ) (i : Fin (m+1)) :
    (C.back E).pose.prefix T u i = u*(C.pose.signal T r i*r^44) := by
  rw [← C.back_signal E,Pose.signal,div_mul_cancel₀ _ (pow_pos p 44).ne']
  rfl

theorem Chain.motion (g : Isometric C.pose D.pose)
    (loc : C.face 0 = transport P (transport Q (D.face 0)))
    (plane : Planar D.pose) (a : Budget D.pose r T u H)
    (cost : C.pose.cost T (r^44) ≤ 10000) (axes : D.pose.axes b r H)
    (u0 : 0 ≤ u) (i : Fin m) :
    ∃ W : MotionData r H,
      C.face i.succ = transport P (transport Q (moved (D.face i.succ) b W.lo W.hi)) ∧
      W.f = u*(C.pose.signal T r i.castSucc*r^44) ∧
      W.g = u*(C.pose.signal T r i.succ*r^44) := by
  let E := Book.Attach.compose P Q
  have fix : Matches C.pose D.pose E := Matches.by_root (C:=C) (D:=D) (E:=E) loc.symm
  have l := ((C.back_isometric E).link g).toRigid
  have h := (C.back_cost E T (r^44)).trans_le cost
  have x := (l.preimage plane a h axes i.castSucc).1
  have y := (l.preimage plane a h axes i.succ).1
  have v := Pose.prefix_bounds a.pos a.time u0 a.near h i.castSucc
  have w := Pose.prefix_bounds a.pos a.time u0 a.near h i.succ
  exact ⟨⟨_,_,_,_,x,y,v.1,w.1,v.2,w.2⟩,fix.restore b i,
    C.back_prefix E a.pos T u i.castSucc,C.back_prefix E a.pos T u i.succ⟩

#print axioms Chain.motion
end TriangleTree.Blade
