import SolverFanPull
import SolverFanBudget

noncomputable section
namespace TriangleTree.Blade
open Scale Crossing SaddleMount.DividerSolve
variable {m : ℕ} {P Q : Pose m} {r T u H w : ℝ} {b : Bool}

theorem Rigid.preimage (g : Rigid P Q) (plane : Planar Q)
    (a : Budget Q r T u H) (cost : P.cost T (r^44) ≤ 10000)
    (axes : Q.axes b r H) (i : Fin (m+1)) :
    Deflection r H (P.prefix T u i) (P.pull Q b i) ∧
    Bound r 44 (2*10000) (P.prefix T u i) := by
  have k := a.regime g cost i
  have f := plane.reference a.short
  have e := Scale.movement (p:=P.rays) (q:=Q.rays) (i:=i.val) (m:=m) k g.rays
    (Nat.le_of_lt_succ i.isLt) a.short f.flat f.order a.near
    (le_trans (by norm_num : (1:ℝ) ≤ 32) a.large)
  rw [P.pull_eq Q b i]
  exact ⟨e.world axes a.pos.le a.small,e.loss⟩

variable {C D : Chain m}

theorem Chain.carrier (g : Isometric C.pose D.pose) (plane : Planar D.pose)
    (a : Budget D.pose r T u H) (cost : C.pose.cost T (r^44) ≤ 10000)
    (axes : D.pose.axes b r H) (i : Fin m) (s : Sample) (z : Vec)
    (d : Blend r H (s.weights z).b (1-(s.weights z).a-(s.weights z).b) w) :
    ∃ X, Ribbon r H (C.pose.loss T u w i) X ∧
      s.point z (C.face i.succ) =
        C.pose.carry D.pose (s.point z (D.face i.succ) + orient b X) := by
  obtain ⟨x,l⟩ := g.toRigid.preimage plane a cost axes i.castSucc
  obtain ⟨y,t⟩ := g.toRigid.preimage plane a cost axes i.succ
  rw [C.pull D b i]
  exact evaluate_fan (C.pose.placement D.pose) (D.face i.succ) b s z d
    a.pos.le a.small x y l t

#print axioms Chain.carrier
end TriangleTree.Blade
