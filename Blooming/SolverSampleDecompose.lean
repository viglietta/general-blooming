import SolverSampleRoll

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve (Space)
open Book.Attach

private theorem fraction {x y : ℝ} (l : 0 ≤ x) (h : x ≤ y) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ y*v = x := by
  rcases (l.trans h).eq_or_lt with e|e
  · exact ⟨0,le_rfl,zero_le_one,by linarith only [l,h,e]⟩
  exact ⟨x/y,div_nonneg l e.le,(div_le_one e).mpr h,mul_div_cancel₀ _ e.ne'⟩

private theorem root_mix (A B R : V) (w : Weights) {v : ℝ} (h : (w.a+w.b)*v = w.a) :
    SaddleKin.point ((Face.mk (coords A) (coords B) (coords R)).atPoint w) =
      add (sm (w.a+w.b) (add (sm v A) (sm (1-v) B))) (sm (1-(w.a+w.b)) R) := by
  have e (x y z : ℝ) :
      w.a*x + w.b*y + (1-w.a-w.b)*z =
        (w.a+w.b)*(v*x + (1-v)*y)+(1-(w.a+w.b))*z := by
    linarith only [congrArg (· * (x-y)) h]
  ext <;> simp [SaddleKin.point,Face.atPoint,coords,sm,add] <;> exact e _ _ _

private theorem next_mix (A B R P : V) (w : Weights) {v : ℝ} (h : (1-w.a)*v = w.b) :
    SaddleKin.point ((Face.mk (coords A) (coords B) (coords R)).atPoint w) =
      add (sm w.a (add (sm 1 A) (sm (1-1) P))) (sm (1-w.a) (add (sm v B) (sm (1-v) R))) := by
  have e (x y z : ℝ) :
      w.a*x + w.b*y + (1-w.a-w.b)*z = w.a*x + (1-w.a)*(v*y + (1-v)*z) := by
    linarith only [congrArg (· * (y-z)) h]
  ext <;> simp [SaddleKin.point,Face.atPoint,coords,sm,add] <;> exact e _ _ _

variable {m n i u : ℕ} {r : ℝ} {P : V}

theorem Chart.split {C : Chart m} (p : C.contains P) :
    ∃ (v b : ℝ) (R : V), 0 ≤ v ∧ v ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ C.core R ∧
      P = add (sm v (add (sm b C.apex) (sm (1-b) C.pivot))) (sm (1-v) R) := by
  obtain ⟨j,w,⟨l,g,t⟩,rfl⟩ := p
  induction j using Fin.cases with
  | zero =>
    obtain ⟨v,a,b,h⟩ := fraction l (le_add_of_nonneg_right g)
    refine ⟨w.a+w.b,v,C.sample 0,add_nonneg l g,t,a,b,C.core_sample 0,?_⟩
    change SaddleKin.point ((C.triangle 0).atPoint w) = _
    rw [triangle,C.before_zero]
    exact root_mix _ _ _ _ h
  | succ j =>
    obtain ⟨v,a,b,h⟩ := fraction g (show w.b ≤ 1-w.a by linarith only [t])
    refine ⟨w.a,1,add (sm v (C.sample j.castSucc)) (sm (1-v) (C.sample j.succ)),
      l,by linarith only [g,t],zero_le_one,le_rfl,
      ⟨j.castSucc,j.succ,v,a,b,rfl⟩,?_⟩
    rw [C.chain.pair]
    exact next_mix C.apex (C.sample j.castSucc) (C.sample j.succ) C.pivot w h

theorem decompose {E : Type} [Fintype E] (G : Incidence E n) (S : Space r n)
    (d : Side) (h : i < n) (L : Strip u) (ok : ∀ j, Fits (L.profile j))
    (w : ∀ j, |center (L.station j)| ≤ 1/r) (len : m+1 = 2*u)
    (p : (assemble G S d h L ok w len).contains P) :
    let C := G.track S (sign d)
    ∃ (v t : ℝ) (R : V), 0 ≤ v ∧ v ≤ 1 ∧ C.time i ≤ t ∧ t ≤ C.time (i+1) ∧
      (assemble G S d h L ok w len).core R ∧
      P = add (sm v (hinge d r (C.line i) (C.slope i/reach r) (travel r t))) (sm (1-v) R) := by
  intro C
  obtain ⟨v,b,R,l,g,a,c,t,e⟩ := Chart.split p
  have u₀ (j : ℕ) (e : j=i ∨ j=i+1) : C.time i ≤ C.time j ∧ C.time j ≤ C.time (i+1) := by
    have hl := (C.increasing (Nat.lt_succ_self i) h).le
    rcases e with rfl|rfl
    · exact ⟨le_rfl,hl⟩
    exact ⟨hl,le_rfl⟩
  obtain ⟨o,q⟩ := u₀ _ (front_edge d i)
  obtain ⟨f,k⟩ := u₀ _ (back_edge d i)
  refine ⟨v,b*C.time (front d i)+(1-b)*C.time (back d i),R,l,g,?_,?_,t,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left o a,mul_le_mul_of_nonneg_left f (sub_nonneg.mpr c)]
  · linarith only [mul_le_mul_of_nonneg_left q a,mul_le_mul_of_nonneg_left k (sub_nonneg.mpr c)]
  change P = add (sm v (add (sm b (vertex C d r (front d i)))
    (sm (1-b) (vertex C d r (back d i))))) (sm (1-v) R) at e
  rw [e,vertex_eq C d S.toSmall h (front_edge d i),
    vertex_eq C d S.toSmall h (back_edge d i),hinge_mix]
  congr 3
  unfold travel
  ring

#print axioms decompose

end TriangleTree.FanSample
