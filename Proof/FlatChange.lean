import FlatNet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section
namespace SaddleMount.TrianglePair.Flat
open SaddleShell ExplicitNormal EffectivePlane ExplicitFile FiniteDrawing
open scoped Classical

def spin (t : ℝ) (p : R) : R :=
  (Real.cos t * p.1 - Real.sin t * p.2.1,
   Real.sin t * p.1 + Real.cos t * p.2.1,p.2.2)

def move (a b : R) (t s : ℝ) (x : R) :=
  spin (t*(s/4)) (x - (s/4) • a) + (s/4) • b

theorem spin_dist (p q : R) (t : ℝ) : sqDist (spin t p) (spin t q) = sqDist p q := by
  unfold spin sqDist
  linear_combination ((p.1-q.1)^2 + (p.2.1-q.2.1)^2) * (Real.sin_sq_add_cos_sq t)

theorem moved (a b : R) (t s : ℝ) (p q : R) :
    sqDist (move a b t s p) (move a b t s q) = sqDist p q := by
  have e (u v w : R) : sqDist (u+w) (v+w) = sqDist u v := by simp [sqDist]
  unfold move
  rw [e,spin_dist,sub_eq_add_neg,sub_eq_add_neg,e]

theorem cancels (a b : R) (t s : ℝ) {p q : R} :
    move a b t s p = move a b t s q ↔ p = q := by
  refine ⟨fun h => FiniteDrawing.equal ?_, by rintro rfl; rfl⟩
  rw [← moved a b t s,h]
  simp [sqDist]

theorem undo_move (a b : R) (t : ℝ) (x : R) :
    move b a (-t) 4 (move a b t 4 x) = x := by
  have e (y : R) : spin (-t) (spin t y) = y := by
    ext <;> simp [spin,Real.cos_neg,Real.sin_neg]
    · linear_combination y.1 * Real.sin_sq_add_cos_sq t
    · linear_combination y.2.1 * Real.sin_sq_add_cos_sq t
  norm_num [move,e]

variable {α β : Type} {D : Data α} {E : Data β} {r : ContactPolicy} {s : Bool}
structure Change (D : Data α) (E : Data β) (a b : R) (t : ℝ) where
  e : α ≃ β
  paired : ∀ i, E (e i) = (D i).image (fun v => (v.1,move a b t 4 v.2))

variable {a b : R} {t : ℝ} (c : Change D E a b t)

def Change.inverse : Change E D b a (-t) where
  e := c.e.symm
  paired j := by
    obtain ⟨i,rfl⟩ := c.e.surjective j
    rw [c.paired,Equiv.symm_apply_apply,Finset.image_image]
    have h : (fun v : R × R => (v.1,move b a (-t) 4 (move a b t 4 v.2))) = id := by
      funext v; simp [undo_move]
    simp only [Function.comp_def,h,Finset.image_id]

theorem Change.shape (j : β) : polygon E j = polygon D (c.e.symm j) := by
  obtain ⟨i,rfl⟩ := c.e.surjective j
  rw [polygon,c.paired,Finset.coe_image,Set.image_image,Equiv.symm_apply_apply]
  rfl

theorem Change.legal_iff (i j : β) (p q : R) :
    legal E r i j p q ↔ legal D r (c.e.symm i) (c.e.symm j) p q := by
  have k (x : R) (d : β) : single E x d ↔ single D x (c.e.symm d) := by
    constructor
    · intro h z hz
      have m := h (c.e z) (by rw [c.shape,Equiv.symm_apply_apply]; exact hz)
      rw [← m,Equiv.symm_apply_apply]
    · intro h z hz
      exact c.e.symm.injective (h _ (by rw [← c.shape]; exact hz))
  cases r <;> simp [legal,k]

def Change.transport (M : Motion D r) : Motion E r where
  send i x s := move a b t s (M.send (c.e.symm i) x s)
  continuous := by
    intro i x hx
    rw [c.shape] at hx
    have H := M.continuous _ _ hx
    unfold move spin
    fun_prop
  start := by
    intro i x hx
    rw [c.shape] at hx
    simp [move,spin,M.start _ _ hx]
  finish := by
    intro i p hp
    obtain ⟨j,rfl⟩ := c.e.surjective i
    rw [c.paired] at hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
    simp only [Equiv.symm_apply_apply,M.finish _ _ hv]
  rigid := by
    intro i p hp q hq w hw
    rw [c.shape] at hp hq
    rw [moved,M.rigid _ _ hp _ hq w hw]
  retains := by
    intro i j p hp hq e w hw
    rw [c.shape] at hp hq
    rw [cancels] at e ⊢
    exact M.retains _ _ _ hp hq e w hw
  safe := by
    intro i j p hp q hq w hw e
    rw [c.shape] at hp hq
    rw [cancels] at e
    exact (c.legal_iff i j p q).mpr (M.safe _ _ _ hp _ hq w hw e)

include c in
theorem Change.forward (h : feasible D r s) : feasible E r s := by
  obtain ⟨M,m⟩ := h
  refine ⟨c.transport M,?_⟩
  intro hs i j p hp q hq w hw pos
  rw [c.shape] at hp hq
  simp only [Change.transport,cancels]
  exact m hs _ _ _ hp _ hq w hw pos

include c in
theorem Change.equivalent : feasible D r s ↔ feasible E r s :=
  ⟨c.forward,c.inverse.forward⟩

#print axioms Change.equivalent
end SaddleMount.TrianglePair.Flat
end
