import StripPositiveMetric

noncomputable section
namespace SaddleMount.Strip.Positive
open SaddleKin SaddleMount.DividerPose
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

structure UnitTurn (h : Pivot) : Prop where
  unit : sq h.d = 1
  circle : h.sn^2 + h.cs^2 = 1

structure Change (a d s : ℝ) (h k : Pivot) : Prop where
  new : UnitTurn h
  old : UnitTurn k
  anchor : sep h.o k.o ≤ a
  axis : sep h.d k.d ≤ d
  sine : |h.sn-k.sn| ≤ s
  cosine : |h.cs-k.cs| ≤ s

def action (h : Pivot) := transform h.d h.sn (1-h.cs)
def spin (o d : V) (θ : ℝ) : Pivot := ⟨d,o,Real.sin θ,Real.cos θ⟩

variable {a d s : ℝ} {h k : Pivot} {p q : V}

theorem spin_unit (o : V) (hd : sq p = 1) (θ : ℝ) : UnitTurn (spin o p θ) :=
  ⟨hd,Real.sin_sq_add_cos_sq θ⟩

theorem UnitTurn.sin (t : UnitTurn h) : |h.sn| ≤ 1 := by
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs]
  linarith only [t.circle,sq_nonneg h.cs]

theorem UnitTurn.cos (t : UnitTurn h) : |1-h.cs| ≤ 2 := by
  have c : |h.cs| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs]
    linarith only [t.circle,sq_nonneg h.sn]
  exact (abs_sub _ _).trans (by rw [abs_one]; linarith only [c])

theorem affine (h : Pivot) (p q : V) :
    sub (action h p) (action h q) = action h (sub p q) := by
  ext <;> simp only [action,transform,sm,cross,add,sub] <;> ring

theorem norm_action (t : UnitTurn h) (p : V) : len (action h p) = len p := by
  suffices sq (action h p) = sq p from congrArg Real.sqrt this
  have e (d w : V) (u b : ℝ) :
      sq (transform d u b w) = sq w + (u^2 + sq d*b^2 - 2*b) * sq (cross d w) := by
    simp only [SaddleKin.sq,dot,transform,add,sm,cross]
    ring
  rw [action,e,t.unit,show h.sn^2 + 1*(1-h.cs)^2 - 2*(1-h.cs) = 0 by
    linarith only [t.circle],zero_mul,add_zero]

theorem rigid_action (t : UnitTurn h) (p q : V) :
    sep (action h p) (action h q) = sep p q := by rw [sep,affine,norm_action t]; rfl

theorem rigid (t : UnitTurn h) (p q : V) : sep (h.move p) (h.move q) = sep p q := by
  change len (sub (add h.o (action h (sub p h.o))) (add h.o (action h (sub q h.o)))) = _
  have left (x y : V) : sub (add h.o x) (add h.o y) = sub x y := by
    ext <;> simp [sub,add]
  rw [left,affine,norm_action t,show sub (sub p h.o) (sub q h.o) = sub p q by
    ext <;> simp [sub]]
  rfl

theorem radius (t : UnitTurn h) (p : V) : len (h.move p) ≤ len p + 2 * len h.o := by
  refine (add_le _ _).trans ?_
  change len h.o + len (action h (sub p h.o)) ≤ _
  rw [norm_action t]
  linarith only [sub_le p h.o]

theorem Change.action_error (e : Change a d s h k) (p : V) :
    sep (action h p) (action k p) ≤ (5*d + 2*s) * len p := by
  have dp := nonneg p
  have ds := (abs_nonneg _).trans e.sine
  have hd := (sep_nonneg _ _).trans e.axis
  have small (v : V) : len (cross k.d v) ≤ len v := by
    simpa only [unit_len e.old.unit,one_mul] using cross_le k.d v
  have first : sep (cross h.d p) (cross k.d p) ≤ d*len p := by
    apply (crossed h.d k.d p p).trans
    rw [sep_self,mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_right e.axis dp
  have second : sep (cross h.d (cross h.d p)) (cross k.d (cross k.d p)) ≤ 2*(d*len p) := by
    apply (crossed _ _ _ _).trans
    rw [unit_len e.new.unit,one_mul,two_mul]
    exact add_le_add first (mul_le_mul e.axis (small _) (nonneg _) hd)
  have delta : |1-h.cs-(1-k.cs)| ≤ s := by
    rw [show 1-h.cs-(1-k.cs) = k.cs-h.cs by ring,abs_sub_comm]
    exact e.cosine
  apply (plus _ _ _ _).trans
  rw [sep_self,zero_add]
  apply (plus _ _ _ _).trans
  refine (add_le_add ((scaled _ _ _ _).trans (add_le_add
    (mul_le_mul e.new.sin first (sep_nonneg _ _) zero_le_one)
    (mul_le_mul e.sine (small p) (nonneg _) ds))) ((scaled _ _ _ _).trans (add_le_add
    (mul_le_mul e.new.cos second (sep_nonneg _ _) (by norm_num))
    (mul_le_mul delta ((small _).trans (small p)) (nonneg _) ds)))).trans ?_
  exact le_of_eq (by ring)

theorem Change.step (e : Change a d s h k) (p q : V) :
    sep (h.move p) (k.move q) ≤ sep p q + (2*a + (5*d+2*s)*sep q k.o) := by
  apply (plus _ _ _ _).trans
  have first : sep (action h (sub p h.o)) (action h (sub q k.o)) ≤ sep p q + a := by
    rw [rigid_action e.new]
    exact (minus p q _ _).trans (add_le_add le_rfl e.anchor)
  refine (add_le_add e.anchor ((triangle _ (action h (sub q k.o)) _).trans
    (add_le_add first (e.action_error (sub q k.o))))).trans ?_
  unfold sep
  exact le_of_eq (by ring)

#print axioms Change.step
end SaddleMount.Strip.Positive
end
