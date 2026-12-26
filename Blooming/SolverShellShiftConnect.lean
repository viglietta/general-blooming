import SolverShellShiftTrail

noncomputable section
namespace FreeNet.Distributed.DividerSpine.Trail
open SaddlePolygon SaddlePolygon.Boundary
set_option maxHeartbeats 300000

variable {K : Set Point} (P : Outline K) {a b : Point} {s : Bool}

theorem connect (ha : a ∈ P.verts) (hb : b ∈ P.verts)
    (different : a ≠ b) (side : ∀ z ∈ K, 0 ≤ turn a b z) : Consecutive P a b := by
  apply P.exposed (P.mem ⟨a,ha⟩) (P.mem ⟨b,hb⟩) different
  intro i
  by_cases u : i.val = a
  · exact .inl u
  by_cases v : i.val = b
  · exact .inr (.inl v)
  exact .inr (.inr (lt_of_le_of_ne (side _ (P.mem i))
    (P.general ha hb i.property different (Ne.symm u) (Ne.symm v)).symm))

theorem ascend (ha : a ∈ P.verts) (hb : b ∈ P.verts)
    (ab : coord s a < coord s b)
    (F : Form) (n : 0 < F.b)
    (fa : F.val (coord s a,coord (!s) a) = 0)
    (fb : F.val (coord s b,coord (!s) b) = 0)
    (g : ∀ z ∈ K, 0 ≤ F.val (coord s z,coord (!s) z)) :
    step P s a b := by
  have ne : a ≠ b := fun e => ab.ne (congrArg (coord s) e)
  cases s
  · apply connect P ha hb ne
    intro z hz
    apply nonneg_of_mul_nonneg_right _ n
    rw [show F.b * turn a b z = _ from F.turn_eq (a:=a) (b:=b) false fa fb z]
    exact mul_nonneg (sub_nonneg.mpr ab.le) (g z hz)
  apply connect P hb ha ne.symm
  intro z hz
  have h := F.swap.turn_eq (a:=a) (b:=b) true
    ((F.swap_val a.1 a.2).trans fa) ((F.swap_val b.1 b.2).trans fb) z
  change -F.b * turn a b z = (coord true b - coord true a) * F.swap.val z at h
  rw [neg_mul,← mul_neg,← flip a z b,← cycle b a z] at h
  apply nonneg_of_mul_nonneg_right _ n
  rw [h]
  have t : F.swap.val z = F.val (z.2,z.1) := F.swap_val _ _
  rw [t]
  exact mul_nonneg (sub_nonneg.mpr ab.le) (g z hz)

theorem descend (ha : a ∈ P.verts) (hb : b ∈ P.verts)
    (ab : coord s b < coord s a)
    (F : Form) (n : F.b < 0)
    (fa : F.val (coord s a,coord (!s) a) = 0)
    (fb : F.val (coord s b,coord (!s) b) = 0)
    (g : ∀ z ∈ K, 0 ≤ F.val (coord s z,coord (!s) z)) :
    step P s a b := by
  have ne : b ≠ a := fun e => ab.ne (congrArg (coord s) e)
  cases s
  · apply connect P ha hb ne.symm
    intro z hz
    apply nonneg_of_mul_nonneg_right _ (neg_pos.mpr n)
    rw [neg_mul,show F.b * turn a b z = _ from F.turn_eq (a:=a) (b:=b) false fa fb z,
      ← neg_mul,neg_sub]
    exact mul_nonneg (sub_nonneg.mpr ab.le) (g z hz)
  apply connect P hb ha ne
  intro z hz
  have h := F.swap.turn_eq (a:=b) (b:=a) true
    ((F.swap_val b.1 b.2).trans fb) ((F.swap_val a.1 a.2).trans fa) z
  change -F.b * turn b a z = (coord true a - coord true b) * F.swap.val z at h
  apply nonneg_of_mul_nonneg_right _ (neg_pos.mpr n)
  rw [h,show F.swap.val z = F.val (z.2,z.1) from F.swap_val _ _]
  exact mul_nonneg (sub_nonneg.mpr ab.le) (g z hz)

#print axioms ascend
#print axioms descend
end FreeNet.Distributed.DividerSpine.Trail
