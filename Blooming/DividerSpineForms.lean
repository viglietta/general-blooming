import DividerSpineHull
import DividerSpineSides

noncomputable section
namespace FreeNet.Distributed.DividerSpine
open DividerTree (Support)
open SaddlePolygon (Point)
open scoped Classical
set_option maxHeartbeats 900000

variable {q : ℕ} {C D : Chain} {u v : ℝ} {p : Support q} {k : ℕ}

def Form.swap (F : Form) : Form := ⟨F.b,F.a,F.c,Or.symm F.nonzero⟩
def Form.rev (F : Form) : Form := ⟨-F.a,-F.b,-F.c,F.nonzero.imp neg_ne_zero.mpr neg_ne_zero.mpr⟩

theorem Form.swap_val (F : Form) (u v : ℝ) : F.swap.val (u,v) = F.val (v,u) := by
  simp [Form.val,Form.swap,add_comm]

theorem Form.rev_val (F : Form) (x : Point) : F.rev.val x = -F.val x := by
  simp [Form.val,Form.rev]
  ring

abbrev Code (C : Chain) (q : ℕ) := (Fin (C.n+1) ⊕ Fin C.n) ⊕ (Unit ⊕ Fin q)
abbrev Test (C D : Chain) (q : ℕ) := (Code C q ⊕ Code D q) ⊕ Bool

def category (s : Bool) : Code C q → Facet
  | .inl (.inl i) => .rail s i.val
  | .inl (.inr i) => .join s i.val
  | .inr (.inl _) => .rim s
  | .inr (.inr i) => .cut s i.val

def label : Test C D q → Facet
  | .inl (.inl a) => category false a
  | .inl (.inr a) => category true a
  | .inr false => .long
  | .inr true => .bridge

theorem category_inj (s : Bool) : Function.Injective (category (C:=C) (q:=q) s) := by
  rintro ((i|i)|(i|i)) ((j|j)|(j|j)) h <;> simp [category] at h ⊢
  all_goals exact Fin.ext h

def family : Facet → Option Bool
  | .rail s _ | .join s _ | .rim s | .cut s _ => some s
  | _ => none

theorem family_category (s : Bool) (a : Code C q) : family (category s a) = some s := by
  rcases a with (_|_)|(_|_) <;> rfl

theorem label_inj : Function.Injective (label (C:=C) (D:=D) (q:=q)) := by
  rintro ((i|i)|(_|_)) ((j|j)|(_|_)) h <;>
    have e := congrArg family h <;>
    simp only [label,family_category] at h e <;>
    first | rfl | contradiction |
      exact congrArg Sum.inl (congrArg Sum.inl (category_inj _ h)) |
      exact congrArg Sum.inl (congrArg Sum.inr (category_inj _ h))

namespace Cuts
variable (A : Cuts C q)

def divider (i : Fin q) : Form :=
  ⟨slope C.I (A.mark i+1) + C.adjust (A.mark i), -C.T,-C.I (A.mark i+1)-1/2,
    .inr (neg_ne_zero.mpr C.T_pos.ne')⟩

theorem divider_val (i : Fin q) :
    (A.divider i).val (u,v) = A.gap i u v := by
  simp only [divider,Form.val,gap,Chain.cut]
  ring

def line (k : ℕ) : Code C q → Form
  | .inl (.inl i) => ⟨-slope C.I i,C.T,C.I i,.inr C.T_pos.ne'⟩
  | .inl (.inr i) => ⟨-slope C.I i-step C.I i/2,C.T,C.I i+step C.I i/2*C.hi i,
      .inr C.T_pos.ne'⟩
  | .inr (.inl _) => ⟨-C.rise,-C.T,C.rise*C.last-C.finish,.inr (neg_ne_zero.mpr C.T_pos.ne')⟩
  | .inr (.inr i) => if i.val < k then A.divider i else (A.divider i).rev

theorem rail_val (k : ℕ) (i : Fin (C.n+1)) :
    (A.line k (.inl (.inl i))).val (u,v) = C.rail i u - -C.T*v := by
  simp only [line,Form.val,Chain.rail]
  ring

theorem join_val (k : ℕ) (i : Fin C.n) :
    (A.line k (.inl (.inr i))).val (u,v) = C.join i u - -C.T*v := by
  simp only [line,Form.val,Chain.join,Chain.rail]
  ring

theorem rim_val (k : ℕ) (a : Unit) :
    (A.line k (.inr (.inl a))).val (u,v) = -C.T*v - C.rim u := by
  simp only [line,Form.val,Chain.rim]
  ring

theorem part_iff :
    C.side u v ∧ A.layer k u v ↔ ∀ a, 0 ≤ (A.line k a).val (u,v) := by
  constructor
  · rintro ⟨h,g⟩ ((i|i)|(a|i))
    · rw [rail_val,sub_nonneg]
      exact h.1.1 _ (Nat.le_of_lt_succ i.isLt)
    · rw [join_val,sub_nonneg]
      exact h.1.2 _ i.isLt
    · rw [rim_val,sub_nonneg]
      exact h.2
    · simp only [line]
      split
      · rw [divider_val]; exact g.1 _ (by assumption)
      · rw [Form.rev_val,neg_nonneg,divider_val]; exact g.2 _ (by omega)
  · intro g
    refine ⟨⟨⟨fun i hi => ?_,fun i hi => ?_⟩,?_⟩,fun i hi => ?_,fun i hi => ?_⟩
    · exact sub_nonneg.mp ((A.rail_val k ⟨i,by omega⟩) ▸ g (.inl (.inl ⟨i,by omega⟩)))
    · exact sub_nonneg.mp ((A.join_val k ⟨i,hi⟩) ▸ g (.inl (.inr ⟨i,hi⟩)))
    · simpa only [rim_val,sub_nonneg] using g (.inr (.inl ()))
    · simpa only [line,hi,ite_true,divider_val] using g (.inr (.inr i))
    · simpa only [line,ite_eq_right hi.not_gt,Form.rev_val,neg_nonneg,divider_val] using g (.inr (.inr i))

theorem gap_zero {i : Fin q} (e : (A.line k (.inr (.inr i))).val (u,v) = 0) :
    A.gap i u v = 0 := by
  simp only [line] at e
  split at e <;> simpa [Form.rev_val,divider_val] using e

end Cuts

variable (A : Cuts C q) (B : Cuts D q)
def test (p : Support q) : Test C D q → Form
  | .inl (.inl a) => A.line (index false p) a
  | .inl (.inr a) => (B.line (index true p) a).swap
  | .inr false => ⟨C.span,D.span,-C.span*C.lo 0-D.span*C.start,.inl C.span_pos.ne'⟩
  | .inr true => ⟨-1,-1,17/10,.inl (by norm_num)⟩

theorem test_long :
    (test A B p (.inr false)).val (u,v) = C.long D u v := by
  simp only [test,Form.val,Chain.long]
  ring

theorem test_bridge :
    (test A B p (.inr true)).val (u,v) = 17/10-(u+v) := by
  simp only [test,Form.val]
  ring

theorem panel_iff :
    Panel A B p u v ↔ ∀ a, 0 ≤ (test A B p a).val (u,v) := by
  constructor
  · rintro ⟨h,g,d⟩ ((a|a)|(_|_))
    · exact A.part_iff.mp ⟨h.1,g⟩ a
    · rw [test,Form.swap_val]
      exact B.part_iff.mp ⟨h.2.1,d⟩ a
    · rw [test_long]; exact h.2.2.1
    · rw [test_bridge,sub_nonneg]; exact h.2.2.2
  · intro h
    obtain ⟨l,e⟩ := (A.part_iff (k:=index false p) (u:=u) (v:=v)).mpr
      (fun a => h (.inl (.inl a)))
    obtain ⟨r,f⟩ := (B.part_iff (k:=index true p) (u:=v) (v:=u)).mpr
      (fun a => by simpa only [test,Form.swap_val] using h (.inl (.inr a)))
    exact ⟨⟨l,r,by simpa only [test_long] using h (.inr false),
      by simpa only [test_bridge,sub_nonneg] using h (.inr true)⟩,e,f⟩

theorem test_active {a} (h : (test A B p a).val (u,v) = 0) :
    Active A B u v (label a) := by
  rcases a with (a|a)|(_|_)
  · rw [test] at h
    rcases a with (i|i)|(a|i)
    · rw [Cuts.rail_val,sub_eq_zero] at h
      exact ⟨Nat.le_of_lt_succ i.isLt,h.symm⟩
    · rw [Cuts.join_val,sub_eq_zero] at h
      exact ⟨i.isLt,h.symm⟩
    · rw [Cuts.rim_val,sub_eq_zero] at h; exact h
    · exact ⟨i,rfl,A.gap_zero h⟩
  · rw [test,Form.swap_val] at h
    rcases a with (i|i)|(a|i)
    · rw [Cuts.rail_val,sub_eq_zero] at h
      exact ⟨Nat.le_of_lt_succ i.isLt,h.symm⟩
    · rw [Cuts.join_val,sub_eq_zero] at h
      exact ⟨i.isLt,h.symm⟩
    · rw [Cuts.rim_val,sub_eq_zero] at h; exact h
    · exact ⟨i,rfl,B.gap_zero h⟩
  · rw [test_long] at h; exact h
  · rw [test_bridge,sub_eq_zero] at h; exact h.symm

#print axioms label_inj
#print axioms panel_iff
#print axioms test_active
end FreeNet.Distributed.DividerSpine
