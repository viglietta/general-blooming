import SolverTriangularMenu
import SolverVectorPad

namespace Bridge.Workspace.Triangular.Menu
open Bridge.GateInit Complexity FiniteDrawing.FiniteZero Thom
open Bridge.Emit (ones)
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {i j : X → ℕ} {v : X → ℝ}
    {z : ∀ x, Fin (i x) → ℝ}

theorem natural (hj : Short s j) : Nonempty (LevelCode s (fun x => (j x : ℝ))) := by
  let A (x : X) (b : ℕ) := if b = 0 then -(j x : ℤ) else 1
  let P (x : X) := fromCoeffs 1 (A x)
  have entries : IntFamily s A := by
    intro Y t x b ctx hb
    apply (ExactInt.cond hb.zero_bit (hj.exactInt.neg.lift x ctx) (ExactInt.const t 1)).change
    intro y
    simp [A]
  have eq (x : X) (a : ℝ) : (P x).eval a = a - (j x : ℝ) := by
    rw [show P x = fromCoeffs 1 (A x) from rfl,fromCoeffs_value]
    simp [value,Finset.sum_range_succ,A,sub_eq_add_neg,add_comm]
  have root (x : X) (a : ℝ) : (P x).eval a = 0 ↔ a = (j x : ℝ) := by rw [eq,sub_eq_zero]
  have nz (x : X) : P x ≠ 0 := by
    intro h
    have bad := (root x ((j x : ℝ)+1)).mp (by rw [h,Polynomial.eval_zero])
    exact (lt_add_of_pos_right _ zero_lt_one).ne' bad
  have list : RootList s P (fun _ => 1) := ⟨PolyAccess.ofCoeffs (f:=A) (Short.const s 1) entries,
    Short.const _ _,nz,fun _ => fromCoeffs_degree _ _⟩
  have test : RootTest s P (fun _ _ => True) := by
    intro Y t x a ctx code _
    simpa using (Space.poly (const_poly [true]) : Space t (fun _ => [true]))
  obtain ⟨a,code,ha⟩ := list.pick (f:=fun _ _ => True) test (fun x => ⟨_,(root x _).mpr rfl,trivial⟩)
  have e : a = fun x => (j x : ℝ) := funext fun x => (root x _).mp (ha x).1
  rwa [← e]

def append {i : ℕ} (z : Fin i → ℝ) (v : ℝ) (l : Fin (i+1)) :=
  if h : l.val < i then z ⟨l.val,h⟩ else v

theorem append_read (hi : Short s i) (hz : VectorRead s z) (V : LevelCode s v) :
    VectorRead (n:=fun x => i x+1) s (fun x => append (z x) (v x)) := by
  intro Y t x l ctx hl
  let p (y : Y) := (l y).val < i (x y)
  let idx (y : Subtype p) : Fin (i (x y.val)) := ⟨(l y.val).val,y.property⟩
  obtain ⟨A⟩ := hz (fun y : Subtype p => x y.val) idx (ctx.pull Subtype.val)
    (hl.pull Subtype.val)
  exact LevelCode.guard (p:=fun y => (l y).val < i (x y)) (V.lift x ctx)
    (hl.lt_bit (hi.lift x ctx)) A

#print axioms natural
#print axioms append_read
end
end Bridge.Workspace.Triangular.Menu
