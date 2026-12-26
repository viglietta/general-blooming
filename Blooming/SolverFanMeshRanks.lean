import SolverDeformHub

noncomputable section
namespace TriangleTree.Deform.Marks
open scoped Classical
variable {α : Type}

def prepend (a : α) (f : α → ℕ) (x : α) : ℕ :=
  if x = a then 0 else f x + 1

theorem injective {f : α → ℕ} (a : α) (h : Function.Injective f) :
    Function.Injective (prepend a f) := by
  intro x y e
  unfold prepend at e
  split_ifs at e with l k <;> first | exact l.trans k.symm | exact h (Nat.succ.inj e)

def numbered (a b c d : α) (distinct : Four.distinct (a,b,c,d))
    (f : α → ℕ) (h : Function.Injective f) : Marks α where
  a := a
  b := b
  c := c
  d := d
  t x := prepend a (prepend b (prepend c (prepend d f))) x
  inj _ _ e := injective a (injective b (injective c (injective d h))) (Nat.cast_injective e)
  first := by simp [prepend]
  second := by
    have p : b ≠ a := distinct.1
    simp [prepend,p]
  third := by
    have p : c ≠ a := distinct.2.1
    have q : c ≠ b := distinct.2.2.2.1
    norm_num [prepend,p,q]
  fourth := by
    have p : d ≠ a := distinct.2.2.1
    have q : d ≠ b := distinct.2.2.2.2.1
    have r : d ≠ c := distinct.2.2.2.2.2
    norm_num [prepend,p,q,r]

#print axioms numbered
end TriangleTree.Deform.Marks
