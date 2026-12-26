import GateProblem
import LockFrame

noncomputable section
namespace SmallLock
open ContinuousBlooming.Drawings.Integer
open SaddleShell

structure Form where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Form.eval (f : Form) (x : Point) :=
  f.a*x.1 + f.b*x.2.1 + f.c*x.2.2 + f.d

def volume4 (x y z w : Point) :=
  (y.1 - x.1) * ((z.2.1 - x.2.1) * (w.2.2 - x.2.2) - (z.2.2 - x.2.2) * (w.2.1 - x.2.1)) -
  (y.2.1 - x.2.1) * ((z.1 - x.1) * (w.2.2 - x.2.2) - (z.2.2 - x.2.2) * (w.1 - x.1)) +
  (y.2.2 - x.2.2) * ((z.1 - x.1) * (w.2.1 - x.2.1) - (z.2.1 - x.2.1) * (w.1 - x.1))

structure SepCert {α : Type} (D : FiniteDrawing.Data α) : Prop where
  plane : ∀ i, ∃ f : Form, 0 < f.a^2 + f.b^2 + f.c^2 ∧
    ∀ x ∈ Gate.points D false i, f.eval x = 0
  triple : ∀ i, ∃ x ∈ Gate.points D false i, ∃ y ∈ Gate.points D false i,
    ∃ z ∈ Gate.points D false i, Base.Good x y z
  expose : ∀ i, ∀ x ∈ Gate.points D false i, ∃ f : Form,
    f.eval x = 0 ∧ ∀ y ∈ Gate.points D false i, y ≠ x → 0 < f.eval y
  rigid : ∀ i, ∀ p ∈ D i, ∀ q ∈ D i, sqDist p.1 q.1 = sqDist p.2 q.2
  separate : ∀ (b : Bool) i j, i ≠ j → ∃ f : Form,
    (∀ x ∈ Gate.points D b i, 0 ≤ f.eval x ∧ (f.eval x = 0 → x ∈ Gate.points D b j)) ∧
    (∀ y ∈ Gate.points D b j, f.eval y ≤ 0 ∧ (f.eval y = 0 → y ∈ Gate.points D b i)) ∧
    (b = false → ∃ x ∈ Gate.points D b i, 0 < f.eval x)
  volume : ∀ i j, i ≠ j →
    ∃ x ∈ Gate.points D false i ∪ Gate.points D false j,
    ∃ y ∈ Gate.points D false i ∪ Gate.points D false j,
    ∃ z ∈ Gate.points D false i ∪ Gate.points D false j,
    ∃ w ∈ Gate.points D false i ∪ Gate.points D false j, volume4 x y z w ≠ 0

end SmallLock
end
