import SolverFanChain

noncomputable section
namespace TriangleTree.Blade
open SaddleShell (Point)
open Book.Spine (cont_ip)
variable {U : Type} [TopologicalSpace U] {m : ℕ} {P Q : U → Pose m}

theorem Moving.carry (h : Moving P) (k : Moving Q) {u : U → Point} (v : Continuous u) :
    Continuous fun x => (P x).carry (Q x) (u x) := by
  have a := v.sub k.apex
  exact h.apex.add ((((cont_ip k.e a).smul h.e).add
    ((cont_ip k.n a).smul h.n)).add ((cont_ip k.b a).smul h.b))

theorem Moving.constant (q : Pose m) : Moving (fun _ : U => q) :=
  ⟨continuous_const,continuous_const,fun _ => continuous_const⟩

theorem Moving.static (h : Moving P) (q : Pose m) (u : Point) :
    Continuous fun x => (P x).carry q u :=
  h.carry (Moving.constant q) continuous_const

theorem Moving.cell_open (h : Moving P) (T g : ℝ) :
    IsOpen {x | (P x).cost T g < 10000} :=
  isOpen_lt (h.cost T g) continuous_const

theorem Moving.cell_closed (h : Moving P) (T g : ℝ) :
    IsClosed {x | (P x).cost T g ≤ 10000} :=
  isClosed_le (h.cost T g) continuous_const

theorem Moving.lossPrefix (h : Moving P) (T u : ℝ) (i : ℕ) :
    Continuous fun x => u*(P x).rays.fan.energy T i :=
  continuous_const.mul (h.energy T i)

variable {I : Type} {n : I → ℕ} {C : ∀ i, U → Chain (n i)}

structure Family (C : ∀ i : I, U → Chain (n i)) : Prop where
  faces : ∀ i j, Book.Spine.Moving fun x => ((C i x).face j)

def costs (C : ∀ i : I, U → Chain (n i)) (T g : ℝ) (i : I) (x : U) :=
  (C i x).pose.cost T g

theorem Family.moving (h : Family C) (i : I) : Moving fun x => (C i x).pose :=
  Chain.moving (C i) (fun j => (h.faces i j).apex)
    (fun j => (h.faces i j).lo) (fun j => (h.faces i j).hi)

theorem Family.cont (h : Family C) (T g : ℝ) (i : I) : Continuous (costs C T g i) :=
  (h.moving i).cost T g

theorem Family.below [Finite I] (h : Family C) (T g : ℝ) :
    IsOpen {x | ∀ i, costs C T g i x < 10000} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt (h.cont T g i) continuous_const)

#print axioms Family.cont
#print axioms Moving.carry
end TriangleTree.Blade
