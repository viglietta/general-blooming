import SolverShellShiftEmit
import CompileContext

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open BitGrid Complexity Physical
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 250000

def Scalar {X : Type} (s : X → Word) (f : X → ℝ) : Prop :=
  ∃ v : X → Formula, Computes s (fun x => (v x).code) ∧ ∀ x, (v x).eval = f x

namespace Scalar
variable {X Y : Type} {s : X → Word} {u : Y → Word} {f g : X → ℝ}

theorem change (a : Scalar s f) (e : ∀ x, f x = g x) : Scalar s g :=
  (funext e) ▸ a

theorem lift (a : Scalar s f) (v : Y → X) (b : Computes u (fun y => s (v y))) :
    Scalar u (fun y => f (v y)) := by
  obtain ⟨m,h,e⟩ := a
  exact ⟨fun y => m (v y),h.lift v b,fun y => e (v y)⟩

theorem written {v : Word → Formula} (a : Written v) (s : X → Word) :
    Scalar s (fun x => (v (s x)).eval) :=
  ⟨fun x => v (s x),⟨_,a,fun _ => rfl⟩,fun _ => rfl⟩

theorem fixed (s : X → Word) {c : ℝ} {k : ℕ} (h : Height k c) :
    Scalar s (fun _ => c) := by
  obtain ⟨v,e,_⟩ := Enc.lit_aux h
  exact ⟨fun _ => v,Computes.const s _,fun _ => e⟩

theorem zero (s : X → Word) : Scalar s (fun _ => 0) := fixed s Height.zero
theorem one (s : X → Word) : Scalar s (fun _ => 1) := fixed s Height.one
theorem numeral (s : X → Word) (n : ℕ) [n.AtLeastTwo] :
    Scalar s (fun _ => OfNat.ofNat n) := fixed s (Height.numeral n)

theorem node (o : Op) (a : Scalar s f) (b : Scalar s g) :
    Scalar s (fun x => applyOp (f x) (g x) o) := by
  obtain ⟨m,h,e⟩ := a
  obtain ⟨n,k,d⟩ := b
  refine ⟨fun x => Formula.node o (m x) (n x),
    (Computes.const s [true,o.1,o.2.1,o.2.2]).cat (h.pair k),fun x => ?_⟩
  simp only [Formula.eval,e,d]

theorem add (a : Scalar s f) (b : Scalar s g) : Scalar s (fun x => f x + g x) :=
  node (false,false,false) a b

theorem sub (a : Scalar s f) (b : Scalar s g) : Scalar s (fun x => f x - g x) :=
  node (false,false,true) a b

theorem mul (a : Scalar s f) (b : Scalar s g) : Scalar s (fun x => f x * g x) :=
  node (false,true,false) a b

theorem div (a : Scalar s f) (b : Scalar s g) : Scalar s (fun x => f x / g x) :=
  node (false,true,true) a b

theorem sqrt (a : Scalar s f) : Scalar s (fun x => Real.sqrt (f x)) :=
  node (true,false,false) a (one s)

theorem neg (a : Scalar s f) : Scalar s (fun x => -f x) :=
  node (true,false,true) a (one s)

theorem pow (a : Scalar s f) (n : ℕ) : Scalar s (fun x => f x ^ n) := by
  induction n with
  | zero => exact (one s).change fun _ => (pow_zero _).symm
  | succ n ih => exact (a.mul ih).change fun _ => (mul_comm _ _).trans (pow_succ _ n).symm

theorem choose {p : X → Word} (h : Computes s p) (a : Scalar s f) (b : Scalar s g) :
    Scalar s (fun x => if (p x).headD false then f x else g x) := by
  obtain ⟨m,h₁,e⟩ := a
  obtain ⟨n,h₂,d⟩ := b
  refine ⟨fun x => if (p x).headD false then m x else n x,?_,?_⟩
  · apply (h.choose h₁ h₂).change
    intro x
    dsimp only
    split <;> rfl
  · intro x
    dsimp only
    split
    · exact e x
    · exact d x

#print axioms node
#print axioms choose
end Scalar
end FreeNet.Distributed.Twelve.ShellScale.Code
