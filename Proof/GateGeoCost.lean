import GateGeo
import GridTimeList
import CompilePivot
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open Complexity FiniteDrawing SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096

open PairedInteger FiniteDrawing.Compile
open ConvexUnfolding
variable {X Y : Type} {s : X → Word} {t : Y → Word} {p q : X → Prop}

def Can (s : X → Word) (p : X → Prop) := Computes s (fun x => [decide (p x)])

namespace Can

theorem change (a : Can s p) (h : ∀ x, p x ↔ q x) : Can s q := by
  rw [show q = p by funext x;exact propext (h x).symm]
  exact a

theorem lift (a : Can s p) {g : Y → X} (u : Computes t (fun y => s (g y))) :
    Can t (fun y => p (g y)) := Computes.lift a g u

theorem both (a : Can s p) (b : Can s q) : Can s (fun x => p x ∧ q x) := by
  apply Computes.change (Computes.combine a b (fun u v => [u.headD false && v.headD false])
    (fun h k => Bridge.GateInit.bool_poly (· && ·) h k))
  intro x
  simp

theorem no (a : Can s p) : Can s (fun x => ¬p x) := by
  apply Computes.change (Computes.map a (Bridge.GateInit.map_poly Bool.not polyTime_id))
  intro x
  simp

theorem either (a : Can s p) (b : Can s q) : Can s (fun x => p x ∨ q x) :=
  (a.no.both b.no).no.change fun _ => by tauto

theorem imp (a : Can s p) (b : Can s q) : Can s (fun x => p x → q x) :=
  (a.both b.no).no.change fun _ => by tauto

theorem fixed (s : X → Word) (r : Prop) : Can s (fun _ => r) := Computes.const s _

theorem indices {n : X → ℕ} (h : Tally s n) (P : ∀ x, Fin (n x) → Prop)
    (u : Can (Computes.extend s (Computes.num (n:=n))) (fun y => P y.1 y.2)) :
    Can s (fun x => ∀ i, P x i) := by
  let f := fun x i => if decide (P x i) then ([]:Word) else [false]
  have k : Computes (Computes.extend s (Computes.num (n:=n))) (fun y => f y.1 y.2) :=
    Computes.choose u (Computes.const _ []) (Computes.const _ [false])
  have l := Computes.many f h.range k
  apply Computes.change (l.combine (Computes.const s []) (fun a b => [decide (a=b)])
    (fun i j => Bridge.GateInit.eq_poly i j))
  intro x
  simp [List.flatMap_eq_nil_iff,f]

end Can

def RealQ (s : X → Word) (f : X → ℝ) :=
  ∃ a : X → ℚ, Q s a ∧ ∀ x, f x = (a x:ℝ)

namespace RealQ
variable {f g : X → ℝ}
theorem lift (h : RealQ s f) {u : Y → X} (a : Computes t (fun y => s (u y))) :
    RealQ t (fun y => f (u y)) := by
  obtain ⟨b,p,k⟩ := h
  exact ⟨_,p.lift u a,fun y => k _⟩

theorem change (h : RealQ s f) (a : ∀ x, f x = g x) : RealQ s g :=
  (funext a) ▸ h

theorem const (s : X → Word) (a : ℚ) : RealQ s (fun _ => (a:ℝ)) :=
  ⟨_,Q.const s a,fun _ => rfl⟩

theorem zero (s : X → Word) : RealQ s (fun _ => 0) := (const s 0).change fun _ => by simp
theorem one (s : X → Word) : RealQ s (fun _ => 1) := (const s 1).change fun _ => by simp

theorem neg (h : RealQ s f) : RealQ s (fun x => -f x) := by
  obtain ⟨a,p,k⟩ := h
  exact ⟨_,p.neg,fun x => by simp [k]⟩

theorem add (h : RealQ s f) (j : RealQ s g) : RealQ s (fun x => f x + g x) := by
  obtain ⟨a,p,k⟩ := h
  obtain ⟨b,l,d⟩ := j
  exact ⟨_,p.add l,fun x => by simp [k,d]⟩

theorem sub (h : RealQ s f) (j : RealQ s g) : RealQ s (fun x => f x - g x) := by
  obtain ⟨a,p,k⟩ := h
  obtain ⟨b,l,d⟩ := j
  exact ⟨_,p.sub l,fun x => by simp [k,d]⟩

theorem mul (h : RealQ s f) (j : RealQ s g) : RealQ s (fun x => f x * g x) := by
  obtain ⟨a,p,k⟩ := h
  obtain ⟨b,l,d⟩ := j
  exact ⟨_,p.mul l,fun x => by simp [k,d]⟩

theorem div (h : RealQ s f) (j : RealQ s g) : RealQ s (fun x => f x / g x) := by
  obtain ⟨a,p,k⟩ := h
  obtain ⟨b,l,d⟩ := j
  exact ⟨_,p.div l,fun x => by simp [k,d]⟩

theorem eq (h : RealQ s f) (j : RealQ s g) : Can s (fun x => f x = g x) := by
  obtain ⟨a,p,k⟩ := h
  obtain ⟨b,l,d⟩ := j
  apply Computes.change (p.eq l)
  intro x
  simp [k,d]

theorem lt (h : RealQ s f) (j : RealQ s g) : Can s (fun x => f x < g x) := by
  obtain ⟨a,p,k⟩ := h
  obtain ⟨b,l,d⟩ := j
  apply Computes.change (p.lt l)
  intro x
  simp [k,d]

theorem le (h : RealQ s f) (j : RealQ s g) : Can s (fun x => f x ≤ g x) := by
  obtain ⟨a,p,k⟩ := h
  obtain ⟨b,l,d⟩ := j
  apply Computes.change (p.le l)
  intro x
  simp [k,d]

theorem pow (h : RealQ s f) (n : ℕ) : RealQ s (fun x => f x ^ n) := by
  obtain ⟨a,p,k⟩ := h
  exact ⟨_,p.pow n,fun x => by simp [k]⟩

theorem sum {ι : Type} (l : Finset ι) {v : X → ι → ℝ} (h : ∀ i, RealQ s (fun x => v x i)) :
    RealQ s (fun x => ∑ i ∈ l, v x i) := by
  induction l using Finset.induction_on with
  | empty => simpa using zero s
  | @insert a l e ih => simpa [e] using (h a).add ih

end RealQ

def Row {k : ℕ} (s : X → Word) (w : X → Env k) :=
  ∀ i, RealQ s (fun x => w x i)

variable {k : ℕ} {v w : X → Env k}

theorem Row.lift (h : Row s v) {u : Y → X} (a : Computes t (fun y => s (u y))) :
    Row t (fun y => v (u y)) := fun i => (h i).lift a

theorem Row.neg (h : Row s v) : Row s (fun x => -(v x)) := fun i => (h i).neg
theorem Row.dot (h : Row s v) (g : Row s w) :
    RealQ s (fun x => Compile.dot (v x) (w x)) :=
  RealQ.sum _ (v:=fun x i => v x i * w x i) (fun i => (h i).mul (g i))

#print axioms Can.indices
end ContinuousBlooming.Drawings.Integer.Gate
end
