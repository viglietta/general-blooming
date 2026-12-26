import PrecisionSign
import IntegerTriangleDensity

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired.NumericInput
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity (Word)
open Bridge PairedInteger PairedInteger.Radical
open FiniteDrawing.Compile.Serial (Computes)
open SaddleMount.EffectivePlane SaddleMount.ExplicitNormal
open SaddleMount.TrianglePair.Approx.Quant
open SaddleShell (Point)
open Casing (Site)
open scoped Classical
set_option maxHeartbeats 470000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}


def side (a : ℚ) (p : Point) := p.2.2 / (a:ℝ)
def upright (a b : ℚ) (p : Point) := p.2.1 - (b:ℝ)*side a p
def put (a b x y z : ℚ) : V := (x,b*y+z,a*y)

theorem nearby {a b x y z : ℚ} {p : Point} {t : ℕ} (h : (a:ℝ) ≠ 0)
    (u : |(a:ℝ)| ≤ 1) (v : |(b:ℝ)| ≤ 1)
    (e : |(x:ℝ)-p.1| ≤ step (t+1)) (f : |(y:ℝ)-side a p| ≤ step (t+1))
    (g : |(z:ℝ)-upright a b p| ≤ step (t+1)) :
    dist (lift (put a b x y z)) p ≤ step t := by
  have l : |(a:ℝ)*((y:ℝ)-side a p)| ≤ step (t+1) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) u).trans f
  have j : |(b:ℝ)*((y:ℝ)-side a p)| ≤ step (t+1) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) v).trans f
  rw [mul_sub,side,mul_div_cancel₀ _ h] at l
  have k := (abs_add_le _ _).trans (add_le_add j g)
  rw [halve,add_halves] at k
  rw [show (b:ℝ)*((y:ℝ)-side a p) + ((z:ℝ)-upright a b p) =
    (b:ℝ)*y+z-p.2.1 by unfold upright; ring] at k
  simp only [Prod.dist_eq,Real.dist_eq,lift,put,Rat.cast_add,Rat.cast_mul,max_le_iff]
  exact ⟨e.trans (step_down (by omega)),k,l.trans (step_down (by omega))⟩

def Follows (x : ℝ) (a : ℚ) := (x = 0 → a = 0) ∧ (0 < x → 0 < (a:ℝ))

theorem align {m : ℕ} (J : SingleCut.Instance m) {a b : ℚ}
    (sa : Real.sin (angle J) = (a:ℝ)) (cb : Real.cos (angle J) = (b:ℝ))
    {p : Site J → Point} {x y z : Site J → ℚ}
    {A B X Y U W : ℝ} (l : A < B) (q : 0 < Y) (w : 0 < W) (h : Aligned J p A B X Y U W)
    (o : ∀ i j, (p i).1 < (p j).1 → (x i:ℝ) < (x j:ℝ))
    (u : ∀ i, Follows (side a (p i)) (y i))
    (v : ∀ i, Follows (upright a b (p i)) (z i)) :
    let G := fun i => put a b (x i) (y i) (z i)
    ∃ L H C D K M : ℝ, L < H ∧ 0 < D ∧ 0 < M ∧ Aligned J (lift ∘ G) L H C D K M := by
  let lo := (false,lowID J)
  let hi := (false,highID J)
  let r := (false,westID J)
  let t := (false,eastID J)
  have ne : (a:ℝ) ≠ 0 := sa ▸ (sin_open J).ne'
  have A₁ := u lo
  have A₂ := v lo
  have B₁ := u hi
  have B₂ := v hi
  have C₁ := u r
  have C₂ := v r
  have D₁ := u t
  have D₂ := v t
  simp only [lo,hi,r,t,h.low,h.high,h.east,h.west,upright,side,cb,sa,
    zero_div,mul_div_cancel_left₀ _ ne,mul_zero,sub_zero,sub_self] at A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂
  refine ⟨x lo,x hi,x r,y r,x t,z t,o _ _ ?_,C₁.2 q,D₂.2 w,?_⟩
  · rw [show lo = (false,lowID J) by rfl,show hi = (false,highID J) by rfl,h.low,h.high]
    exact l
  constructor <;> simp only [Function.comp_apply,lift,put,A₁.1 rfl,A₂.1 rfl,B₁.1 rfl,
    B₂.1 rfl,C₂.1 rfl,D₁.1 rfl,lo,hi,r,t,mul_zero,zero_add,add_zero,Rat.cast_zero,
    Rat.cast_mul,sa,cb]

#print axioms align
end TriangleTree.Book.Jacket.Repaired.NumericInput
end
