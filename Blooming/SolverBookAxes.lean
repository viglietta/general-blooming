import SolverBookAssigned
import SolverBookChordSet

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 165000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing
variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))

open Attach Deck

variable {δ : ℝ} {P Q X Y : V} {v : Blade I → ℝ} {f g : Face} {θ : ℝ}

open SaddleShell (Placement mix3)

theorem fixed_line {P : Placement} {x y : Pt} (a : P.f x = x) (b : P.f y = y) (s : ℝ) :
    P.f (mix3 x y s) = mix3 x y s := by rw [P.affine,a,b]

theorem press_pin {n i j : ℕ} {E : Type} [Fintype E] (G : Incidence E n) (S : Space r n)
    (d : Side) (l : i < n) (q : j = i ∨ j = i+1) (t : ℝ) :
    let C := G.track S (sign d)
    let P := press d r i (C.slope i/Attach.reach r) t
    P.f (coords (vertex C d r j)) = coords (vertex C d r j) := by
  intro C P
  rw [vertex_eq C d S.toSmall l q]
  exact congrArg coords (roll_fixed (d:=d) (r:=r) (i:=i)
    (a:=C.slope i/Attach.reach r) (t:=t) _)

theorem press_edge {n i : ℕ} {E : Type} [Fintype E] (G : Incidence E n) (S : Space r n)
    (d : Side) (l : i < n) (t s : ℝ) :
    let C := G.track S (sign d)
    let P := press d r i (C.slope i/Attach.reach r) t
    let x := mix3 (coords (vertex C d r i)) (coords (vertex C d r (i+1))) s
    P.f x = x :=
  fixed_line (press_pin G S d l (.inl rfl) t) (press_pin G S d l (.inr rfl) t) s

private theorem hinge_support {a b : V} (h : Backbone r a b) (θ s : ℝ) :
    let x := mix3 (coords a) (coords b) s
    (compose (opened h θ) unaltered).f x = unaltered.f x := by
  have g := fixed a b θ
  exact fixed_line (P:=opened h θ) (x:=coords a) (y:=coords b)
    (congrArg coords g.1) (congrArg coords g.2) s

private theorem fixed_after (P F : Placement) (p : Pt) (h : F.f p = p) :
    (compose P F).f p = (compose P unaltered).f p :=
  congrArg P.f h

variable (v : Blade I → ℝ) (θ : ℝ)

theorem spine_hinge (s : ℝ) :
    let x := mix3 (coords (footL I S)) (coords (footR I T)) s
    (ambient S T v θ (.inl none)).f x = (ambient S T v θ (.inr none)).f x :=
  hinge_support (binding I S T) θ s

theorem row_hinge (i : A I) (s : ℝ) :
    let C := leftChain (K:=I) S
    let k := (orderL I i).val
    let x := mix3 (coords (vertex C .left r k)) (coords (vertex C .left r (k+1))) s
    (ambient S T v θ (.inl (some i))).f x = (ambient S T v θ (.inl none)).f x :=
  fixed_after (opened (binding I S T) θ) (press .left r (orderL I i).val (rowRate S i)
    (v (.inl i))) _ (press_edge (rows I) S .left (orderL I i).isLt (v (.inl i)) s)

theorem col_hinge (j : B I) (s : ℝ) :
    let C := rightChain (K:=I) T
    let k := (orderR I j).val
    let x := mix3 (coords (vertex C .right r k)) (coords (vertex C .right r (k+1))) s
    (ambient S T v θ (.inr (some j))).f x = (ambient S T v θ (.inr none)).f x :=
  press_edge (cols I) T .right (orderR I j).isLt (v (.inr j)) s

#print axioms spine_hinge
#print axioms row_hinge
#print axioms col_hinge
end TriangleTree.Book.Clear
