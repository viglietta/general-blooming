import SolverDeformGap
import SolverDeformAmbient

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped NNReal Classical
open Metric Set
set_option maxHeartbeats 240000

variable {α : Type} [Fintype α] {K : Set (Set α)} {d : ℝ}
  {u v : α → ℝ} {p q : α → Point}

def mesh (K : Set (Set α)) (p : α → Point) : Set Point :=
  {x | ∃ u, Allowed K u ∧ total u = 1 ∧ place p u = x}

def Moves (K : Set (Set α)) (p q : α → Point) (U : Point ≃ₜ Point) : Prop :=
  ∀ u, Allowed K u → total u = 1 → U (place p u) = place q u

theorem Gap.realize (g : Gap K p d) (small : ∀ i, dist (q i) (p i) ≤ d/4) :
    ∃ U, Moves K p q U := by
  have l : ∀ i, ‖(q-p) i‖ ≤ d/4 := by
    simpa only [Pi.sub_apply,← dist_eq_norm] using small
  let W (x : Point) : α → ℝ := if h : x ∈ mesh K p then Classical.choose h else 0
  have spec (x : Point) (h : x ∈ mesh K p) :
      Allowed K (W x) ∧ total (W x) = 1 ∧ place p (W x) = x := by
    dsimp only [W]
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  let D (x : Point) := place (q-p) (W x)
  have lip : LipschitzOnWith (1/2) D (mesh K p) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    obtain ⟨a,b,c⟩ := spec x hx
    obtain ⟨e,f,u⟩ := spec y hy
    have m := g.compare a e (b.trans f.symm) l
    rw [c,u] at m
    simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using m
  obtain ⟨U,h⟩ := ambient lip
  refine ⟨U,fun v a t => ?_⟩
  have e : place p v ∈ mesh K p := ⟨v,a,t,rfl⟩
  obtain ⟨b,c,z⟩ := spec _ e
  have m := g.compare b a (c.trans t.symm) l
  rw [z,dist_self,mul_zero] at m
  have eq : D (place p v) = place (q-p) v := dist_le_zero.mp m
  rw [h _ e,eq,place_movement]
  abel

variable {U : Point ≃ₜ Point}

theorem Moves.image (a : Moves K p q U) : U '' mesh K p = mesh K q := by
  ext x
  constructor
  · rintro ⟨_,⟨u,b,c,rfl⟩,rfl⟩
    exact ⟨u,b,c,(a u b c).symm⟩
  rintro ⟨u,b,c,rfl⟩
  exact ⟨_,⟨u,b,c,rfl⟩,a u b c⟩

#print axioms Gap.realize
#print axioms Moves.image
end TriangleTree.Deform
