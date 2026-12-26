import SolverShellShiftRational

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Rational
open BitGrid DividerSpine SaddlePolygon SaddlePolygon.Boundary
open scoped Classical
set_option maxHeartbeats 900000

variable {a : ℕ} {K : Set Point} {J : Type}

def FormCost (a : ℕ) (L : Form) : Prop := Height a L.a ∧ Height a L.b ∧ Height a L.c

theorem frontier_line (F : J → Form) (P : Outline K) (cv : Convex ℝ K)
    (hit : ∀ x ∈ K, x ∉ interior K → ∃ i, (F i).val x = 0)
    (good : ∀ i, ∀ x ∈ K, 0 ≤ (F i).val x) (i : P.Vertex) :
    ∃ j, (F j).val i.val = 0 ∧ (F j).val (P.next i).val = 0 := by
  let z := (1/2:ℝ) • i.val + (1/2:ℝ) • (P.next i).val
  have a := P.mem i
  have b := P.mem (P.next i)
  have st : (1/2:ℝ)+1/2=1 := by norm_num
  have h : z ∈ K := cv a b (by norm_num) (by norm_num) st
  have e : turn i.val (P.next i).val z = 0 := by
    unfold z; rw [turn_mix st,turn1,turn2]; ring
  obtain ⟨j,hj⟩ := hit z h (edge_boundary P i z e)
  unfold z at hj
  rw [Form.along _ st] at hj
  exact ⟨j,by linarith only [hj,good j _ a,good j _ b],
    by linarith only [hj,good j _ a,good j _ b]⟩

theorem parallel_pass {F G : Form} {x y : Point}
    (f : F.val x = 0) (g : G.val x = 0) (u : G.val y = 0)
    (e : F.a*G.b - F.b*G.a = 0) : F.val y = 0 := by
  unfold Form.val at f g u ⊢
  rcases G.nonzero with z|z
  · apply mul_left_cancel₀ z
    linear_combination G.a*f + F.a*u - F.a*g - (y.2-x.2)*e
  · apply mul_left_cancel₀ z
    linear_combination G.b*f + F.b*u - F.b*g + (y.1-x.1)*e

theorem meet_cost {F G : Form} {x : Point} (aF : FormCost a F) (aG : FormCost a G)
    (f : F.val x = 0) (g : G.val x = 0) (e : F.a*G.b - F.b*G.a ≠ 0) :
    Height (8*a+2) x.1 ∧ Height (8*a+2) x.2 := by
  unfold Form.val at f g
  have u : x.1 = (F.b*G.c-F.c*G.b)/(F.a*G.b-F.b*G.a) := by
    rw [eq_div_iff e]
    linear_combination G.b*f - F.b*g
  have v : x.2 = (F.c*G.a-F.a*G.c)/(F.a*G.b-F.b*G.a) := by
    rw [eq_div_iff e]
    linear_combination F.a*g - G.a*f
  obtain ⟨x₁,x₂,x₃⟩ := aF
  obtain ⟨y₁,y₂,y₃⟩ := aG
  have d := (x₁.mul y₂).sub (x₂.mul y₁)
  rw [u,v]
  exact ⟨(((x₂.mul y₃).sub (x₃.mul y₂)).div d).mono (by omega),
    (((x₃.mul y₁).sub (x₁.mul y₃)).div d).mono (by omega)⟩

theorem outline_cost (F : J → Form) (P : Outline K) (cv : Convex ℝ K)
    (hit : ∀ x ∈ K, x ∉ interior K → ∃ i, (F i).val x = 0)
    (good : ∀ i, ∀ x ∈ K, 0 ≤ (F i).val x)
    (cost : ∀ j, FormCost a (F j)) (i : P.Vertex) :
    Height (8*a+2) i.val.1 ∧ Height (8*a+2) i.val.2 := by
  obtain ⟨l,q,u⟩ := frontier_line F P cv hit good (P.prev i)
  obtain ⟨m,v,w⟩ := frontier_line F P cv hit good i
  rw [P.next_prev] at u
  apply meet_cost (cost l) (cost m) u v
  intro e
  have g := parallel_pass u v w e
  have z := (P.edge_prev i).support (P.next i) (P.distinct i) (P.edge_next i).diff
  exact z.ne' ((F l).collinear q u g)

#print axioms outline_cost
end FreeNet.Distributed.Twelve.ShellScale.Rational
