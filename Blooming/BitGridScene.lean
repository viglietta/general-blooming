import BitGridRoot

namespace FreeNet.BitGrid
open SaddlePolygon SaddlePolygon.Boundary
noncomputable section

inductive Coord | x | y | ox | oy | oz | sx | sy | sz
  deriving DecidableEq, Fintype

def plane (p : Point) (y : Bool) : ℝ := if y then p.2 else p.1
def cardCost (t : ℕ) := t*10 + ((2*(t+1))*2 + t*(6*t+4)*8)
def coordCost (t : ℕ) := moveCost (maxCost t) (ptCost (maxCost t))
def exponent (t : ℕ) := cardCost t * coordCost t

variable {E F : Type} [Fintype E] [Fintype F] (G : Network E F) (j₀ : F)
variable (A : ∀ i : Pin E F, Outline (onLeaf G j₀ i))

abbrev Labels := (Pin E F × Field) ⊕ ((Root.poly E F).Vertex × Bool) ⊕
  ((Σ i, (A i).Vertex) × Coord)

def render (a : E → Bool) (i : Pin E F) (p : Point) : Coord → ℝ
  | .x => p.1
  | .y => p.2
  | .ox => (original i p.1 p.2).x
  | .oy => (original i p.1 p.2).y
  | .oz => (original i p.1 p.2).z
  | .sx => (moved ((rig E F).angles (G.start a)) i p.1 p.2).x
  | .sy => (moved ((rig E F).angles (G.start a)) i p.1 p.2).y
  | .sz => (moved ((rig E F).angles (G.start a)) i p.1 p.2).z

def scene (a : E → Bool) : Labels G j₀ A → ℝ
  | .inl p => orbit G a p
  | .inr (.inl (v,y)) => plane v.val y
  | .inr (.inr (⟨i,j⟩,c)) => render G a i j.val c

theorem scene_size : Fintype.card (Labels G j₀ A) ≤ cardCost (count E F) := by
  have leaves : Fintype.card (Σ i, (A i).Vertex) ≤ count E F*(6*count E F+4) := by
    rw [Fintype.card_sigma]
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => outline_size G j₀ i (A i))
    simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,pin_count] using h
  have rootCard : Fintype.card (Root.poly E F).Vertex = 2*(count E F+1) := by
    simpa only [Outline.Vertex,Fintype.card_coe,pin_count] using Root.card E F
  have f : Fintype.card Field = 10 := by decide
  have c : Fintype.card Coord = 8 := by decide
  simp only [Labels,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    rootCard,f,c,cardCost,count] at *
  omega

theorem scene_height (a : E → Bool) (z : Labels G j₀ A) :
    Height (coordCost (count E F)) (scene G j₀ A a z) := by
  have sm : ptCost (cost E F) ≤ coordCost (count E F) := by
    unfold cost coordCost moveCost
    omega
  rcases z with p|⟨v,y⟩|⟨⟨i,j⟩,c⟩
  · exact (orbit_height G a p).mono (by unfold orbitCost coordCost moveCost; omega)
  · have t := root_height (Root.poly E F) v
    cases y
    · exact t.1.mono sm
    · exact t.2.mono sm
  have h := outline_height G j₀ i (A i) j
  have o := (original_height i h.1 h.2).mono
    (show embedCost (cost E F) (ptCost (cost E F)) ≤ coordCost (count E F) by
      unfold embedCost cost coordCost moveCost; omega)
  have s := moved_height G a i h.1 h.2
  cases c
  · exact h.1.mono sm
  · exact h.2.mono sm
  · exact o.1
  · exact o.2.1
  · exact o.2.2
  · exact s.1
  · exact s.2.1
  · exact s.2.2

theorem scene_grid (a : E → Bool) : Grid (scene G j₀ A a) (exponent (count E F)) := by
  obtain ⟨d,pos,h,p⟩ := common (scene_height G j₀ A a)
  have e := Nat.mul_le_mul_right (coordCost (count E F)) (scene_size G j₀ A)
  refine ⟨d,pos,h.trans (Nat.pow_le_pow_right (by decide) e),fun z => ?_⟩
  obtain ⟨m,b,v⟩ := p z
  exact ⟨m,b.trans (pow_le_pow_right₀ (by decide) e),v⟩

end
end FreeNet.BitGrid
#print axioms FreeNet.BitGrid.scene_grid
