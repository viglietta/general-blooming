import SolverContactRadiusFormula

namespace FiniteDrawing.FiniteZero.ContactRadius.Form
open Complexity Bridge.Workspace LeanCanny.ETR Set
open SectionTerms (locus)
open Shell (Rounded Packet outer Samples state)
noncomputable section

abbrev Nodes (n : ℕ) (f : Formula) (k : ℕ) := Packet (dim n f) (outer k)
abbrev Links (n : ℕ) (f : Formula) (k : ℕ) := Shell.Pair.Data (dim n f) n k
def source (n : ℕ) (f : Formula) (k : ℕ) := state (dim n f) (outer k) (poly n f)
def links (n : ℕ) (f : Formula) (k : ℕ) :=
  {p | Shell.Pair.good (inside n f) (poly n f) k p}
def point (n : ℕ) (f : Formula) (k : ℕ) (z : Nodes n f k) :=
  Shell.Pair.eye (inside n f) k z
def live (n : ℕ) (f : Formula) (k : ℕ) (z : Nodes n f k) :=
  point n f k z ∈ Signs.accepted n f
def piece (n : ℕ) (f : Formula) (k : ℕ) (z : Nodes n f k) :=
  Signs.shadow n f (point n f k z) ∩ Signs.accepted n f

variable {n k : ℕ} {f : Formula} {z : Nodes n f k} {I J : Type}

def graph (n : ℕ) (f : Formula) (k : ℕ) (u : I → Nodes n f k) (p : J → Links n f k)
    (i j : I) :=
  live n f k (u i) ∧ live n f k (u j) ∧ Shell.adjacent (dim n f) n k (poly n f) u p i j

theorem piece_live (a : f.arity ≤ n) (h : (piece n f k z).Nonempty) :
    live n f k z := by
  obtain ⟨x,⟨w,hw,rfl⟩,allowed⟩ := h
  exact (Signs.truth a hw).mpr allowed

theorem piece_eq (a : f.arity ≤ n) (h : live n f k z) :
    piece n f k z = Signs.shadow n f (point n f k z) :=
  inter_eq_left.mpr (Signs.shadow_allowed a h)

theorem sample_eq (a : f.arity ≤ n) (hz : z ∈ source n f k) :
    Shell.shadow (inside n f) (poly n f) k z = Signs.shadow n f (point n f k z) :=
  shadow_eq a (Shell.base_mem hz).1

variable {u : I → Nodes n f k} {p : J → Links n f k}

theorem pieces (a : f.arity ≤ n) (h : Rounded (inside n f) (poly n f) k)
    (v : Samples (source n f k) u) (w : Samples (links n f k) p) :
    Signs.Pieces n f (fun i => piece n f k (u i)) (graph n f k u p) := by
  constructor
  · intro x hx
    have flatx := flat_mem (Signs.lift_mem a x)
    obtain ⟨i,e⟩ := Shell.sample_cover h v flatx
    rw [sample_eq a (v.valid i),shadow_eq a flatx] at e
    have eq : Layout.project (inside n f) (flat n f (Signs.lift n f x)) = x :=
      congrArg Prod.fst (pair_flat (Signs.lift n f x))
    rw [eq] at e
    exact ⟨i,by rw [piece,e]; exact ⟨Signs.self_mem a x,hx⟩⟩
  · intro i hit
    have t := piece_live a hit
    exact ⟨_,t,piece_eq a t⟩
  · intro i j
    have adj := Shell.adjacent_iff h v w i j
    rw [sample_eq a (v.valid i),sample_eq a (v.valid j)] at adj
    constructor
    · rintro ⟨hi,hj,e⟩
      rw [piece_eq a hi,piece_eq a hj]
      exact adj.mp e
    · intro hit
      obtain ⟨l,r⟩ := Signs.live_contact hit
      have hi := piece_live a l
      have hj := piece_live a r
      rw [piece_eq a hi,piece_eq a hj] at hit
      exact ⟨hi,hj,adj.mpr hit⟩

theorem path_iff [Finite I] (a : f.arity ≤ n) (h : Rounded (inside n f) (poly n f) k)
    (v : Samples (source n f k) u) (w : Samples (links n f k) p) (x y : Fin n → ℝ) :
    JoinedIn (Signs.accepted n f) x y ↔
      ∃ i j, x ∈ piece n f k (u i) ∧ y ∈ piece n f k (u j) ∧
        SingleCut.Reach (graph n f k u p) i j :=
  (pieces a h v w).path_iff a (local_finite n f) x y

#print axioms path_iff
end
end FiniteDrawing.FiniteZero.ContactRadius.Form
