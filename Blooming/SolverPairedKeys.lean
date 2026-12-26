import DividerMotionCorners

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open SaddleShell SaddleShell.DividerMotion Set
set_option maxHeartbeats 400000

variable {μ t : ℝ} {A : Plate μ t}

def bit (u : Bool) : ℝ := if u then 1 else 0
theorem bit_in (u : Bool) : bit u ∈ UnitRange := by cases u <;> simp [bit,UnitRange]
theorem bit_choice (u : Bool) : bit u = 0 ∨ bit u = 1 := by cases u <;> simp [bit]

inductive Key : A.Face → Type where
  | front (j : A.Edge) : Key .front
  | back (j : A.Edge) : Key .back
  | strip (j : A.Edge) (h : 0 < (A.K j).shift) (u p : Bool) : Key (.strip j h)

namespace Key
variable {l : A.Face}

def edge : {l : A.Face} → Key l → A.Edge
  | _,.front j => j
  | _,.back j => j
  | _,.strip j _ _ _ => j

def along : {l : A.Face} → Key l → Bool
  | _,.front _ => false
  | _,.back _ => false
  | _,.strip _ _ u _ => u

def high : {l : A.Face} → Key l → Bool
  | _,.front _ => false
  | _,.back _ => true
  | _,.strip _ _ _ p => p

variable (K : Key l) (C : Corners A.K μ)
def pos := C.edge K.edge (bit K.along) (bit K.high)

theorem region : K.pos C ∈ l.region := by
  have q := C.edge_on A.F K.edge (bit_in K.along) (bit_in K.high)
  cases K
  · exact ⟨q.1,rfl⟩
  · exact ⟨q.1,rfl⟩
  · exact q

def material := (l.on_iff.mp (K.region C)).choose

theorem on : (K.material C).on l := (l.on_iff.mp (K.region C)).choose_spec.1

theorem position : (K.material C).pos = K.pos C :=
  (l.on_iff.mp (K.region C)).choose_spec.2

theorem start : (K.material C).openAt 1 = A.physical (K.pos C) := by
  rw [Plate.Mark.start,K.position]
  rfl

theorem vertex (S : Panel.Sized A.K μ t) :
    (K.material C).openAt 1 ∈ vertices l.polygon := by
  rw [K.start]
  exact Plate.mark_corner S C K.edge (bit_choice K.along) (bit_choice K.high)
    l ⟨K.pos C,K.region C,rfl⟩

private theorem base (S : Panel.Sized A.K μ t)
    (hl : ∀ i, C.left i = i-1) (hr : ∀ i, C.right i = i+1)
    (l : A.Face) {p : ℝ} (hp : p = 0 ∨ p = 1)
    (e : l.region = {P | P ∈ cell A.K ∧ P.2.2 = p}) :
    vertices l.polygon = Set.range (fun j => A.physical (C.edge j 0 p)) := by
  rw [Plate.base_vertices S C l hp e]
  let f (j : A.Edge) := A.physical (C.edge j 0 p)
  change Set.range f ∪ Set.range (fun j : A.Edge => A.physical (C.edge j 1 p)) =
    Set.range f
  apply Subset.antisymm _ (fun _ h => Or.inl h)
  rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
  · exact ⟨j,rfl⟩
  have hh : p ∈ UnitRange := by rcases hp with rfl|rfl <;> simp [UnitRange]
  have h0 : (0:ℝ) ∈ UnitRange := bit_in false
  have h1 : (1:ℝ) ∈ UnitRange := bit_in true
  refine ⟨j+1,congrArg A.physical ?_⟩
  exact (C.edge_contacts A.F (i:=j+1) (j:=j) h0 h1 hh).mpr
    (.inr ⟨.inl ⟨by rw [hl,add_sub_cancel_right],rfl⟩,.inr ⟨(hr _).symm,rfl⟩⟩)

theorem vertices_eq (S : Panel.Sized A.K μ t)
    (hl : ∀ i, C.left i = i-1) (hr : ∀ i, C.right i = i+1) (l : A.Face) :
    vertices l.polygon = Set.range (fun k : Key l => (k.material C).openAt 1) := by
  apply Subset.antisymm _ (by rintro _ ⟨k,rfl⟩; exact k.vertex C S)
  intro P h
  cases l with
  | front =>
    rw [base C S hl hr _ (.inl (rfl : (0:ℝ) = 0)) rfl] at h
    obtain ⟨j,rfl⟩ := h
    exact ⟨.front j,start _ _⟩
  | back =>
    rw [base C S hl hr _ (.inr (rfl : (1:ℝ) = 1)) rfl] at h
    obtain ⟨j,rfl⟩ := h
    exact ⟨.back j,start _ _⟩
  | strip j hj =>
    have e := Plate.strip_hull S C j hj
    dsimp only at e
    rw [e] at h
    have m := SparseSides.extremal_mem h
    simp only [mem_insert_iff,mem_singleton_iff] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact ⟨.strip j hj false false,start _ _⟩
    · exact ⟨.strip j hj false true,start _ _⟩
    · exact ⟨.strip j hj true false,start _ _⟩
    · exact ⟨.strip j hj true true,start _ _⟩

#print axioms vertex
#print axioms vertices_eq
end Key
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
