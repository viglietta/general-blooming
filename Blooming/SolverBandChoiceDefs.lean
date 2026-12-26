import SolverBandSample
import SolverBandValid

namespace Bridge.Workspace.BandChoice
open FiniteDrawing.FiniteZero Thom Sweep BandSample Set
open scoped Classical
noncomputable section
variable {q : Poly}

abbrev Interval (q : Poly) := {b : Band q // b.lo < b.hi}

def bound (q : Poly) := 2 * natDegree q - 1
def read (q : Poly) := rootAt (bound q) (refinePoly q).coeff
def valid (q : Poly) (i : ℕ) :=
  occupied (bound q) (refinePoly q).coeff
    (Thom.modulus (bound q) (refinePoly q).coeff) i

def accept (b : Interval q) (i : ℕ) :=
  valid q i ∧ read q i ∈ Ioo b.val.lo b.val.hi

def mark (b : Interval q) (j : ℕ) : ℤ :=
  if accept b (SignHash.width (bound q) - j) then 1 else 0

def index (b : Interval q) :=
  SignHash.width (bound q) - lastNZ (mark b) (SignHash.width (bound q))

def point (b : Interval q) := read q (index b)

theorem live (b : Interval q) : q ≠ 0 := by
  intro z
  obtain ⟨w,l,r⟩ := exists_between b.property
  have h := b.val.clear w ⟨l,r⟩
  exact h (by rw [z,Polynomial.eval_zero])

theorem refined_degree (q : Poly) : natDegree (refinePoly q) ≤ bound q :=
  degree le_rfl

theorem exists_sample (b : Interval q) : ∃ i < SignHash.width (bound q), accept b i := by
  obtain ⟨x,hx,_,root⟩ := between (live b) b.val.lo_root b.val.hi_root b.property
  rw [eval_value (refined_degree q)] at root
  refine ⟨_,root_label_lt (bound q) (refinePoly q).coeff x,⟨x,root,rfl⟩,?_⟩
  rwa [read,rootAt_eq (coeff_ne (nonzero (live b)) (refined_degree q)) root rfl]

theorem marked (b : Interval q) (j : ℕ) :
    mark b j ≠ 0 ↔ accept b (SignHash.width (bound q) - j) := by
  by_cases h : accept b (SignHash.width (bound q) - j) <;> simp [mark,h]

theorem selected (b : Interval q) : accept b (index b) := by
  apply (marked b _).mp
  apply lastNZ_exists
  obtain ⟨i,lt,yes⟩ := exists_sample b
  refine ⟨SignHash.width (bound q) - i,Nat.sub_le _ _,(marked b _).mpr ?_⟩
  rwa [Nat.sub_sub_self lt.le]

theorem first (b : Interval q) {i : ℕ} (hi : accept b i) : index b ≤ i := by
  by_cases le : i ≤ SignHash.width (bound q)
  · have m := lastNZ_max (mark b) _ _ (Nat.sub_le (SignHash.width (bound q)) i)
      ((marked b _).mpr (by rwa [Nat.sub_sub_self le]))
    unfold index
    omega
  · exact (Nat.sub_le _ _).trans (not_le.mp le).le

theorem point_mem (b : Interval q) : point b ∈ Ioo b.val.lo b.val.hi := (selected b).2

theorem point_root (b : Interval q) : (refinePoly q).eval (point b) = 0 := by
  rw [eval_value (refined_degree q)]
  exact (rootAt_spec (selected b).1).1

#print axioms point_root
#print axioms first

end
end Bridge.Workspace.BandChoice
