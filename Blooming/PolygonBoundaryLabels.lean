import PolygonBoundaryPanel
import Mathlib.Dynamics.PeriodicPts.Defs

noncomputable section
namespace SaddlePolygon.Boundary.Outline
open SaddleShell (Side Panel Corner Corners cell)
open Function (minimalPeriod)
variable {K : Set Point} (P : Outline K)

def n (i : P.Vertex) := minimalPeriod P.next i - 1

theorem period (i : P.Vertex) : P.n i + 1 = minimalPeriod P.next i := by
  obtain ⟨m,hm⟩ := P.cyclic i (P.prev i)
  have h : Function.IsPeriodicPt P.next (m+1) i := by
    change P.next^[m+1] i = i
    rw [Function.iterate_succ_apply',hm,P.next_prev]
  exact Nat.sub_add_cancel (h.minimalPeriod_pos (Nat.succ_pos m))

abbrev Index (i : P.Vertex) := Fin (P.n i + 1)

def labels (i : P.Vertex) : P.Index i ≃ P.Vertex := by
  apply Equiv.ofBijective (fun j : P.Index i => P.next^[j.val] i)
  constructor
  · intro j k h
    exact Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (show j.val < minimalPeriod P.next i by rw [← P.period]; exact j.isLt)
      (show k.val < minimalPeriod P.next i by rw [← P.period]; exact k.isLt)).mp h)
  · intro k
    obtain ⟨m,hm⟩ := P.cyclic i k
    refine ⟨⟨m % (P.n i+1),Nat.mod_lt _ (Nat.succ_pos _)⟩,?_⟩
    change P.next^[m % (P.n i+1)] i = k
    rw [P.period,Function.iterate_mod_minimalPeriod_eq,hm]

@[simp] theorem labels_zero (i : P.Vertex) : P.labels i 0 = i := rfl

theorem size (i : P.Vertex) : P.n i + 1 = P.verts.card := by
  simpa [Index,Vertex] using Fintype.card_congr (P.labels i)

theorem labels_next (i : P.Vertex) (j : P.Index i) :
    P.labels i (j+1) = P.next (P.labels i j) := by
  change P.next^[(j+1).val] i = P.next (P.next^[j.val] i)
  rw [Fin.val_add,show (1 : P.Index i).val = 1 % (P.n i+1) by rfl,
    Nat.add_mod_mod,congrArg (fun m => (j.val+1) % m) (P.period i),
    Function.iterate_mod_minimalPeriod_eq,
    Function.iterate_succ_apply']

theorem labels_prev (i : P.Vertex) (j : P.Index i) :
    P.labels i (j-1) = P.prev (P.labels i j) := by
  have h := P.labels_next i (j-1)
  rw [sub_add_cancel] at h
  exact (P.prev_next _).symm.trans (congrArg P.prev h.symm)

def namedSide (i : P.Vertex) (shift : P.Vertex → ℝ) (j : P.Index i) := P.side shift (P.labels i j)

variable {μ : ℝ}

def relabel {α β : Type*} {L : β → Side} (e : α ≃ β) {i j : α} {k : β}
    (eq : e j = k) (c : Corner L μ (e i) k) : Corner (fun x => L (e x)) μ i j where
  x := c.x
  y := c.y
  different := fun h => c.different ((congrArg e h).trans eq)
  first := c.first
  second := by rw [eq]; exact c.second
  angle := by rw [eq]; exact c.angle
  margin := fun x ix jx => c.margin (e x) (e.injective.ne ix)
    (fun h => jx (e.injective (eq.trans h)))

def namedCorners (i : P.Vertex) (h : P.Margin μ) (shift : P.Vertex → ℝ) :
    Corners (P.namedSide i shift) μ where
  left j := j-1
  right j := j+1
  distinct j := by
    intro bad
    have u := congrArg (P.labels i) bad
    rw [P.labels_prev,P.labels_next] at u
    exact P.distinct _ u
  l j := relabel (P.labels i) (P.labels_prev i j) ((P.corners h shift).l _)
  r j := relabel (P.labels i) (P.labels_next i j) ((P.corners h shift).r _)

theorem namedPanel (i : P.Vertex) (h : P.Margin μ) (shift : P.Vertex → ℝ)
    (hs : ∀ j, |shift j| ≤ 3*μ^10/μ) : Panel (P.namedSide i shift) μ := by
  let C := P.namedCorners i h shift
  exact ⟨h.small,fun j => hs (P.labels i j),
    fun j => ⟨C.left j,C.right j,C.distinct j,⟨C.l j⟩,⟨C.r j⟩⟩⟩

theorem namedFront (i : P.Vertex) (shift : P.Vertex → ℝ) (z : Point) :
    (z.1,z.2,(0:ℝ)) ∈ cell (P.namedSide i shift) ↔ z ∈ K := by
  rw [← P.front shift]
  constructor
  · intro h
    refine ⟨h.1,fun k => ?_⟩
    obtain ⟨j,rfl⟩ := (P.labels i).surjective k
    exact h.2 j
  · exact fun h => ⟨h.1,fun j => h.2 (P.labels i j)⟩

theorem namedEdge (i : P.Vertex) (h : P.Margin μ) (shift : P.Vertex → ℝ)
    (j : P.Index i) (u : ℝ) :
    (P.namedCorners i h shift).edge j u 0 =
      ((1-u)*(P.labels i j).val.1+u*(P.labels i (j+1)).val.1,
       (1-u)*(P.labels i j).val.2+u*(P.labels i (j+1)).val.2,0) := by
  rw [P.labels_next]
  simp [Corners.edge,Corner.X,Corner.Y,namedCorners,relabel,corners]

#print axioms SaddlePolygon.Boundary.Outline.labels_next
#print axioms SaddlePolygon.Boundary.Outline.namedPanel
#print axioms SaddlePolygon.Boundary.Outline.namedFront
#print axioms SaddlePolygon.Boundary.Outline.namedEdge

end SaddlePolygon.Boundary.Outline
