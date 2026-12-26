import SolverPairedNeighbors
import SolverShellShiftFlags

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity
open DividerSpine (Sheet)
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

section
variable (A : Sheet) (v : A.outline.Vertex)

def index : A.outline.Index v ≃ A.original.Edge :=
  (A.outline.labels v).trans (Equiv.ofBijective A.number (edge_tag A))

def raw (k : A.original.Edge) := ((index A v).symm k).val

theorem index_read (j : A.outline.Index v) : raw A v (index A v j) = j.val := by
  rw [raw,Equiv.symm_apply_apply]

theorem raw_inj : Function.Injective (raw A v) := by
  intro a b e
  exact (index A v).symm.injective (Fin.ext e)

end

variable {Ω : Type} {s : Ω → Word} {A : Ω → Sheet}
  {v : ∀ x, (A x).outline.Vertex} {k l : ∀ x, (A x).original.Edge}

def Read (s : Ω → Word) (A : Ω → Sheet)
    (v : ∀ x, (A x).outline.Vertex) (k : ∀ x, (A x).original.Edge) :=
  Count s (fun x => raw (A x) (v x) (k x))

theorem Read.same (a : Read s A v k) (b : Read s A v l) : Flag s (fun x => k x = l x) :=
  (Flag.eq a b).iff fun x => (raw_inj (A x) (v x)).eq_iff

theorem Read.atIndex (A : Ω → Sheet) (v : ∀ x, (A x).outline.Vertex)
    (j : ∀ x, (A x).outline.Index (v x)) (h : Count s (fun x => (j x).val)) :
    Read s A v (fun x => index (A x) (v x) (j x)) := by
  unfold Read
  simp only [index_read]
  exact h

theorem Read.lift (a : Read s A v k) {Y : Type} {u : Y → Word}
    (f : Y → Ω) (b : Computes u (fun y => s (f y))) :
    Read u (fun y => A (f y)) (fun y => v (f y)) (fun y => k (f y)) :=
  Computes.lift a f b

theorem Read.line (a : Read s A v k) (c : ChartData s (fun x => (A x).chart))
    (h : ShapeData s (fun x => (A x).outline) v) :
    SideData s (fun x => (A x).original.side (k x)) := by
  have u := line_read (A:=A) c h (fun x => (index (A x) (v x)).symm (k x)) a
  change SideData s (fun x => (A x).original.side
    (index (A x) (v x) ((index (A x) (v x)).symm (k x)))) at u
  simp only [Equiv.apply_symm_apply] at u
  exact u

#print axioms Read.line
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
