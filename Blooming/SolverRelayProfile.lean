import SolverRelayCuts
import SolverTriangularSaturation
import SolverContactRadiusBranches
import SolverContactRadiusFine

namespace Bridge.Workspace.Relay
open Complexity FiniteDrawing.FiniteZero Thom Sweep Set
open Triangular
open Triangular.BoxCut (Site)
open Param.Address
noncomputable section
variable {X : Type} (D : Data X)

structure Profile where
  book : Books D
  M : Site D.n → ℕ
  N : Site D.n → ℕ
  c : ∀ b : Site D.n, Fin (D.n b.1) → Polar.Table
  nz : ∀ x, D.p x ≠ 0
  capture : ∀ x, Menu.Captures (book x) (D.p x)
  sat : ∀ x, LocalAxis.Saturated (book x) (fun i => M ⟨x,i⟩)
    (fun i => N ⟨x,i⟩) (fun i => c ⟨x,i⟩)

variable {D}

def site (a : Live D) : Site D.n := ⟨a.val.x,index a⟩

namespace Profile
variable (F : Profile D) (a : Live D)

def rows (i : Fin (D.n a.val.x)) :=
  LocalAxis.axis (F.M (site a)) (F.N (site a)) (F.c (site a) i) (prior a.val)

def Fit (v : ℝ) (z : SpaceAt a) :=
  LocalAxis.Fits (F.M (site a)) (F.N (site a)) (F.rows a) v z

def Nonzero := ∀ i, LocalAxis.Live (F.M (site a)) (F.N (site a)) (F.rows a i)

def Encloses (d : Sweeps D) := Envelope.Fine (d a) (D.p a.val.x) a.val.k
  (F.M (site a)) (F.N (site a)) (F.c (site a))

def Regularity (I : Set ℝ) :=
  Regular (region a.val) (height a) I ∧
  LocalAxis.Stable (F.M (site a)) (F.N (site a)) (F.rows a) I ∧
  LocalAxis.Joint a.val.le (D.P a.val.x) a.val.query.h (prior a.val)
    (F.M (site a)) (F.N (site a)) (F.rows a) I

structure Local (F : Profile D) (a : Live D) : Prop where
  live : F.Nonzero a
  sample : ∀ v, let K := fiber (region a.val) (height a) v
    ∀ x ∈ K, ∃ y ∈ pathComponentIn K x, F.Fit a v y
  bands : ∀ I, IsOpen I → (∀ v ∈ I, ¬admitted F.book a v) → F.Regularity a I

variable {F a} {d : Sweeps D}

theorem covered_at (fine : F.Encloses a d) (nz : F.Nonzero a)
    {t : ℝ} {z : SpaceAt a} (mem : z ∈ fiber (region a.val) (height a) t)
    (fit : F.Fit a t z) : covered d a (fun _ => z) t := by
  refine ⟨⟨mem.1.1,?_⟩,Param.trimmed.mpr ?_⟩
  · rw [height_eq]
    exact mem.2
  intro i
  have before (j : Fin a.val.k) : (D.p a.val.x).eval (prior a.val j) = 0 :=
    a.val.left ⟨j.val,j.isLt.trans_le a.val.le⟩
  exact fine.fixed i (prior a.val) before (nz i) t _ (fit i)

#print axioms covered_at
end Profile
end
end Bridge.Workspace.Relay
