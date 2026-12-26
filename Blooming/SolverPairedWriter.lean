import SolverPairedDecoder

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity ConvexUnfolding SaddleShell FiniteDrawing
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open SaddleKin (V)
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

variable {Ω : Type}

structure Writer (s : Ω → Word) where
  A : Ω → Type
  c : ∀ x, A x → Word
  l : ∀ x, List (A x)
  K : Sigma A → Type
  d : ∀ y, K y → Word
  m : ∀ y, List (K y)
  start : ∀ y, K y → V
  stop : ∀ y, K y → V
  labels : Computes s (fun x => encodeList ((l x).map (c x)))
  corners : Computes (Computes.extend s c) (fun y => encodeList ((m y).map (d y)))
  spatial : VectorData (Computes.extend (Computes.extend s c) d)
    (fun z => start z.1 z.2)
  planar : VectorData (Computes.extend (Computes.extend s c) d)
    (fun z => stop z.1 z.2)

namespace Writer
variable {s : Ω → Word} (W : Writer s)

def sample (y : Sigma W.A) (j : W.K y) : Point × Point :=
  (SaddleKin.coords (W.start y j),SaddleKin.coords (W.stop y j))

def panel (y : Sigma W.A) := (W.m y).map (W.sample y)

def drawing (x : Ω) : Matrix := (W.l x).map (fun i => W.panel ⟨x,i⟩)

theorem machine :
    ∃ u : Word → Word, PolyTime u ∧ ∀ x, ∃ f,
      Physical.Drawing.decodeFile (u (s x)) = some f ∧ decodeRows f = W.drawing x :=
  file_machine (c:=W.c) (l:=W.l) (d:=W.d) (m:=W.m)
    W.start W.stop W.labels W.corners W.spatial W.planar

variable {n : ℕ} {I : SingleCut.Instance n} {B : Model I} {x : Ω}

theorem from_rows {D : Data B.X.layout.Face} (h : B.Presents D)
    (e : Fin (W.l x).length ≃ B.X.layout.Face)
    (rows : ∀ i, (W.panel ⟨x,(W.l x).get i⟩).toFinset = D (e i)) :
    Presented B (W.drawing x) := by
  have len : (W.drawing x).length = (W.l x).length := by simp [drawing]
  refine ⟨D,h,⟨⟨(finCongr len).trans e,?_⟩⟩⟩
  intro i
  change ((W.drawing x)[i.val]).toFinset = D (e (finCongr len i))
  simp only [drawing,List.getElem_map]
  exact rows (finCongr len i)

theorem from_corners (e : Fin (W.l x).length ≃ B.X.layout.Face)
    (rows : ∀ i, (W.panel ⟨x,(W.l x).get i⟩).toFinset = B.corners (e i)) :
    Presented B (W.drawing x) :=
  W.from_rows ⟨fun _ => Finset.Subset.refl _,fun _ _ h =>
    ⟨B.corner_point h,(B.pair.mp h).2⟩⟩ e rows

#print axioms machine
#print axioms from_corners
end Writer
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
