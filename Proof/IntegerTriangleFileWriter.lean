import IntegerTriangleFileTime
import SolverTriangularSerialOrdered
noncomputable section
namespace TriangleTree.Book.Jacket.Repaired.Transfer
open SaddleShell (Point Placement sqDist)
open Blade.Joint (Corner)
open SaddleMount.ExplicitNormal
open SaddleMount.EffectivePlane (lift)
open Development Development.Reader
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open PairedInteger Complexity
open FiniteDrawing.Compile.Serial (Computes)
open FreeNet.Distributed.Twelve.ShellScale.Code
open Growth.Cover
open ContinuousBlooming.Drawings
variable {X : Type} {s : X → Word}
open SaddleMount.TrianglePair.Approx
open Bridge
open TriangleTree.SmallTest

variable {k : X → ℕ} {I : ∀ x, SingleCut.Instance (k x)}
    {q : ∀ x, Points (I x)} {n : ∀ x, Skin (I x) → V}

abbrev Access (s : X → Word) (I : ∀ x, SingleCut.Instance (k x))
    (q : ∀ x, Points (I x)) (n : ∀ x, Skin (I x) → V) :=
  Table s (Address.names I) (fun x => material (I x) (q x)) n

def payload (I : SingleCut.Instance k') (q : Points I) (n : Skin I → V) :=
  Integer.ofMesh (wordMesh I q n)

theorem coincident (r : ∀ x, Realized (I x) (q x)) :
    Match (P:=fun x => repairedNet (I x)) (fun x => disk (I x))
      (fun x => material (I x) (q x)) := by
  intro x i
  obtain ⟨b,_,e,_⟩ := r x
  exact chart_matrix (I x) b e i

theorem time (h : Computes s (fun x => NCLWord.encode (I x)))
    (t : Access s I q n) (r : ∀ x, Realized (I x) (q x)) :
    Computes s (fun x => Integer.code (payload (I x) (q x) (n x))) := by
  have o := fun x => Serial.ordered (I x)
  have j : Computes s (fun x => Address.names I x (repairedNet (I x)).root) :=
    (Computes.const s [false,false,false,false,true,false,false]).change (fun x => (root_name _).symm)
  exact report_time (ι:=fun x => Skin (I x)) (α:=fun x => Casing.Cut (I x))
    (P:=fun x => repairedNet (I x)) (D:=fun x => disk (I x))
    (c:=Address.names I) (q:=fun x => material (I x) (q x)) (n:=n)
    (ls:=fun x => Serial.list (Skin (I x)))
    (Address.skin_list h o).words (Address.hinges h o) (Address.routes h o) j t (coincident r)

def Certified (I : SingleCut.Instance k') (f : Integer.File) :=
  f.length = 4 * Fintype.card (Output.Tag I) + 4 ∧
  FreeNet.Physical.Drawing.decodeFile (Integer.code f) = some (Integer.embed f) ∧
  Output.triangular (Integer.embed f) ∧
  Drawing.Endpoints (Paired.contents (decodeRows (Integer.embed f))) ∧
  (∀ r s, Integer.language r s (Integer.code f) ↔ I.canReverse) ∧
  (∀ r s, ExplicitFile.feasible (Paired.contents (decodeRows (Integer.embed f))) r s ↔ I.canReverse)

theorem ready {I : SingleCut.Instance k'} {q : Points I} {n : Skin I → V}
    (r : Realized I q) (m : ∃ Y W : ℝ, 0 < Y ∧ 0 < W ∧ Preserved I q Y W)
    (a : ∀ i, (indexed I q i (n i)).Valid q) :
    Certified I (payload I q n) := by
  refine ⟨?_,?_⟩
  · simpa [payload,Integer.ofMesh] using word_size I q n
  unfold payload
  rw [Integer.embed_ofMesh]
  exact correct I r m a

theorem writer (h : Computes s (fun x => NCLWord.encode (I x)))
    (t : Access s I q n) (r : ∀ x, Realized (I x) (q x))
    (m : ∀ x, ∃ Y W : ℝ, 0 < Y ∧ 0 < W ∧ Preserved (I x) (q x) Y W)
    (a : ∀ x i, (indexed (I x) (q x) i (n x i)).Valid (q x)) :
    ∃ u : Word → Word, PolyTime u ∧ ∀ x, ∃ f : Integer.File,
      u (s x) = Integer.code f ∧ Certified (I x) f := by
  obtain ⟨u,hp,e⟩ := time h t r
  exact ⟨u,hp,fun x => ⟨_,e x,ready (r x) (m x) (a x)⟩⟩

#print axioms time
#print axioms writer
end TriangleTree.Book.Jacket.Repaired.Transfer
end
