import SolverRowBoundDegree
import SolverAssembleBuild

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity ConvexUnfolding SaddleShell SaddleShell.DividerMotion FiniteDrawing
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512

namespace RowBound

def Small : Prop :=
  ∃ (Z : Layout) (W : Writer source), ∀ i, Certificate (model Z i) (W.drawing i)

theorem Small.build (h : Small) : Build := by
  obtain ⟨Z,W,t⟩ := h
  exact Build.of_source W (Z:=Z) (fun i => (t i).presented)

end RowBound

theorem Writer.certified {Ω : Type} {s : Ω → Word} (W : Writer s)
    {n : ℕ} {I : SingleCut.Instance n} {B : Model I} {x : Ω}
    (e : Fin (W.l x).length ≃ B.X.layout.Face)
    (rows : ∀ i, RowBound.Exact B (e i) (W.panel ⟨x,(W.l x).get i⟩)) :
    RowBound.Certificate B (W.drawing x) := by
  have len : (W.drawing x).length = (W.l x).length := by simp [Writer.drawing]
  refine ⟨(finCongr len).trans e,fun i => ?_⟩
  change RowBound.Exact B (e (finCongr len i)) ((W.drawing x)[i.val])
  simp only [Writer.drawing,List.getElem_map]
  exact rows (finCongr len i)

theorem RowBound.by_rows {Z : Layout}
    (c : ∀ i, Faces Z i → Word) (l : ∀ i, List (Faces Z i))
    (d : ∀ y, Keys Z y → Word) (m : ∀ y, List (Keys Z y))
    (full : ∀ y : Sigma (Faces Z), RowBound.Exact (model Z y.1) ((model Z y.1).X.names y.2)
      ((m y).map fun j => (start (model Z y.1) y.2 j,stop (model Z y.1) y.2 j)))
    (perm : ∀ i, Function.Bijective (l i).get)
    (labels : Computes source (fun i => encodeList ((l i).map (c i))))
    (corners : Computes (Computes.extend source c) (fun y => encodeList
      ((m y).map (d y))))
    (p : VectorData (Computes.extend (Computes.extend source c) d) initial)
    (q : VectorData (Computes.extend (Computes.extend source c) d) finalPos) :
    RowBound.Small := by
  let W : Writer source := ⟨Faces Z,c,l,Keys Z,d,m,
    fun y j => initial (Z:=Z) ⟨y,j⟩,fun y j => finalPos (Z:=Z) ⟨y,j⟩,
    labels,corners,p,q⟩
  refine ⟨Z,W,fun i => ?_⟩
  let e := (Equiv.ofBijective _ (perm i)).trans (model Z i).X.names
  exact W.certified (B:=model Z i) (x:=i) e (fun j => full ⟨i,(l i).get j⟩)

namespace Enumeration
variable {Z : Layout} (N : Plan Z)

theorem small_assembled (cost : Each source N)
    (p : VectorData (ticket N) (initial (Z:=Z)))
    (q : VectorData (ticket N) (finalPos (Z:=Z))) : RowBound.Small := by
  have src : Computes source (fun x : SourceInput => Bridge.NCLWord.encode x.2) :=
    Computes.source source
  exact RowBound.by_rows (Z:=Z) (labels N) (fun x => (N x).all) (corner N)
    (fun y => (N y.1).entries y.2) (fun y => (N y.1).exact_pairs y.2)
    (fun x => (N x).get) (cost.write src) (words N) p q

#print axioms small_assembled
end Enumeration
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
