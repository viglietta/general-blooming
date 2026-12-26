import IntegerTriangleHard
import StripArchiveTable
import StripPositiveReader
noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open FiniteDrawing
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {μ t : ℝ}
  {T : Tree (Tile J) μ t}

open TriangleTree.Book.Jacket.Repaired (Frame)
open ContinuousBlooming.Drawings.Integer (File embed code language)
open ContinuousBlooming.Drawings.Integer.Triangles (solid)

open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open ContinuousBlooming.Drawings.Integer (check check_spec membership)
open ContinuousBlooming.Drawings.Integer.Triangles (read_code)
open TriangleTree.SmallTest (request)

def Supply : Prop :=
  ∃ j l : NCLWord.Input → ℕ, Tally request j ∧ ∀ x, Table x.2 (j x) (l x)

theorem reduction (t : Supply) :
    ∃ u : Word → Word, PolyTime u ∧
    ∀ i : NCLWord.Input, ∃ f : File, u (NCLWord.encode i.2) = code f ∧ Output i.2 f := by
  obtain ⟨j,l,u,T⟩ := t
  have h : Start request (fun i : NCLWord.Input => i.2) := Computes.source _
  obtain ⟨f,p,e⟩ := Table.mesh_cost h u T
  exact ⟨f,p,fun i => ⟨_,e i,(T i).result⟩⟩

theorem machine (t : Supply) (L : Language) (h : TapeSpace.InPSPACE L) :
    ∃ u : Word → Word, PolyTime u ∧
    ∀ w, ∃ (i : NCLWord.Input) (f : File),
      u w = code f ∧ (check (u w)).headD false = true ∧
      FreeNet.Physical.Drawing.decodeFile (u w) = some (embed f) ∧
      (∀ c ∈ f, 3 ≤ c.length ∧ c.length ≤ 12 ∧ Unique c ∧ ∀ v ∈ c, v.2.2.2 = 0) ∧
      f.length ≤ 14 * (1 + 2*groups i.2 + Fintype.card (Blade i.2)) ∧
      Certified f ∧ Corners f ∧ (L w ↔ i.2.canReverse) ∧
      ∀ r b, (L w ↔ language r b (u w)) ∧
        (L w ↔ ∃ M : Motion (solid f) r, b = true → M.Strict) := by
  obtain ⟨u,p,a⟩ := reduction t
  obtain ⟨i,q,j⟩ := TwoRows.signed_hard L h
  refine ⟨fun w => u (request (i w)),polyTime_comp (g:=u) p q,fun w => ?_⟩
  obtain ⟨f,c,d⟩ := a (i w)
  refine ⟨i w,f,c,?_⟩
  change u (request (i w)) = code f at c
  simp only [c]
  refine ⟨(check_spec _).mpr ⟨f,rfl⟩,d.decoded,?_,d.size,d.shape,d.corners,j w,fun r b => ?_⟩
  · intro l v
    have g := d.shape.rows l v
    exact ⟨g.1,g.2,d.distinct l v,d.shape.height l v⟩
  have e := (j w).trans (d.answer r b).symm
  exact ⟨e,e.trans (read_code f r b)⟩

theorem hard_on_valid (t : Supply) (r : ContactPolicy) (b : Bool) (L : Language)
    (h : ∀ f, Certified f → (L (code f) ↔ ∃ M : Motion (solid f) r, b = true → M.Strict)) :
    ∀ A, TapeSpace.InPSPACE A → PolyRed A L := by
  intro A ha
  obtain ⟨u,p,k⟩ := machine t A ha
  refine ⟨u,p,fun w => ?_⟩
  obtain ⟨_,f,c,_,_,_,_,g,_,_,m⟩ := k w
  rw [c]
  exact (m r b).2.trans (h f g).symm

#print axioms reduction
#print axioms machine
#print axioms hard_on_valid
end PairedInteger.Strip.Topology
end
