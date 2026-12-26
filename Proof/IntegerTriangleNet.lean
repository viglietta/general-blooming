import IntegerTriangleReference
import SolverSmallRows
noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open Set Relation Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open Clear.Order.Layout (Tile)
open Blade.Joint (Corner)
open SaddleShell SaddleMount.TrianglePair.Flip
open TriangleTree.Deform
open scoped Classical
set_option maxHeartbeats 390000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Development Development.Reader
variable {k : ℕ} (I : SingleCut.Instance k)

theorem sewn_injective (i : Skin I) : Function.Injective (sewn I i) := by
  rcases i with t|⟨p,j⟩
  · rw [same_cover]
    exact site_inj I _
  change Function.Injective (sewn I (Rim.strip p j))
  cases h : switchSide I p
  · rw [sewn,unchanged I h]
    exact site_inj I _
  rw [funext (switched_pair I ⟨p,h⟩ j)]
  exact pairIDs_inj _ ((rimIDs_inj I p).comp (exchange_inj true)) _

theorem label_triplet (i : Skin I) : triangle (range (labels I i)) := by
  let f := labels I i
  have p : Function.Injective f := fun _ _ h => sewn_injective I i (congrArg (sew I) h)
  refine ⟨f .apex,f .lo,f .hi,p.ne (by intro e; cases e),
    p.ne (by intro e; cases e),p.ne (by intro e; cases e),?_⟩
  ext x
  constructor
  · rintro ⟨c,rfl⟩
    cases c
    · exact .inl rfl
    · exact .inr (.inl rfl)
    exact .inr (.inr rfl)
  rintro (rfl|rfl|rfl)
  · exact ⟨.apex,rfl⟩
  · exact ⟨.lo,rfl⟩
  exact ⟨.hi,rfl⟩

theorem diagram_frame :
    Growth.Frame (hinges I) (fun i => range (labels I i)) := by
  refine ⟨label_triplet I,?_,joint I⟩
  intro x
  obtain ⟨i,h⟩ := (fits I).frame.uses (reverseCut I x)
  exact ⟨i,(corner_image I i).symm ▸
    (show x ∈ reverseCut I '' (patch I).corners i from ⟨_,h,reverse_twice I x⟩)⟩

def repairedNet : Patch (Skin I) (Casing.Cut I) :=
  (diagram_frame I).patch (Rim.Fit.vertex_count (census I)).le

def disk : Diagram (repairedNet I) :=
  Diagram.ofFrame (diagram_frame I) (Rim.Fit.vertex_count (census I)).le (labels I)
    (fun _ => rfl)

theorem repaired_cover :
    Covered (range (repairedNet I).corners) (Repaired.complex I) (sew I) := by
  rintro _ ⟨i,rfl⟩
  refine ⟨_,⟨i,rfl⟩,?_⟩
  rintro _ ⟨j,rfl⟩
  exact ⟨j,rfl⟩

def triangles (p : Casing.Site I → Point) (i : Skin I) : Face :=
  ⟨p (sewn I i .apex),p (sewn I i .lo),p (sewn I i .hi)⟩

theorem source_rows {p : Casing.Site I → Point} {d : ℝ}
    (l : 0 < d) (g : Gap (Repaired.complex I) p d) :
    Reader.Rows (disk I) (p ∘ Casing.sew I) (triangles I p) := by
  refine ⟨?_,?_⟩
  · intro i c
    cases c <;> rfl
  intro i
  have t := sewn_injective I i
  refine SmallTest.face_proper (i:=sewn I i .apex) (j:=sewn I i .lo)
    (k:=sewn I i .hi) (t.ne ?_) (t.ne ?_) (t.ne ?_) l g
    (show range (sewn I i) ∈ Repaired.complex I from ⟨i,rfl⟩)
    ⟨.apex,rfl⟩ ⟨.lo,rfl⟩ ⟨.hi,rfl⟩ <;> intro h <;> cases h

theorem nominal_rows {μ : ℝ} (C : Casing I μ) (a : C.Closed) :
    Reader.Rows (disk I) (C.position ∘ Casing.sew I) (triangles I C.position) := by
  obtain ⟨_,d,g⟩ := (nominal I C a).2
  exact source_rows I d g

#print axioms disk
#print axioms nominal_rows
end TriangleTree.Book.Jacket.Repaired
end
