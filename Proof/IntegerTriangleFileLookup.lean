import IntegerTriangleFileRoot
import SolverBookReaderLookup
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
open Set
open TriangleTree.SmallTest
open Blade.Joint (starts)
open FanSample.Deck (vertices)

variable {ι α : Type} {P : Growth.Patch ι α} {D : Diagram P}
    {p : α → Point} {f : ι → Face} (r : Reader.Rows D p f)

theorem corner_mem (f : Face) (c : Corner) : c.get f ∈ vertices f := by
  cases c <;> simp [vertices,Corner.get]

theorem corner_list {i : ι} {x : Point} (h : x ∈ vertices (f i)) : ∃ c : Corner, c.get (f i) = x := by
  rcases h with rfl|rfl|rfl
  · exact ⟨.apex,rfl⟩
  · exact ⟨.lo,rfl⟩
  exact ⟨.hi,rfl⟩

theorem full {a b : Set Point} (p : Growth.triangle a) (q : Growth.triangle b) (h : a ⊆ b) :
    a = b := by
  obtain ⟨u,v,w,s,t,z,rfl⟩ := p
  obtain ⟨i,j,k,l,m,n,rfl⟩ := q
  let x : Finset Point := {u,v,w}
  let y : Finset Point := {i,j,k}
  have e : x ⊆ y := by simpa [x,y,Finset.subset_iff,Set.subset_def] using h
  have f := Finset.eq_of_subset_of_card_le e
    (by simp [x,y,s,t,z,l,m,n])
  simpa [x,y] using congrArg (fun a : Finset Point => (a : Set Point)) f

include r in
theorem compare {g : ι → Face} (s : Drawing.Endpoints (Output.data f g))
    (i : ι) (c d : Corner) :
    let j := Diagram.base P.toRooted i
    D.id i c = D.id j d ↔ c.get (f i) = d.get (f j) := by
  intro j
  constructor
  · intro h
    rw [r.reads,r.reads,h]
  intro h
  by_cases e : i = j
  · rw [← e] at h ⊢
    exact congrArg _ (read_injective r i h)
  have match_id (m l : Corner) (z : D.id i m = D.id j l) :
      m.get (f i) = l.get (f j) := by rw [r.reads,r.reads,z]
  have shared := D.paired i
  obtain ⟨a,rfl⟩ := (D.lower i).surjective c
  cases a
  · exfalso
    apply e
    apply s.distinct
    apply full (s.three i) (s.three j)
    rw [Drawing.start_vertices,Drawing.start_vertices]
    intro x hx
    obtain ⟨v,rfl⟩ := corner_list hx
    obtain ⟨v,rfl⟩ := (D.lower i).surjective v
    cases v
    · rw [h]; exact corner_mem _ _
    · rw [match_id _ _ shared.1]; exact corner_mem _ _
    rw [match_id _ _ shared.2]; exact corner_mem _ _
  · have f₀ := read_injective r j ((match_id _ _ shared.1).symm.trans h)
    exact shared.1.trans (congrArg _ f₀)
  have f₀ := read_injective r j ((match_id _ _ shared.2).symm.trans h)
  exact shared.2.trans (congrArg _ f₀)

def grid (q : ι → Corner → V) (i j : ι) : Reader.Matrix :=
  fun z => decide (q i z.1 = q j z.2)

open Growth.Cover
variable {k : ℕ} (I : SingleCut.Instance k) {Q : Points I}

theorem chart_matrix (b : PresentedRows I Q) {g : Skin I → Face}
    (s : Drawing.Endpoints (Output.data (triangles I (locatedAt I Q)) g)) (i : Skin I) :
    (disk I).tests i = grid (material I Q) i (Diagram.base (hinges I) i) := by
  let j := Diagram.base (hinges I) i
  funext z
  have h (i : Skin I) (c : Corner) :
      c.get (triangles I (locatedAt I Q) i) = locatedAt I Q (sewn I i c) := by
    cases c <;> rfl
  have l : (disk I).id i z.1 = (disk I).id j z.2 ↔
      material I Q i z.1 = material I Q j z.2 := by
    constructor
    · intro y
      exact congrArg (Q ∘ Casing.sew I) y
    intro y
    apply (compare b s i z.1 z.2).mpr
    rw [h,h]
    exact congrArg (Attach.AxisChart.backward (system I) ∘ lift) y
  apply Bool.eq_iff_iff.mpr
  simp only [Diagram.tests,Reader.grid,grid,decide_eq_true_eq]
  exact l

end TriangleTree.Book.Jacket.Repaired.Transfer
end
