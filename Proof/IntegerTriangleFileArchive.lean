import IntegerTriangleFrameArchive
import IntegerTriangleFileRoot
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
open FreeNet.Distributed.Twelve.ShellScale.Code
open SaddleMount.EffectivePlane (lift)
open TriangleTree.Blade.Joint (Corner)
open ExplicitFile (realVec make Mesh common)
open ContinuousBlooming.Drawings
open TriangleTree.SmallTest
open FiniteDrawing

variable {α : Type} (ls : List α) (U : Repaired.Frame) (f g : α → Face)
    (x y : α → Corner → V)

def triple (p q : Corner → V) : List ExplicitFile.Entry :=
  [(p .apex,q .apex),(p .lo,q .lo),(p .hi,q .hi)]

def file := ls.map fun i => triple (x i) (y i)

def matrix := ls.map fun i => Output.row (U.transform (f i)) (U.transform (g i))

theorem decoded (a : U.encodes f x) (b : U.encodes g y) :
    let M := file ls x y
    let T := U.enlarged M
    decodeRows (make M) = matrix ls T f g := by
  intro M T
  rw [decodeRows,(ExplicitFile.writer M).2.2.2]
  have l (i c) : realVec (common M) (x i c) = T.f (c.get (f i)) := U.entry (a i c)
  have h (i c) : realVec (common M) (y i c) = T.f (c.get (g i)) := U.entry (b i c)
  change (file ls x y).map _ = _
  rw [file,List.map_map,matrix]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,List.map_cons,List.map_nil,triple,l,h]
  rfl

theorem reindexed (e : Function.Bijective ls.get) (L : Paired.Matrix) (h : L = matrix ls U f g) :
    Nonempty (Same (Paired.contents L) (U.rows (Output.data f g))) := by
  subst L
  refine ⟨⟨(finCongr (by simp [matrix])).trans (Equiv.ofBijective _ e),?_⟩⟩
  intro i
  unfold Paired.contents
  unfold matrix at i ⊢
  rw [List.get_eq_getElem,List.getElem_map]
  simp only [Frame.rows,Output.data,Output.row,Frame.transform,List.toFinset_cons,List.toFinset_nil,
    Finset.image_insert,Finset.image_empty,Frame.pair]
  rfl

theorem allThree (p : Binary.File) (h : decodeRows p = matrix ls U f g)
    (a : ∀ i, 0 < Spine.size (f i)) (b : ∀ i, 0 < Spine.size (g i)) :
    Output.triangular p := by
  intro l m
  have k : l.map Binary.coords ∈ decodeRows p :=
    List.mem_map_of_mem (f:=List.map Binary.coords) m
  rw [h,matrix,List.mem_map] at k
  obtain ⟨i,_,e⟩ := k
  exact Output.exact_three (U.proper (a _)) (U.proper (b _)) e.symm

theorem archive (e : Function.Bijective ls.get)
    (a : U.encodes f x) (b : U.encodes g y)
    (plane : ∀ i c, (U.f (Corner.get c (g i))).2.2 = 0)
    (u : ∀ i, 0 < Spine.size (f i)) (v : ∀ i, 0 < Spine.size (g i))
    (ep : Drawing.Endpoints (Output.data f g)) {answer : Prop}
    (ans : ∀ r s, ExplicitFile.feasible (Output.data f g) r s ↔ answer) :
    Audited (file ls x y) answer := by
  let M := file ls x y
  let T := U.enlarged M
  let p := make M
  have d : decodeRows p = matrix ls T f g := decoded ls U f g x y a b
  obtain ⟨t⟩ := reindexed ls T f g e _ d
  have z : ∀ i, ∀ q ∈ Drawing.stops (Output.data f g) i, (T.f q).2.2 = 0 := by
    rintro i _ ⟨w,h,rfl⟩
    obtain ⟨c,rfl⟩ := (Drawing.record _ _).mp h
    change (common M:ℝ) * (U.f (Corner.get c (g i))).2.2 = 0
    rw [plane,mul_zero]
  have h (r s) : ExplicitFile.feasible (Paired.contents (decodeRows p)) r s ↔ answer :=
    t.equivalent.trans ((T.equivalent _ r s).trans (ans r s))
  refine ⟨?_,allThree ls T f g p d u v,Frame.reindexEndpoints t (T.endpoints _ ep z),
    fun r s => (Frame.raw M r s).trans (h r s),h⟩
  rw [Integer.code_ofMesh]
  exact (ExplicitFile.writer M).2.1

#print axioms archive
end TriangleTree.Book.Jacket.Repaired.Transfer
end
