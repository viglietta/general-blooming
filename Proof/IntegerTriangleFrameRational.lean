import IntegerTriangleFramePlane
import FlatReconstruct
noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open SaddleShell FiniteDrawing Set
open TriangleTree.SmallTest TriangleTree.SmallTest.Drawing
open Blade.Joint (starts)
open scoped Classical
set_option maxHeartbeats 510000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open SaddleMount.ExplicitNormal (V)
open SaddleMount.EffectivePlane (lift)
open SaddleMount.TrianglePair.Approx
open TriangleTree.Blade.Joint (Corner)
open Development Development.Reader
open Attach.AxisChart
variable {k : ℕ} (I : SingleCut.Instance k)
open SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open Development.Address
variable {Q : Points I} (b : PresentedRows I Q)

theorem all_corners {i : Skin I} {n : V} (a : (indexed I Q i n).Valid Q)
    (v w z : Corner) : SaddleMount.TrianglePair.Face (Q (sewn I i v)) (Q (sewn I i w))
      (Q (sewn I i z)) n := by
  have h : SaddleMount.TrianglePair.Face (Q (sewn I i .apex)) (Q (sewn I i .lo))
    (Q (sewn I i .hi)) n := a.2.2.2
  have e (c : Corner) : dot (Q (sewn I i .apex)) n = dot (Q (sewn I i c)) n := by
    cases c
    · rfl
    · exact h.1.2
    exact h.2.2
  exact ⟨⟨h.1.1,(e v).symm.trans (e w)⟩,⟨h.1.1,(e v).symm.trans (e z)⟩⟩

theorem read_injective {ι α : Type} {P : Patch ι α} {D : Diagram P} {p : α → Point} {f : ι → Face} (h : Reader.Rows D p f) (i : ι) :
    Function.Injective (fun c : Corner => c.get (f i)) := by
  have a := Output.distinct _ (h.proper i)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at a
  intro x y e
  cases x <;> cases y <;> first | rfl | exact (a.1.1 e).elim | exact (a.1.2 e).elim | exact (a.2.1 e).elim | exact (a.1.1 e.symm).elim | exact (a.1.2 e.symm).elim | exact (a.2.1 e.symm).elim

include b in
theorem face_inj (i : Skin I) : Function.Injective (Q ∘ sewn I i) := by
  intro x y e
  have h : locatedAt I Q (sewn I i x) = locatedAt I Q (sewn I i y) :=
    congrArg (backward (system I) ∘ lift) e
  have a (v : Corner) : v.get (triangles I (locatedAt I Q) i) = locatedAt I Q (sewn I i v) := by
    cases v <;> rfl
  exact read_injective b i ((a x).trans (h.trans (a y).symm))

theorem unrolled_rational {Y W : ℝ} (m : Preserved I Q Y W) {n : Skin I → V}
    (a : ∀ i, (indexed I Q i (n i)).Valid Q) (i : Skin I) (v : Corner) :
    ∃ x : V, lift x = developedPoint I b i v := by
  by_cases r : i = (repairedNet I).root
  · rw [developedPoint,r,landing_root]
    exact printed_rational I m _ _
  let j := (repairedNet I).parent i
  have h : (hinges I).step i j := ⟨r,rfl⟩
  obtain ⟨_,_,neq,⟨⟨s,rfl⟩,p,hp⟩,⟨⟨t,rfl⟩,q,hq⟩⟩ := joint I i j h
  obtain ⟨x,u⟩ := unrolled_rational m a j p
  obtain ⟨y,w⟩ := unrolled_rational m a j q
  have ex := u.trans (meets I b hp)
  have ey := w.trans (meets I b hq)
  have ht : Q (sewn I i t) ≠ Q (sewn I i s) :=
    (face_inj I b i).ne (fun e => neq (congrArg (labels I i) e.symm))
  obtain ⟨_,_,z⟩ := SaddleMount.TrianglePair.Flat.third (all_corners I (a i) s t v) ht x y
    (developedPoint I b i v) (ground I b j p x u m) (ground I b j q y w m)
    (unrolled_plane I b m i v)
    (by rw [ey,ex,print_lengths]) (by rw [ex,print_lengths]) (by rw [ey,print_lengths])
  exact ⟨_,z⟩
termination_by (repairedNet I).rank i
decreasing_by all_goals exact (repairedNet I).drops i r

#print axioms unrolled_rational
end TriangleTree.Book.Jacket.Repaired
end


