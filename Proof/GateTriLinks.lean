import GateTriLinksImage
import GateTriReduction

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired.Transfer
open Blade.Joint (Corner)
open SaddleMount.ExplicitNormal (V)
open SaddleMount.EffectivePlane (lift)
open Development Development.Reader
open Growth.Cover Casing
open SaddleMount.TrianglePair.Approx
open ContinuousBlooming.Drawings
open TriangleTree.SmallTest
open FiniteDrawing
open FreeNet.Distributed.Twelve.ShellScale.Code
open scoped Classical
set_option maxHeartbeats 460000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} {I : SingleCut.Instance k} {Q : Points I} {n : Skin I → V}

theorem links_payload (r : Realized I Q)
    (m : ∃ Y W : ℝ, 0 < Y ∧ 0 < W ∧ Preserved I Q Y W)
    (h : ∀ i, (indexed I Q i (n i)).Valid Q)
    (a : Function.Injective (locatedAt I Q)) :
    Integer.Gate.Links (Integer.Triangles.solid (payload I Q n)) := by
  obtain ⟨b,_,_,_⟩ := r
  obtain ⟨_,_,_,_,w⟩ := m
  obtain ⟨v,_⟩ := root_axis I w h
  let U := turntable I v
  let f := triangles I (locatedAt I Q)
  let x := emit I (material I Q) n
  let j := (repairedNet I).root
  have p (c : Corner) : lift (x j c) = (placement I v).f (c.get (f j)) :=
    start I (n:=n) v Q j c
  let ls := Serial.list (Skin I)
  let y := write (material I Q) n (disk I) (x j)
  let M := file ls x y
  let T := U.enlarged M
  have de : decodeRows (ExplicitFile.make M) = matrix ls T f (unrolled I b) :=
    decoded ls U f (unrolled I b) x y (start I (n:=n) v Q)
      (development (material I Q) n b (placement I v) (read_faces I h) p)
  obtain ⟨t⟩ := reindexed ls T f (unrolled I b) (Address.full I) _ de
  obtain ⟨s⟩ := Integer.Triangles.unpack (ExplicitFile.make M)
  rw [Integer.Triangles.solid,payload,Integer.embed_ofMesh]
  change Integer.Gate.Links (Binary.data (ExplicitFile.make M))
  refine Integer.Gate.Tri.links_image I (σ:=s.labels.trans t.labels) (T.f.injective.comp a) ?_
  intro i
  rw [Drawing.sameStart s,Drawing.sameStart t,T.first]
  dsimp only [f]
  rw [material_names,Set.image_image]
  rfl

#print axioms links_payload
end TriangleTree.Book.Jacket.Repaired.Transfer

namespace ContinuousBlooming.Drawings.Integer.Triangles
open TriangleTree TriangleTree.SmallTest
open FiniteDrawing SaddleShell Complexity Bridge
open FreeNet.Distributed.Twelve.ShellScale.Code
open scoped Classical
set_option maxHeartbeats 380000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open TriangleTree.Comparisons

open TriangleTree.Book.Jacket.Repaired
open TriangleTree.Book.Jacket.Repaired.Short.Writer
open FiniteDrawing.Compile.Serial (Computes)

open TriangleTree.Growth.Cover (Skin)
open SaddleMount.ExplicitNormal (V)

theorem with_links :
  ∃ (q : ∀ i : NCLWord.Input, Points i.2) (n : ∀ i : NCLWord.Input, Skin i.2 → V),
    Transfer.Access request (k:=fun i => i.1) (fun i => i.2) q n ∧
    (∀ i, Realized i.2 (q i)) ∧
    (∀ i, ∃ Y W : ℝ, 0 < Y ∧ 0 < W ∧ Preserved i.2 (q i) Y W) ∧
    (∀ i j, (indexed i.2 (q i) j (n i j)).Valid (q i)) ∧
    (∀ i, Gate.Sphere (solid (Transfer.payload i.2 (q i) (n i))) ∧
      Gate.Links (solid (Transfer.payload i.2 (q i) (n i)))) := by
  have h : Computes request (fun i : NCLWord.Input => NCLWord.encode i.2) := Computes.source _
  obtain ⟨q,e,l,r,t⟩ := NumericInput.models (I:=fun i : NCLWord.Input => i.2) h
  let v := fun i : NCLWord.Input =>
    (⟨i.1,i.2,enumeration _,q i,e i,l i,r i⟩ : TriangleTree.Book.Jacket.Repaired.Short.Writer.Source)
  have a : SourceQ request v := ⟨h,fun i => Serial.ordered i.2,fun _ => rfl⟩
  have b := a.source t.vertices t.accuracy t.left t.right
  have u (i) := (v i).correct (t.valid i)
  refine ⟨fun i => (v i).vertex,fun i => (v i).direction,a.table b,
    fun i => (u i).1,fun i => (u i).2.1,fun i => (u i).2.2,?_⟩
  intro i
  have j := (v i).site_injective (t.valid i)
  exact ⟨Transfer.sphere_payload (u i).1 (u i).2.1 (u i).2.2 j,
    Transfer.links_payload (u i).1 (u i).2.1 (u i).2.2 j⟩

theorem links_reduction :
    (∀ r b, TapeSpace.InPSPACE (language r b)) ∧
    ∀ L, TapeSpace.InPSPACE L → ∃ u : Word → Word, PolyTime u ∧
    ∀ w, ∃ (i : NCLWord.Input) (f : File),
      u w = code f ∧ (check (u w)).headD false = true ∧
      FreeNet.Physical.Drawing.decodeFile (u w) = some (embed f) ∧
      (∀ l ∈ f, l.length = 3 ∧ l.Nodup ∧ (l.map Prod.fst).Nodup ∧ (l.map Prod.snd).Nodup ∧
        ∀ p ∈ l, p.2.2.2 = 0) ∧
      f.length = 16 * contacts i.2 + 8 * (Fintype.card (A i.2) + Fintype.card (B i.2)) + 20 ∧
      f.length ≤ 2560 * (FreeNet.Source.Wire.wiring i.2).length + 108852 ∧
      Shape f ∧ Gate.Sphere (solid f) ∧ Gate.Net (solid f) ∧ Gate.Links (solid f) ∧
      Drawing.Endpoints (solid f) ∧ Deform.BoundsBall (⋃ d, polygon (solid f) d) ∧
      (∀ d e, d ≠ e → ¬ PlanarFace (polygon (solid f) d ∪ polygon (solid f) e)) ∧
      (L w ↔ i.2.canReverse) ∧
      ∀ r b, (L w ↔ language r b (u w)) ∧
        (L w ↔ ∃ M : Motion (solid f) r, b = true → M.Strict) := by
  refine ⟨membership,fun L h => ?_⟩
  obtain ⟨q,n,t,r,m,a,sp⟩ := with_links
  obtain ⟨u,p,e⟩ := Transfer.time (I:=fun i : NCLWord.Input => i.2)
    (Computes.source request) t r
  obtain ⟨i,b,d⟩ := TwoRows.signed_hard L h
  refine ⟨fun w => u (request (i w)),polyTime_comp (g:=u) p b,fun w => ?_⟩
  let f := Transfer.payload (i w).2 (q (i w)) (n (i w))
  have y := output_of_certified (i:=i w) (e (i w)) (Transfer.ready (r (i w)) (m (i w)) (a (i w)))
  have g : Shape f := y.shape
  refine ⟨i w,f,y.written,y.syntax_ok,y.decoded,?_,y.count.trans (exact_count (i w).2),
    y.count.trans_le (linear_bound (i w).2),g,(sp (i w)).1,Gate.net_of_genuine g.endpoints.toGenuine,(sp (i w)).2,
    g.endpoints,g.ball,g.different,d w,
    fun r b => ⟨(d w).trans (y.correct r b).1,(d w).trans (y.correct r b).2⟩⟩
  intro l hl
  obtain ⟨v,s,c,z⟩ := g.rows l hl
  exact ⟨v,s,c,z,Transfer.horizontal_payload (r (i w)) (m (i w)) (a (i w)) l hl⟩

#print axioms links_reduction
end ContinuousBlooming.Drawings.Integer.Triangles
end
