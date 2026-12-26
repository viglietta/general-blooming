import GateTriStart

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

theorem sphere_payload (r : Realized I Q)
    (m : ∃ Y W : ℝ, 0 < Y ∧ 0 < W ∧ Preserved I Q Y W)
    (h : ∀ i, (indexed I Q i (n i)).Valid Q)
    (a : Function.Injective (locatedAt I Q)) :
    Integer.Gate.Sphere (Integer.Triangles.solid (payload I Q n)) := by
  have g := (Integer.Triangles.raw_endpoints (ready r m h).2.2.2.1).toGenuine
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
  rw [payload,Integer.embed_ofMesh] at g
  change Integer.Gate.Sphere (Binary.data (ExplicitFile.make M))
  refine Integer.Gate.Tri.sphere_image I (σ:=s.labels.trans t.labels) (T.f.injective.comp a) ?_ g
  intro i
  rw [Drawing.sameStart s,Drawing.sameStart t,T.first]
  dsimp only [f]
  rw [material_names,Set.image_image]
  rfl

#print axioms sphere_payload
end TriangleTree.Book.Jacket.Repaired.Transfer
end
