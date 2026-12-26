import IntegerTriangleFileArchive
import IntegerTriangleIntegerFile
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
open Growth.Cover Casing
open SaddleMount.TrianglePair.Approx
open SaddleMount.ExplicitNormal
variable {k : ℕ} (I : SingleCut.Instance k)
open FreeNet.Distributed.Twelve.ShellScale.Code
open TriangleTree.SmallTest

def wordMesh (Q : Points I) (n : Skin I → V) : ExplicitFile.Mesh :=
  let q := material I Q
  let x := emit I q n
  let y := write q n (disk I) (x (repairedNet I).root)
  file (Serial.list (Skin I)) x y

variable {Q : Points I} {n : Skin I → V}

theorem assembled (b : PresentedRows I Q)
    (h : ∀ i, (indexed I Q i (n i)).Valid Q)
    (v : level (n (repairedNet I).root))
    (z : ∀ c, (vertical (n (repairedNet I).root) (material I Q (repairedNet I).root c)).2.2 = 0)
    (e : Drawing.Endpoints (Output.data (triangles I (locatedAt I Q)) (unrolled I b)))
    (r : ∀ a s, ExplicitFile.feasible (Output.data (triangles I (locatedAt I Q))
      (unrolled I b)) a s ↔ I.canReverse) : Audited (wordMesh I Q n) I.canReverse := by
  let U := turntable I v
  let f := triangles I (locatedAt I Q)
  let x := emit I (material I Q) n
  let j := (repairedNet I).root
  have a (c : Corner) : lift (x j c) = (placement I v).f (c.get (f j)) :=
    start I (n:=n) v Q j c
  have hv (c : Corner) : (U.f (c.get (f j))).2.2 = 0 := by
    rw [show U.f (c.get (f j)) = lift (x j c) from (a c).symm]
    have w : (x j c).2.2 = 0 := z c
    simp [lift,w]
  exact archive (Serial.list (Skin I)) U f (unrolled I b) x
    (write (material I Q) n (disk I) (x j)) (Address.full I) (start I (n:=n) v Q)
    (development (material I Q) n b (placement I v) (read_faces I h) a)
    (terminal_plane b U hv)
    (@material_proper (Skin I) (Cut I) (repairedNet I) (disk I) (locatedAt I Q ∘ Casing.sew I)
      (triangles I (locatedAt I Q)) b) (unrolled_proper I b) e r

theorem correct (r : Realized I Q)
    (m : ∃ Y W : ℝ, 0 < Y ∧ 0 < W ∧ Preserved I Q Y W)
    (h : ∀ i, (indexed I Q i (n i)).Valid Q) :
    Audited (wordMesh I Q n) I.canReverse := by
  obtain ⟨b,_,e,g⟩ := r
  obtain ⟨_,_,_,_,w⟩ := m
  obtain ⟨l,z⟩ := root_axis I w h
  exact assembled I b h l z e g

theorem word_size (Q : Points I) (n : Skin I → V) :
    (wordMesh I Q n).length = 4 * Fintype.card (Output.Tag I) + 4 := by
  have e := Fintype.card_congr (Equiv.ofBijective _ (Address.full I))
  rw [Fintype.card_fin,Growth.Cover.size] at e
  simp only [wordMesh,file,List.length_map,e]

#print axioms correct
end TriangleTree.Book.Jacket.Repaired.Transfer
end
