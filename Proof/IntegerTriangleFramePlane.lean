import IntegerTriangleFrameAxis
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

abbrev PresentedRows (Q : Points I) :=
  Reader.Rows (disk I) (locatedAt I Q ∘ Casing.sew I) (triangles I (locatedAt I Q))

variable {Q : Points I} (b : PresentedRows I Q)

def unrolled (i : Skin I) : Face := Address.terminal b.linkage (triangles I (locatedAt I Q)) i

theorem landing_root :
    unrolled I b (repairedNet I).root = triangles I (locatedAt I Q) (repairedNet I).root := by
  rw [unrolled,Address.terminal,Linkage.root]
  rfl

theorem terminal_proper {ι α : Type} {P : Patch ι α} {D : Diagram P} {p : α → Point}
    {f : ι → Face} (h : Reader.Rows D p f) (i : ι) :
    0 < Spine.size (Address.terminal h.linkage f i) := by
  have l := Blade.Joint.same_lengths (P:=h.linkage.placed h.linkage.goal h.linkage.finish i)
    (b:=f i) rfl
  rw [Address.terminal,l.size_eq]
  exact h.proper i

theorem unrolled_proper (i : Skin I) : 0 < Spine.size (unrolled I b i) :=
  terminal_proper b i

theorem terminal_plane {ι α : Type} {P : Patch ι α} {D : Diagram P} {p : α → Point}
    {f : ι → Face} (h : Reader.Rows D p f) (U : Frame)
    (z : ∀ t : Corner, (U.f (t.get (f P.root))).2.2 = 0) (i : ι) (v : Corner) :
    (U.f (v.get (Address.terminal h.linkage f i))).2.2 = 0 := by
  obtain ⟨n,c,hn,a⟩ := h.planar
  have t (l : Corner) : Spine.ip n (l.get (f P.root)) = c := by
    have m := a P.root l
    rw [Address.terminal,Linkage.root] at m
    exact m
  obtain ⟨w,e⟩ := Blade.Joint.in_shared_plane (h.proper P.root) hn
    (t .apex) (t .lo) (t .hi) (a i v)
  have l : (U.f (f P.root).apex).2.2 = 0 := z .apex
  have u : (U.f (f P.root).lo).2.2 = 0 := z .lo
  have r : (U.f (f P.root).hi).2.2 = 0 := z .hi
  rw [e,Crossing.barycentric,Frame.mix,Frame.mix,Frame.mix]
  simp [mix3,l,u,r]

theorem unrolled_plane {Y W : ℝ} (m : Preserved I Q Y W) (i : Skin I) (v : Corner) :
    ((printed I).f (v.get (unrolled I b i))).2.2 = 0 :=
  terminal_plane b (printed I) (print_root I m) i v

def developedPoint (i : Skin I) (v : Corner) :=
  (printed I).f (v.get (unrolled I b i))

theorem print_lengths (i : Skin I) (v w : Corner) :
    err (developedPoint I b i v) (developedPoint I b i w) =
      (distSq (Q (sewn I i v)) (Q (sewn I i w)) : ℝ) := by
  have d (x y : Point) : err x y = sqDist x y := by
    simp [err,len,inner,sqDist,pow_two]
  have l (x y : V) : sqDist (lift x) (lift y) = (distSq x y : ℝ) := by
    simp [lift,sqDist,distSq,dot,pow_two]
  have t (c : Corner) : c.get (triangles I (locatedAt I Q) i) = locatedAt I Q (sewn I i c) := by
    cases c <;> rfl
  rw [d,developedPoint,developedPoint,printed_sq,unrolled,Address.terminal,v.placed,w.placed,
    Placement.rigid,t,t,← printed_sq I,print_dist,l]

theorem ground (i : Skin I) (v : Corner) (x : V) (e : lift x = developedPoint I b i v)
    {Y W : ℝ} (m : Preserved I Q Y W) : x.2.2 = 0 := by
  have a : (lift x).2.2 = 0 := by rw [e]; exact unrolled_plane I b m _ _
  simpa [lift] using a

theorem meets {i j : Skin I} {v w : Corner} (e : labels I i v = labels I j w) :
    developedPoint I b i v = developedPoint I b j w :=
  congrArg (printed I).f (b.correspondence (i:=i) (j:=j) (v:=v) (w:=w) e)

end TriangleTree.Book.Jacket.Repaired
end


