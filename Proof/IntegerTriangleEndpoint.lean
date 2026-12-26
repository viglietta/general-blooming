import IntegerTrianglePhysical
import IntegerTriangleBudget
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
open Development Development.Reader BridgeMotion
open TriangleTree.Blade.Joint (starts)
open FiniteDrawing (polygon)
open TriangleTree.SmallTest TriangleTree.SmallTest.Drawing
open Output (data)

variable {k : ℕ} {I : SingleCut.Instance k}
    {q : Casing.Site I → Point} {f : Skin I → Face}
    (b : Reader.Rows (disk I) (q ∘ Casing.sew I) f)

def spaced := ∃ η > 0, Gap (range (repairedNet I).corners) (landing b) η

theorem axes (a : spaced b) :
    Drawing.adjacent (data f (Address.terminal b.linkage f)) = (hinges I).adj := by
  obtain ⟨d,l,g⟩ := a
  rw [adj_eq]
  exact funext fun i => funext fun j => propext (physical_iff b l g (no_third I) i j)

theorem pin_name (i : Skin I) {x : Casing.Cut I} (h : x ∈ range (labels I i)) :
    (q (sew I x),landing b x) ∈ data f (Address.terminal b.linkage f) i := by
  obtain ⟨c,rfl⟩ := h
  exact (Drawing.record _ _).mpr ⟨c,Prod.ext (b.reads _ _) (b.developed _ _)⟩

theorem pin_read (i : Skin I) {p : Point × Point}
    (h : p ∈ data f (Address.terminal b.linkage f) i) :
    ∃ x ∈ range (labels I i), (q (sew I x),landing b x) = p := by
  obtain ⟨c,rfl⟩ := (Drawing.record _ _).mp h
  exact ⟨_,⟨c,rfl⟩,Prod.ext (b.reads _ _).symm (b.developed _ _).symm⟩

theorem corner_chain (a : spaced b) {i j : Skin I} {p p' : Point × Point}
    (u : p ∈ data f (Address.terminal b.linkage f) i)
    (v : p' ∈ data f (Address.terminal b.linkage f) j) (e : p.2 = p'.2) :
    p = p' ∧ ReflTransGen (Drawing.attached (data f (Address.terminal b.linkage f)) p) i j := by
  obtain ⟨x,m,rfl⟩ := pin_read b i u
  obtain ⟨y,n,rfl⟩ := pin_read b j v
  obtain ⟨d,pos,g⟩ := a
  have z : x = y := g.vertex pos (mem_range_self i) (mem_range_self j) m n e
  subst y
  refine ⟨rfl,?_⟩
  let F := data f (Address.terminal b.linkage f)
  refine Drawing.walk (T:=Drawing.attached F (q (sew I x),landing b x)) id ?_
    (Repaired.pins I x i j m n)
  intro l r w
  refine ⟨?_,pin_name b l w.2.1,pin_name b r w.2.2⟩
  unfold F
  rw [axes b ⟨_,pos,g⟩]
  exact w.1

theorem flat_intersections (a : spaced b) (i j : Skin I) :
    let F := data f (Address.terminal b.linkage f)
    outline F i ∩ outline F j ⊆ convexHull ℝ (stops F i ∩ stops F j) := by
  obtain ⟨_,h,r⟩ := a
  dsimp only
  rw [outline,outline,stop_eq,stop_eq]
  rw [← closedTriangle,← closedTriangle,exact_intersection b h r]
  apply convexHull_mono
  rintro _ ⟨x,w,rfl⟩
  refine ⟨?_,?_⟩
  · rw [← stop_eq (f:=f)]
    exact ⟨_,pin_name b i w.1,rfl⟩
  rw [← stop_eq (f:=f)]
  exact ⟨_,pin_name b j w.2,rfl⟩

theorem endpoints (a : spaced b)
    (surf : Casing.CertifiedSurface (data f (Address.terminal b.linkage f))) :
    Drawing.Endpoints (data f (Address.terminal b.linkage f)) := by
  have g : Drawing.Genuine (data f (Address.terminal b.linkage f)) := by
    refine ⟨surf.body,surf.three,surf.meet,surf.distinct,surf.genuine,?_,?_,
      flat_intersections b a,?_,?_,fun _ _ _ x _ y e => corner_chain b a x y e⟩
    · refine ⟨b.linkage.placed b.linkage.goal b.linkage.finish,?_⟩
      intro i p k
      obtain ⟨v,rfl⟩ := (Drawing.record _ _).mp k
      cases v <;> rfl
    · obtain ⟨n,c,h,r⟩ := b.planar
      refine ⟨n,c,h,?_⟩
      rintro i _ ⟨p,k,rfl⟩
      obtain ⟨v,rfl⟩ := (Drawing.record _ _).mp k
      exact r _ _
    · rw [axes b a]
      exact (spanning I).1
    rw [axes b a]
    exact (spanning I).2
  refine ⟨g,?_,fun i j h => g.contact h⟩
  intro i
  have l := Blade.Joint.same_lengths (P:=b.linkage.placed b.linkage.goal b.linkage.finish i)
    (b:=f i) rfl
  refine ⟨_,_,start_vertices i,stop_eq i,b.proper i,?_⟩
  rw [Address.terminal,l.size_eq]
  exact b.proper i

theorem retained_endpoints {μ ε : ℝ} {C : Casing I μ}
    (a : SmallTest.Retains C ε) (gen : General q)
    (near : ∀ i, dist (q i) (C.position i) ≤ ε) :
    ∃ h : Reader.Rows (disk I) (q ∘ Casing.sew I) (triangles I q),
      let F := data (triangles I q) (Address.terminal h.linkage (triangles I q))
      spaced h ∧ Drawing.Endpoints F ∧
      (I.canReverse → ∀ rule keep, ExplicitFile.feasible F rule keep) := by
  obtain ⟨ball,⟨d,pos,gap⟩,h,y,z⟩ := a q near
  exact ⟨h,y,endpoints h y (physical_surface I gen ball pos gap _),z⟩

#print axioms endpoints
#print axioms retained_endpoints
end TriangleTree.Book.Jacket.Repaired
end
