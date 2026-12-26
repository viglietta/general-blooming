import IntegerTriangleFrameSpace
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

namespace Frame
open FanSample.Deck (vertices)
variable (U : Frame) {α : Type} (D : Data α)

theorem inter (s t : Set Point) : U.f '' s ∩ U.f '' t = U.f '' (s ∩ t) := by
  ext z
  constructor
  · rintro ⟨⟨v,h,rfl⟩,w,k,e⟩
    exact ⟨v,⟨h,U.f.injective e ▸ k⟩,rfl⟩
  rintro ⟨v,⟨h,k⟩,rfl⟩
  exact ⟨mem_image_of_mem _ h,mem_image_of_mem _ k⟩

theorem joins (i j : α) : Drawing.adjacent (U.rows D) i j ↔ Drawing.adjacent D i j := by
  rw [Drawing.adjacent,Drawing.adjacent,flat,flat]
  apply and_congr_right
  intro _
  unfold Growth.edge
  rw [U.inter]
  constructor
  · rintro ⟨_,_,n,⟨v,h,rfl⟩,⟨w,k,rfl⟩⟩
    exact ⟨v,w,fun e => n (congrArg U.f e),h,k⟩
  rintro ⟨v,w,n,h,k⟩
  exact ⟨_,_,U.f.injective.ne n,mem_image_of_mem _ h,mem_image_of_mem _ k⟩

theorem genuine (g : Genuine D) (z : ∀ i, ∀ x ∈ stops D i, (U.f x).2.2 = 0) :
    Genuine (U.rows D) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [body,← image_iUnion]
    exact g.ball.map U.f
  · intro i
    obtain ⟨x,y,w,a,b,c,e⟩ := g.three i
    rw [first,e]
    exact ⟨_,_,_,U.f.injective.ne a,U.f.injective.ne b,U.f.injective.ne c,by simp⟩
  · intro i j
    rw [body,body,first,first,U.inter,U.inter,← U.blend.hull]
    exact image_mono (g.original _ _)
  · intro i j h
    rw [first,first] at h
    apply g.distinct
    ext v

    constructor
    · intro a
      have b := mem_image_of_mem U.f a
      rw [h] at b
      obtain ⟨u,c,e⟩ := b
      exact U.f.injective e ▸ c
    intro a
    have b := mem_image_of_mem U.f a
    rw [← h] at b
    obtain ⟨u,c,e⟩ := b
    exact U.f.injective e ▸ c
  · intro i j n
    obtain ⟨v,a,w,b,x,c,y,d,e⟩ := g.noncoplanar i j n
    rw [first,first]
    exact ⟨_,mem_image_of_mem _ a,_,mem_image_of_mem _ b,_,mem_image_of_mem _ c,_,
      mem_image_of_mem _ d,U.volume_preserved e⟩
  · obtain ⟨P,h⟩ := g.rigid
    refine ⟨fun i => U.moved (P i),?_⟩
    intro i p a
    obtain ⟨x,b,rfl⟩ := Finset.mem_image.mp a
    simp only [moved,pair,Function.comp_apply,Homeomorph.symm_apply_apply,h _ _ b]
  · refine ⟨(0,0,1),0,by norm_num [Spine.sq,Spine.ip],?_⟩
    intro i p a
    rw [last] at a
    obtain ⟨x,h,rfl⟩ := a
    simp [Spine.ip,z i x h]
  · intro i j
    rw [flat,flat,last,last,U.inter,U.inter,← U.blend.hull]
    exact image_mono (g.developed _ _)
  · intro i j
    exact Drawing.walk (T:=Drawing.adjacent (U.rows D)) id (fun e => (U.joins D _ _).mpr e) (g.connected i j)
  · intro s a
    exact g.acyclic s (fun i => (U.joins D _ _).mp (a i))
  intro i j p a q b e
  obtain ⟨x,h,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨y,k,rfl⟩ := Finset.mem_image.mp b
  obtain ⟨w,u⟩ := g.pins i j x h y k (U.f.injective e)
  refine ⟨congrArg U.pair w,Drawing.walk (T:=Drawing.attached (U.rows D) (U.pair x)) id ?_ u⟩
  intro l m f
  exact ⟨(U.joins D _ _).mpr f.1,Finset.mem_image_of_mem _ f.2.1,Finset.mem_image_of_mem _ f.2.2⟩

theorem endpoints (g : Endpoints D) (z : ∀ i, ∀ x ∈ stops D i, (U.f x).2.2 = 0) :
    Endpoints (U.rows D) := by
  have a := U.genuine D g.toGenuine z
  refine ⟨a,?_,fun _ _ h => a.contact h⟩
  intro i
  obtain ⟨v,w,h,k,b,c⟩ := g.proper i
  exact ⟨_,_,by rw [first,h,← U.corners],by rw [last,k,← U.corners],U.proper b,U.proper c⟩

theorem reindexEndpoints {β : Type} {D : Data α} {E : Data β} (s : Same E D)
    (g : Endpoints D) : Endpoints E := by
  have a := Drawing.reindex s g.toGenuine
  refine ⟨a,?_,fun _ _ h => a.contact h⟩
  intro i
  rw [sameStart s,sameStop s]
  exact g.proper _

end Frame
#print axioms Frame.endpoints
end TriangleTree.Book.Jacket.Repaired
end

