import GateShape
import IntegerTriangleFramePhysical
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate.Transport
open SaddleShell SaddleShell.ActualFaces SaddleShell.DividerMotion FiniteDrawing
open TriangleTree.Book.Jacket.Repaired (Frame)
open scoped Classical
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
variable {α β : Type} {D : Data α} {E : Data β}
    (U : Frame) (q : Same D (U.rows E))


theorem vertex (i : α) : corners D i = (corners E (q.labels i)).image U.f := by
  rw [corners,q.records,Frame.rows,Finset.image_image,corners,Finset.image_image]
  rfl

theorem target (i : α) : targets D i = (targets E (q.labels i)).image U.f := by
  rw [targets,q.records,Frame.rows,Finset.image_image,targets,Finset.image_image]
  rfl

theorem image_inter (s t : Finset Point) :
    s.image U.f ∩ t.image U.f = (s ∩ t).image U.f := by
  ext x
  simp only [Finset.mem_inter,Finset.mem_image]
  constructor
  · rintro ⟨⟨p,h,rfl⟩,r,g,e⟩
    exact ⟨p,⟨h,U.f.injective e ▸ g⟩,rfl⟩
  rintro ⟨p,⟨h,k⟩,rfl⟩
  exact ⟨⟨p,h,rfl⟩,⟨p,k,rfl⟩⟩

theorem common_eq (i j : α) :
    common D i j = (common E (q.labels i) (q.labels j)).image U.f := by
  rw [common,vertex U q,vertex U q,image_inter,common]

theorem joint_iff (i j : α) : joint D i j ↔ joint E (q.labels i) (q.labels j) := by
  rw [joint,common_eq U q,Finset.card_image_of_injective _ U.f.injective,joint]
  simp only [ne_eq,q.labels.injective.eq_iff]

theorem hinge_iff (i j : α) : hinge D i j ↔ hinge E (q.labels i) (q.labels j) := by
  rw [hinge,hinge,target U q,target U q,image_inter,Finset.card_image_of_injective _ U.f.injective]
  simp only [ne_eq,q.labels.injective.eq_iff]

include q
theorem member {i : α} {p : Point} :
    U.f p ∈ corners D i ↔ p ∈ corners E (q.labels i) := by
  rw [vertex U q]
  simp only [Finset.mem_image,U.f.injective.eq_iff,exists_eq_right]

variable [Fintype α] [Fintype β]
theorem node_count : (nodes D).card = (nodes E).card := by
  have h : nodes D = (nodes E).image U.f := by
    ext x
    obtain ⟨p,rfl⟩ := U.f.surjective x
    rw [nodes,Finset.mem_biUnion]
    simp only [Finset.mem_univ,true_and,member U q]
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i,e⟩
      exact ⟨p,Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,e⟩,rfl⟩
    rintro ⟨y,u,z⟩
    obtain rfl := U.f.injective z
    obtain ⟨i,_,e⟩ := Finset.mem_biUnion.mp u
    exact ⟨q.labels.symm i,by rwa [q.labels.apply_symm_apply]⟩
  rw [h,Finset.card_image_of_injective _ U.f.injective]

theorem star_count (i : α) (p : Point) :
    (star D i (U.f p)).card = (star E (q.labels i) p).card := by
  have h : (star D i (U.f p)).image q.labels = star E (q.labels i) p := by
    ext x
    obtain ⟨j,rfl⟩ := q.labels.surjective x
    simp only [Finset.mem_image,star,Finset.mem_filter,Finset.mem_univ,true_and,
      q.labels.injective.eq_iff,exists_eq_right,joint_iff U q,member U q]
  rw [←h,Finset.card_image_of_injective _ q.labels.injective]

theorem sphere (a : Sphere E) : Sphere D := by
  refine ⟨?_,?_,?_⟩
  · intro i p h
    obtain ⟨x,rfl⟩ := U.f.surjective p
    rw [star_count U q]
    exact a.twice _ _ ((member U q).mp h)
  · intro i j k h g e
    rw [common_eq U q,common_eq U q] at e
    exact q.labels.injective (a.pairs _ _ _ ((joint_iff U q _ _).mp h)
      ((joint_iff U q _ _).mp g) (Finset.image_injective U.f.injective e))
  have h : ∑ i, (corners D i).card = ∑ j, (corners E j).card := by
    apply Fintype.sum_equiv q.labels
    intro i
    rw [vertex U q,Finset.card_image_of_injective _ U.f.injective]
  rw [node_count U q,Fintype.card_congr q.labels,h]
  exact a.euler

#print axioms sphere
end ContinuousBlooming.Drawings.Integer.Gate.Transport
end
