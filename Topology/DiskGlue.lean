import DiskHalf

noncomputable section
namespace SurfaceExact
open Disk

variable {X : Type} [TopologicalSpace X] {D E B C : Set X} {J K L : DiskI → X}

namespace Disk
variable {f g : Square → X}

private theorem cross_eq (a : Half D J K f) (b : Half E J L g)
    (meet : D ∩ E = Set.range J) (p q : Square) :
    f p = g q ↔ p.2 = q.2 ∧ (p.2 = 0 ∨ (p.1 = q.1 ∧ (p.1 = 0 ∨ p.1 = 1))) := by
  rw [or_and_left,← horizontal_end,← and_assoc,← point_kernel]
  constructor
  · intro eq
    have both : f p ∈ D ∩ E :=
      ⟨a.image ▸ Set.mem_range_self p,eq.symm ▸ (b.image ▸ Set.mem_range_self q)⟩
    rw [meet] at both
    obtain ⟨s,hs⟩ := both
    have hp := (a.seam p s).mp hs.symm
    have hq := (b.seam q s).mp (hs.trans eq).symm
    exact ⟨hp.trans hq.symm,(horizontal_end p).mpr (seam_only hp)⟩
  · rintro ⟨he,ends⟩
    obtain ⟨s,hs⟩ := seam_hit ((horizontal_end p).mp ends)
    exact ((a.seam p s).mpr hs).trans ((b.seam q s).mpr (he.symm.trans hs)).symm

private theorem glue_kernel (a : Half D J K f) (b : Half E J L g)
    (meet : D ∩ E = Set.range J) {T : Set X} (r : DiskRim T K L)
    (p q : Patches) :
    Sum.elim f g p = Sum.elim f g q ↔
      (charts r p).2 = (charts r q).2 ∧
        ((charts r p).2 = 0 ∨ (charts r p).1 = (charts r q).1) := by
  rcases p with x|x <;> rcases q with y|y
  · simp only [charts,Sum.elim_inl,Subtype.mk.injEq,r.injJ.eq_iff,a.kernel,point_kernel]
  · simp only [charts,Sum.elim_inl,Sum.elim_inr,Subtype.mk.injEq,r.meet,cross_eq a b meet]
  · have rev := (Set.inter_comm _ _).trans meet
    simp only [charts,Sum.elim_inl,Sum.elim_inr,Subtype.mk.injEq,r.swap.meet,cross_eq b a rev]
  · simp only [charts,Sum.elim_inr,Subtype.mk.injEq,r.injK.eq_iff,b.kernel,point_kernel]

end Disk

theorem IsCone.glue [T2Space X] (d : IsCone D B) (e : IsCone E C)
    (a : DiskRim B J K) (b : DiskRim C J L) (meet : D ∩ E = Set.range J) :
    IsCone (D ∪ E) (Set.range K ∪ Set.range L) := by
  have rim := DiskRim.join d e a b meet
  obtain ⟨f,hf⟩ := recenter d a
  obtain ⟨g,hg⟩ := recenter e b
  have kernel := Disk.glue_kernel hf hg meet rim
  have cont : Continuous (Sum.elim f g) := continuous_sum_dom.mpr ⟨hf.cont,hg.cont⟩
  obtain ⟨h,ch,link⟩ := descend (charts_cont rim) cont (charts_surj rim)
    (fun p q eq => (kernel p q).mpr (by rw [eq]; simp))
  refine ⟨h,ch,?_,?_,?_⟩
  · rw [← Function.Surjective.range_comp (charts_surj rim) h,
      show h ∘ charts rim = Sum.elim f g from funext link,← hf.image,← hg.image]
    ext y
    constructor
    · rintro ⟨p|q,rfl⟩
      · exact Or.inl ⟨p,rfl⟩
      · exact Or.inr ⟨q,rfl⟩
    · rintro (⟨p,rfl⟩|⟨q,rfl⟩)
      · exact ⟨.inl p,rfl⟩
      · exact ⟨.inr q,rfl⟩
  · rintro ⟨x,hx⟩
    rcases hx with ⟨s,rfl⟩|⟨s,rfl⟩
    · exact (link (.inl (s,1))).trans (hf.top s)
    · exact (link (.inr (s,1))).trans (hg.top s)
  · intro x y
    obtain ⟨p,rfl⟩ := charts_surj rim x
    obtain ⟨q,rfl⟩ := charts_surj rim y
    rw [link,link]
    exact kernel p q

end SurfaceExact
