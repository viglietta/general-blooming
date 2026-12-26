import DiskWorld

noncomputable section
namespace SurfaceExact
open Disk

variable {X : Type} [TopologicalSpace X] [T2Space X] {B D E : Set X} {J K : DiskI → X}

theorem IsCone.sphere (d : IsCone D B) (e : IsCone E B) (a : DiskRim B J K)
    (meet : D ∩ E = B) :
    Nonempty (Metric.sphere (0 : ℝ × ℝ × ℝ) 1 ≃ₜ (D ∪ E : Set X)) := by
  obtain ⟨f,cf,rf,tf,kf⟩ := d
  obtain ⟨g,cg,rg,tg,kg⟩ := e
  let u : World → octa := fun x => ⟨world x,world_in x⟩
  have cu : Continuous u := world_cont.subtype_mk _
  have su : Function.Surjective u := by
    intro p
    obtain ⟨q,hq⟩ := world_onto p.property
    exact ⟨q,Subtype.ext hq⟩
  have c : Continuous (both a f g) := continuous_sum_dom.mpr
    ⟨cf.comp (charts_cont a),cg.comp (charts_cont a)⟩
  have range : Set.range (both a f g) = D ∪ E := by
    rw [← rf,← rg,← Function.Surjective.range_comp (charts_surj a) f,
      ← Function.Surjective.range_comp (charts_surj a) g]
    ext y
    constructor
    · rintro ⟨p|q,rfl⟩
      · exact Or.inl ⟨p,rfl⟩
      · exact Or.inr ⟨q,rfl⟩
    · rintro (⟨p,rfl⟩|⟨q,rfl⟩)
      · exact ⟨.inl p,rfl⟩
      · exact ⟨.inr q,rfl⟩
  have ker (p q : World) : u p = u q ↔ both a f g p = both a f g q :=
    Subtype.ext_iff.trans (world_ker a kf kg tf tg (by rw [rf,rg,meet]) p q)
  obtain ⟨h,ch,link⟩ := descend cu c su (fun p q eq => (ker p q).mp eq)
  have hr : Set.range h = D ∪ E := by
    rw [← su.range_comp h,show h ∘ u = both a f g from funext link,range]
  let m : octa → (D ∪ E : Set X) := fun p => ⟨h p,hr ▸ Set.mem_range_self p⟩
  have cm : Continuous m := ch.subtype_mk _
  have bm : Function.Bijective m := by
    constructor
    · intro p q he
      obtain ⟨x,rfl⟩ := su p
      obtain ⟨y,rfl⟩ := su q
      exact (ker x y).mpr ((link x).symm.trans ((congrArg Subtype.val he).trans (link y)))
    · intro y
      have hy : y.val ∈ Set.range h := (Set.ext_iff.mp hr _).mpr y.property
      obtain ⟨p,hp⟩ := hy
      exact ⟨p,Subtype.ext hp⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (m ∘ normalize) (bm.comp normalize_bij))
    (cm.comp normalize_cont)⟩

end SurfaceExact
