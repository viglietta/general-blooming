import SolverFanValenceWalls
import SolverFanMeshGeneral

noncomputable section
namespace TriangleTree.Growth.Valence
open Set
open scoped Classical
set_option maxHeartbeats 325000
set_option maxRecDepth 4096
variable {α β κ ι : Type}

open Book.Jacket Book.Jacket.Casing Book.Clear.Order.Layout
open Blade.Joint (Corner)
open Fill (hubs rays)
variable {n : ℕ}

open Book Book.Output Cover
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {k : ℕ} (I : SingleCut.Instance k)

theorem side_or_cover (t : Skin I) :
    (∃ i, t = Rim.top i) ∨ (∃ i, t = Rim.bottom i) ∨ (∃ p j, t = side I p j) := by
  rcases t with ((i|j)|i)|⟨p,j⟩
  · exact .inl ⟨i,rfl⟩
  · exact .inr (.inr ⟨none,j,rfl⟩)
  · exact .inr (.inl ⟨i,rfl⟩)
  refine .inr (.inr ⟨some p,orient (select I p).1 j,?_⟩)
  rw [side,twice]
  rfl

theorem only_bottom (i : Tag I) (t : Skin I)
    (h : patches I (Rim.bottom i) = patches I t) : Rim.bottom i = t := by
  have l (c : Corner) : (siteIDs I t c).1 = true := by
    obtain ⟨u,v⟩ := h.ge (mem_range_self c)
    exact (congrArg Prod.fst v).symm
  rcases side_or_cover I t with ⟨j,rfl⟩|⟨j,rfl⟩|⟨p,j,rfl⟩
  · exact (Bool.false_ne_true (l .hi)).elim
  · have w : ids I i = ids I j := by
      apply Set.Subset.antisymm
      · rintro _ ⟨c,rfl⟩
        obtain ⟨u,e⟩ := h.le (mem_range_self c)
        exact ⟨u,congrArg Prod.snd e⟩
      rintro _ ⟨c,rfl⟩
      obtain ⟨u,e⟩ := h.ge (mem_range_self c)
      exact ⟨u,congrArg Prod.snd e⟩
    exact congrArg Rim.bottom ((halfframe I).distinct (census I).ge w)
  have e := l .apex
  rw [lateral] at e
  fin_cases j <;> exact (Bool.false_ne_true e).elim

theorem separate : Function.Injective (patches I) := by
  intro t u h
  rcases side_or_cover I t with ⟨i,rfl⟩|⟨i,rfl⟩|⟨p,j,rfl⟩
  · exact top_unique I h.le
  · exact only_bottom I _ _ h
  rcases side_or_cover I u with ⟨i,rfl⟩|⟨i,rfl⟩|⟨q,l,rfl⟩
  · exact (top_unique I h.ge).symm
  · exact (only_bottom I _ _ h.symm).symm
  exact only_half I h

theorem noncoplanar {q : Site I → SaddleShell.Point} (g : Deform.General q)
    {t u : Skin I} (e : t ≠ u) :
    ∃ c, Deform.orient (q (siteIDs I t .apex)) (q (siteIDs I t .lo))
      (q (siteIDs I t .hi)) (q (siteIDs I u c)) ≠ 0 := by
  have z : ¬ patches I u ⊆ patches I t := fun l =>
    e (separate I ((site_triangle I u).full (site_triangle I t) l).symm)
  obtain ⟨x,⟨c,rfl⟩,l⟩ := not_subset.mp z
  have d (j : Corner) : siteIDs I u c ≠ siteIDs I t j := fun h => l ⟨j,h.symm⟩
  have w := site_inj I t
  exact ⟨c,g (siteIDs I t .apex,siteIDs I t .lo,siteIDs I t .hi,siteIDs I u c)
    ⟨w.ne (by intro e; cases e),w.ne (by intro e; cases e),d .apex,
      w.ne (by intro e; cases e),d .lo,d .hi⟩⟩

#print axioms separate
#print axioms noncoplanar
end TriangleTree.Growth.Valence
