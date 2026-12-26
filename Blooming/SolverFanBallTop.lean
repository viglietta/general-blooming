import SolverFanBallProperties
import SolverFanBallBirth

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

open Growth Growth.Cover Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open FanSample.Deck (vertices)
open Clear.Order.Layout (Tile)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

open TriangleTree.Blade.Joint (Corner)
namespace Casing
variable {k : ℕ} (I : SingleCut.Instance k)

theorem pair_hi {α : Type} (f : Bool → α) (j : Fin 2) :
    (pairIDs f j .hi).1 = true := by
  fin_cases j <;> rfl

theorem top_unique {i : Tag I} {t : Skin I}
    (e : patches I (Rim.top i) ⊆ patches I t) : Rim.top i = t := by
  have p := (site_triangle I _).full (site_triangle I _) e
  have m (c : Corner) : (siteIDs I t c).1 = false := by
    obtain ⟨w,b⟩ := p.ge (mem_range_self c)
    exact (congrArg Prod.fst b).symm
  rcases t with ((r|j)|r)|⟨q,j⟩
  · have b : Cover.ids I i = Cover.ids I r := by
      apply Set.Subset.antisymm
      · rintro _ ⟨c,rfl⟩
        obtain ⟨w,h⟩ := p.le (mem_range_self c)
        exact ⟨w,congrArg Prod.snd h⟩
      rintro _ ⟨c,rfl⟩
      obtain ⟨w,h⟩ := p.ge (mem_range_self c)
      exact ⟨w,congrArg Prod.snd h⟩
    exact congrArg Rim.top ((halfframe I).distinct (census I).ge b)
  · have h := m .hi
    rw [show siteIDs I (.inl (.inl (.inr j))) .hi = _ from site_bridge I j .hi,
      pair_hi] at h
    contradiction
  · exact ((Ne.symm Bool.false_ne_true) (m .hi)).elim
  have h := m .hi
  rw [show siteIDs I (.inr ⟨q,j⟩) .hi = _ from site_strip I q j .hi,pair_hi] at h
  contradiction

#print axioms top_unique
end Casing
end TriangleTree.Book.Jacket
