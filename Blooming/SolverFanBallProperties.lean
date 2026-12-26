import SolverFanBallPatch
import SolverFanBallEnds
import SolverTreeNet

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

theorem pairIDs_inj {α : Type} (f : Bool → α) (h : Function.Injective f) (j : Fin 2) :
    Function.Injective (pairIDs f j) := by
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl|rfl <;>
    rintro (_|_|_) (_|_|_) e <;> simp [pairIDs,rowPair,h.eq_iff] at e ⊢

theorem site_inj (t : Skin I) : Function.Injective (siteIDs I t) := by
  rcases t with ((i|j)|i)|⟨p,j⟩
  · exact fun _ _ h => faceIDs_inj I i (congrArg Prod.snd h)
  · rw [show siteIDs I (.inl (.inl (.inr j))) = _ from funext (site_bridge I j)]
    exact pairIDs_inj _ (bridgeIDs_inj I) _
  · exact fun _ _ h => faceIDs_inj I i (congrArg Prod.snd h)
  rw [show siteIDs I (.inr ⟨p,j⟩) = _ from funext (site_strip I p j)]
  exact pairIDs_inj _ (rimIDs_inj I p) _

theorem site_triangle (i : Skin I) : Growth.triangle (patches I i) := by
  let f := siteIDs I i
  have p := site_inj I i
  refine ⟨f .apex,f .lo,f .hi,p.ne (by intro e; cases e),
    p.ne (by intro e; cases e),p.ne (by intro e; cases e),?_⟩
  ext x
  constructor
  · rintro ⟨c,rfl⟩
    cases c
    · exact .inl rfl
    · exact .inr (.inl rfl)
    exact .inr (.inr rfl)
  rintro (rfl|rfl|rfl)
  · exact ⟨.apex,rfl⟩
  · exact ⟨.lo,rfl⟩
  exact ⟨.hi,rfl⟩

#print axioms site_triangle
end Casing
end TriangleTree.Book.Jacket
