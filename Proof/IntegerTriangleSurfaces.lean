import IntegerTriangleCrossing
import IntegerTriangleDual
import IntegerTriangleDensity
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
open SaddleMount.TrianglePair

variable {k : ℕ} (I : SingleCut.Instance k)

abbrev Changed := {p : Outer I // switchSide I p = true}

def panel (p : Changed I) : Grid4 (Casing.Site I) := fun x y => (x,rimIDs I p.1 y)

theorem panel_proper (p : Changed I) : Flip.Proper (panel I p) :=
  fun _ _ _ _ e => ⟨congrArg Prod.fst e,rimIDs_inj I _ (congrArg Prod.snd e)⟩

theorem projected_away (p : Changed I) (j : Wall I) (ne : some p.1 ≠ j)
    (s : Set (Casing.Site I)) (sub : ∀ x ∈ s, x.2 ∈ range (Valence.rail I j)) (r : Bool) :
    Distant (panel I p) r s := by
  by_contra w
  simp only [Distant,not_or,not_not] at w
  have a := sub _ w.1
  have b := sub _ w.2
  change rimIDs I p.1 r ∈ _ at a
  change rimIDs I p.1 (!r) ∈ _ at b
  apply ne
  apply Valence.only_side I
  rintro _ ⟨(_|_),rfl⟩ <;> cases r <;> first | exact a | exact b

theorem separate (p q : Changed I) (ne : p ≠ q) (r : Bool) :
    Distant (panel I p) r (face4 (panel I q)) := by
  apply projected_away I p (some q.1) (fun z => ne (Subtype.ext (Option.some.inj z)))
  rintro _ ⟨x,y,rfl⟩
  exact ⟨y,rfl⟩

def collection (r : Bool) := if r then Repaired.complex I else Casing.complex I

def entry (r : Bool) (w : Skin I) := if r then sewn I w else siteIDs I w

theorem all_entries (r : Bool) :
    collection I r = range (fun w => range (entry I r w)) := by cases r <;> rfl

theorem switched_pair (p : Changed I) (j : Fin 2) (c : Corner) :
    sewn I (Rim.strip p.1 j) c =
    pairIDs (rimIDs I p.1 ∘ exchange true) (Casing.orient (select I p.1).1 j) c := by
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl|rfl <;>
    cases h : (select I p.1).1 <;> cases c <;>
    simp [sewn,labels,cut,Rim.strip,Casing.rowPair,Rim.name,Rim.mount,Rim.extra,
      reverseCut,u,sew,edgeIDs,Casing.orient,pairIDs,h,p.2,exchange]

theorem pair_half {α : Type} (f : Bool → α) (r : Bool) (j : Fin 2) :
    range (pairIDs (f ∘ exchange r) j) = Flip.half (fun x y => (x,f y)) r j := by
  unfold pairIDs
  rw [pair_range]
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl|rfl <;> cases r <;> rfl

theorem paired (p : Changed I) (r : Bool) (j : Fin 2) :
    range (entry I r (Rim.strip p.1 j)) =
      Flip.half (panel I p) r (Casing.orient (select I p.1).1 j) := by
  rw [← show _ = Flip.half (panel I p) r (Casing.orient (select I p.1).1 j) from pair_half (rimIDs I p.1) _ _]
  apply congrArg range
  funext c
  cases r
  · exact site_strip I p.1 j c
  exact switched_pair I p j c

theorem diagonal_faces (p : Changed I) (r : Bool) (j : Fin 2) :
    Flip.half (panel I p) r j ∈ collection I r := by
  rw [all_entries]
  refine ⟨Rim.strip p.1 (Casing.orient (select I p.1).1 j),?_⟩
  dsimp only
  rw [paired I p,Casing.twice]

theorem fixed (t : Skin I) (e : sewn I t = siteIDs I t) (r : Bool) :
    range (entry I r t) = patches I t ∧ patches I t ∈ collection I (!r) := by
  rw [all_entries]
  have m (u : Bool) : entry I u t = siteIDs I t := by cases u; rfl; exact e
  exact ⟨congrArg range (m r),t,congrArg range (m _)⟩

#print axioms separate
#print axioms diagonal_faces
end TriangleTree.Book.Jacket.Repaired
end
