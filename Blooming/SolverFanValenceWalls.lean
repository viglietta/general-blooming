import SolverFanValenceTree
import SolverFanBallTop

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

def side : Option (Outer I) → Fin 2 → Skin I
  | none,j => Rim.link j
  | some s,j => Rim.strip s (orient (select I s).1 j)

def rail : Option (Outer I) → Bool → Identifier I
  | none => bridgeIDs I
  | some s => rimIDs I s

theorem lateral (p : Option (Outer I)) (j : Fin 2) :
    siteIDs I (side I p j) = pairIDs (rail I p) j := by
  cases p with
  | none => exact funext (site_bridge I j)
  | some p =>
    change siteIDs I (Rim.strip p _) = pairIDs (rimIDs I p) j
    rw [funext (site_strip I p _),twice]

theorem rail_pair (p : Option (Outer I)) : Function.Injective (rail I p) := by
  cases p with
  | none => exact bridgeIDs_inj I
  | some p => exact rimIDs_inj I p

theorem named_side (p : Option (Outer I)) :
    range (rail I p) = inventory I (.inr p) := by
  cases p with
  | none => rfl
  | some p => exact (edge_range I p).symm

theorem seated (p : Option (Outer I)) :
    ∃ i : Tag I, ∀ b, rail I p b ∈ ids I i := by
  cases p with
  | none => exact ⟨_,on_bridge I⟩
  | some p => exact ⟨_,on_rim I p⟩

theorem only_side {p q : Option (Outer I)} (e : range (rail I p) ⊆ range (rail I q)) : p = q := by
  obtain ⟨i,h⟩ := seated I p
  have a (b : Bool) : rail I p b ∈ inventory I (.inr p) := (named_side I p).le (mem_range_self b)
  have c (b : Bool) : rail I p b ∈ inventory I (.inr q) := (named_side I q).le (e (mem_range_self b))
  have z := complete I _ _ ((rail_pair I p).ne Bool.false_ne_true)
    (.inr p) (.inr q) (.inl i) ⟨a false,a true⟩ ⟨c false,c true⟩ ⟨h false,h true⟩
  rcases z with z|z|z
  · exact Sum.inr.inj z
  · cases z
  cases z

theorem rail_projection (p : Option (Outer I)) (j : Fin 2) :
    Prod.snd '' patches I (side I p j) = range (rail I p) := by
  rw [patches,lateral,← range_comp]
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl|rfl <;>
    ext x <;> constructor
  · rintro ⟨(_|_|_),rfl⟩
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
    exact ⟨true,rfl⟩
  · rintro ⟨(_|_),rfl⟩
    · exact ⟨.apex,rfl⟩
    exact ⟨.lo,rfl⟩
  · rintro ⟨(_|_|_),rfl⟩
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
    exact ⟨false,rfl⟩
  rintro ⟨(_|_),rfl⟩
  · exact ⟨.apex,rfl⟩
  exact ⟨.lo,rfl⟩

theorem only_half {p q : Option (Outer I)} {i j : Fin 2}
    (e : patches I (side I p i) = patches I (side I q j)) : side I p i = side I q j := by
  have u := only_side I (p:=p) (q:=q)
    (by rw [← rail_projection I p i,e,rail_projection])
  subst q
  have h : patches I (side I p 0) ≠ patches I (side I p 1) := by
    intro x
    have a : (false,rail I p true) ∈ patches I (side I p 0) := by
      rw [patches,lateral]
      exact ⟨.lo,rfl⟩
    rw [x,patches,lateral] at a
    obtain ⟨(_|_|_),y⟩ := a
    · exact Bool.false_ne_true (rail_pair I p (congrArg Prod.snd y))
    · exact (Ne.symm Bool.false_ne_true) (congrArg Prod.fst y)
    exact (Ne.symm Bool.false_ne_true) (congrArg Prod.fst y)
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl|rfl <;>
    rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl|rfl
  · rfl
  · exact (h e).elim
  · exact (h e.symm).elim
  rfl

#print axioms only_half
end TriangleTree.Growth.Valence
