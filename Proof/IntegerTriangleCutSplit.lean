import IntegerTriangleNet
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

def lifted (p : Changed I) : Grid4 (Casing.Cut I) := fun x y =>
  if x = (select I p.1).1 then .inl (x,rimIDs I p.1 y)
  else .inr (p.1,exchange (select I p.1).1 y)

theorem projects (p : Changed I) (x y : Bool) :
    sew I (lifted I p x y) = panel I p x y := by
  cases x <;> cases h : (select I p.1).1 <;>
    simp [sew,lifted,panel,edgeIDs,exchange,h]

theorem proper_cut (p : Changed I) : Flip.Proper (lifted I p) := by
  intro a b i j h
  apply panel_proper I p
  rw [← projects,← projects,h]

theorem apart_cut (p : Changed I) (b : Bool) (s : Set (Casing.Cut I))
    (h : Distant (panel I p) b (sew I '' s)) : Distant (lifted I p) b s := by
  unfold Distant at h
  rw [← projects,← projects] at h
  exact h.imp (fun a t => a (mem_image_of_mem _ t)) (fun a t => a (mem_image_of_mem _ t))

theorem apart_panels (p q : Changed I) (ne : p ≠ q) (b : Bool) :
    Distant (lifted I p) b (face4 (lifted I q)) := by
  apply apart_cut
  have sub : sew I '' face4 (lifted I q) ⊆ face4 (panel I q) := by
    rintro _ ⟨_,⟨x,y,rfl⟩,rfl⟩
    exact ⟨x,y,projects I q x y⟩
  exact (separate I p q ne b).imp (fun a t => a (sub t)) (fun a t => a (sub t))

def tape (r : Bool) (w : Skin I) := if r then labels I w else cutIDs I w

def sheets (r : Bool) := range (fun w => range (tape I r w))

theorem before : sheets I false = range (net I).corners := by
  rw [show (net I).corners = _ from funext (actual I)]
  rfl

theorem after : sheets I true = range (repairedNet I).corners := rfl

theorem cut_pair (p : Changed I) (r : Bool) (j : Fin 2) :
    tape I r (Rim.strip p.1 j) =
    Casing.rowPair (lifted I p false ∘ exchange r) (lifted I p true ∘ exchange r) false
      (Casing.orient (select I p.1).1 j) := by
  funext c
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl|rfl <;>
    cases h : (select I p.1).1 <;> cases r <;> cases c <;>
    simp [tape,labels,cut,cutIDs,Rim.strip,Casing.rowPair,Rim.name,Rim.mount,Rim.extra,
      reverseCut,u,edgeIDs,Casing.orient,lifted,h,p.2,exchange]

theorem cut_half {α : Type} (f : Grid4 α) (r : Bool) (j : Fin 2) :
    range (Casing.rowPair (f false ∘ exchange r) (f true ∘ exchange r) false j) =
      Flip.half f r j := by
  rw [pair_range]
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl|rfl <;> cases r <;> rfl

theorem cut_paired (p : Changed I) (r : Bool) (j : Fin 2) :
    range (tape I r (Rim.strip p.1 j)) =
      Flip.half (lifted I p) r (Casing.orient (select I p.1).1 j) := by
  rw [cut_pair I p,cut_half]

theorem fixed_cut (t : Skin I) (e : labels I t = cutIDs I t) (r : Bool)
    (away : ∀ p b, Distant (panel I p) b (patches I t)) :
    range (tape I r t) ∈ sheets I (!r) ∧
      ∀ p b, Distant (lifted I p) b (range (tape I r t)) := by
  have m (u : Bool) : tape I u t = cutIDs I t := by cases u; rfl; exact e
  rw [m]
  refine ⟨⟨t,congrArg range (m _)⟩,?_⟩
  intro p b
  apply apart_cut
  rw [← range_comp]
  exact away _ _

theorem split_cut : Splits (lifted I) (sheets I) := by
  refine ⟨proper_cut I,apart_panels I,?_,?_⟩
  · intro p r j
    refine ⟨Rim.strip p.1 (Casing.orient (select I p.1).1 j),?_⟩
    dsimp only
    rw [cut_paired I p,Casing.twice]
  rintro r _ ⟨t,rfl⟩
  rcases t with t|⟨q,j⟩
  · exact .inl (fixed_cut I _ (covers I t) r (fun p b => away_core I p b t))
  cases eq : switchSide I q
  · exact .inl (fixed_cut I _ (unchanged I eq j) r (fun p b => away_rim I p b q eq j))
  exact .inr ⟨⟨q,eq⟩,_,cut_paired I ⟨q,eq⟩ r j⟩

#print axioms split_cut
end TriangleTree.Book.Jacket.Repaired
end
