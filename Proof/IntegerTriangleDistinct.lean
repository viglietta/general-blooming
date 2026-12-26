import IntegerTriangleNet
import SolverFanValenceSurface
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

def faceSet (w : Skin I) := range (sewn I w)

theorem sewn_triangle (w : Skin I) : triangle (faceSet I w) := by
  let f := sewn I w
  have h := sewn_injective I w
  refine ⟨f .apex,f .lo,f .hi,h.ne (by intro e; cases e),h.ne (by intro e; cases e),
    h.ne (by intro e; cases e),?_⟩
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

def altered (p : Changed I) (j : Fin 2) : Skin I := Rim.strip p.1 (Casing.orient (select I p.1).1 j)

theorem altered_face (p : Changed I) (j : Fin 2) :
    faceSet I (altered I p j) = Flip.half (panel I p) true j := by
  change range (entry I true (Rim.strip p.1 _)) = _
  rw [paired I p,Casing.twice]

theorem half_distinct {α : Type} {u : Grid4 α} (g : Flip.Proper u) :
    Function.Injective (Flip.half u true) := by
  have a : u false false ∈ Flip.half u true 0 := .inr (.inl rfl)
  have b : u false false ∉ Flip.half u true 1 := by
    rintro (h|h|h) <;> have := g _ _ _ _ h <;> simp at this
  have z : Flip.half u true 0 ≠ Flip.half u true 1 := fun e => b (e ▸ a)
  intro i j eq
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl|rfl <;>
    rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl|rfl <;>
    first | rfl | exact (z eq).elim | exact (z eq.symm).elim

theorem altered_detected (p : Changed I) (j : Fin 2) :
    ¬ Distant (panel I p) true (faceSet I (altered I p j)) := by
  rw [altered_face]
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl|rfl <;>
    simp [Distant,Flip.half]

theorem old_or_new (w : Skin I) :
    (faceSet I w = patches I w ∧ ∀ p, Distant (panel I p) true (faceSet I w)) ∨
    ∃ p j, w = altered I p j := by
  rcases w with t|⟨q,j⟩
  · left
    rw [faceSet,same_cover]
    exact ⟨rfl,fun p => away_core I p true t⟩
  cases e : switchSide I q
  · left
    change faceSet I (Rim.strip q j) = _ ∧ ∀ p, Distant _ _ (faceSet I (Rim.strip q j))
    rw [faceSet,sewn,unchanged I e]
    exact ⟨rfl,fun p => away_rim I p true q e j⟩
  refine .inr ⟨⟨q,e⟩,Casing.orient (select I q).1 j,?_⟩
  simp only [altered,Casing.twice]
  rfl

theorem faces_injective : Function.Injective (faceSet I) := by
  intro u v e
  rcases old_or_new I u with ⟨a,b⟩|⟨p,i,rfl⟩ <;>
    rcases old_or_new I v with ⟨c,d⟩|⟨q,j,rfl⟩
  · exact Valence.separate I (a.symm.trans (e.trans c))
  · exact (altered_detected I q j (e ▸ b q)).elim
  · exact (altered_detected I p i (e.symm ▸ d p)).elim
  have t : p = q := by
    by_contra h
    apply altered_detected I p i
    rw [e,altered_face]
    exact (separate I p q h true).imp
      (fun z l => z (half_support _ l)) (fun z l => z (half_support _ l))
  subst q
  rw [altered_face,altered_face] at e
  exact congrArg _ (half_distinct (panel_proper I p) e)

theorem apex_unique (t : Tag I) (w : Skin I)
    (e : range (sewn I (Rim.top t)) ⊆ range (sewn I w)) : w = Rim.top t :=
  (faces_injective I ((sewn_triangle I _).full (sewn_triangle I _) e)).symm

#print axioms apex_unique
#print axioms faces_injective
end TriangleTree.Book.Jacket.Repaired
end
