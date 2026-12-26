import IntegerTriangleAssignments

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open Set Relation Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open Clear.Order.Layout (Tile)
open Blade.Joint (Corner)
open scoped Classical
set_option maxHeartbeats 390000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} (I : SingleCut.Instance k)

def wall : Wall I → Fin 2 → Skin I
  | none => Rim.link
  | some p => Rim.strip p

def side {α : Type} (f : Bool → α) (m r t b : Bool) : Bool × α :=
  (t,f (exchange m (exchange r b)))

theorem side_mesh (p : Wall I) (j : Fin 2) :
    range (sewn I (wall I p j)) =
    Rim.pair (side (endID I p) (mounted I p) (flip I p) (mounted I p))
      (side (endID I p) (mounted I p) (flip I p) (!(mounted I p))) j := by
  cases p with
  | none =>
    rw [sewn,range_comp,corner_image,cut_corners]
    simp only [wall,Rim.link,cut,cutIDs,pair_range]
    rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl|rfl <;>
      simp [Rim.pair,Rim.name,reverseCut,sew,side,endID,mounted,flip,exchange]
  | some p =>
    rw [sewn,range_comp,corner_image,cut_corners]
    simp only [wall,Rim.strip,cut,pair_range]
    rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl|rfl <;>
      simp [Rim.pair,Rim.name,Rim.mount,Rim.extra,reverseCut,sew,side,endID,mounted,
        flip,u,edgeIDs,exchange]

def near {α : Type} (x y : α) (b : Bool) : Set (Bool × α) :=
  {(b,x),(!b,x),(b,y)}

def far {α : Type} (x y : α) (b : Bool) : Set (Bool × α) :=
  {(!b,x),(b,y),(!b,y)}

theorem pair_cases {α : Type} (f : Bool → α) (b m r : Bool) (j : Fin 2) :
    let x := f (!(exchange r b))
    let y := f (exchange r b)
    let s := Rim.pair (side f m r m) (side f m r (!m)) j
    s = near x y b ∨ s = far x y b := by
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl|rfl <;>
    cases b <;> cases m <;> cases r <;>
    simp [Rim.pair,near,far,side,exchange]
  all_goals first
    | (left; ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto)
    | (right; ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto)

theorem assigned (p : Wall I) (j : Fin 2) :
    let t := owner I p
    let x := older I p
    let y := pick I t
    let b := firstCover I t
    let s := range (sewn I (wall I p j))
    s = near x y b ∨ s = far x y b := by
  intro t x y b
  rw [side_mesh]
  have g := pair_cases (endID I p) b (mounted I p) (flip I p) j
  change _ = near x (endID I p (lastEnd I p)) b ∨ _ = far x (endID I p (lastEnd I p)) b at g
  rw [newest] at g
  exact g

theorem cover_face (t : Tag I) (b : Bool) :
    range (sewn I (if b then Rim.bottom t else Rim.top t)) = Prod.mk b '' ids I t := by
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Rim.bottom,Rim.top,same_cover,
    siteIDs,cutIDs,range_comp,ids]
  all_goals
    ext z
    constructor
    · rintro ⟨_,⟨_,⟨j,rfl⟩,rfl⟩,rfl⟩
      exact ⟨_,⟨j,rfl⟩,rfl⟩
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨_,⟨_,⟨j,rfl⟩,rfl⟩,rfl⟩

#print axioms assigned
#print axioms cover_face

end TriangleTree.Book.Jacket.Repaired
end
