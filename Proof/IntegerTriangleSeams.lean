import SolverTreeNet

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

def switchSide : Outer I → Bool
  | .inl (.inl _) => false
  | .inl (.inr _) => true
  | .inr (.inl (.inl _)) => false
  | .inr (.inl (.inr (.inl _))) => true
  | .inr (.inl (.inr (.inr b))) => !b
  | .inr (.inr (.inl _)) => false
  | .inr (.inr (.inr b)) => b

def exchange (r b : Bool) := if r then !b else b

theorem twice (r b : Bool) : exchange r (exchange r b) = b := by
  cases b <;> cases r <;> rfl

theorem exchange_inj (r : Bool) : Function.Injective (exchange r) := by
  intro a b h
  simpa only [twice] using congrArg (exchange r) h

def u (p : Outer I) := edgeIDs I p ∘ exchange (switchSide I p)

theorem fits : Rim.Fit (drawing I) (rear I) (select I) (ids I) (u I) (bridgeIDs I) :=
  ⟨halfframe I,identical I,fun p => (edgeIDs_inj I p).comp (exchange_inj _),
    bridgeIDs_inj I,fun p _ => (fit I).lies p _,on_bridge I⟩

def reverseCut : Casing.Cut I → Casing.Cut I
  | .inl x => .inl x
  | .inr (p,b) => .inr (p,exchange (switchSide I p) b)

theorem reverse_twice : Function.Involutive (reverseCut I) := by
  rintro (x|⟨p,b⟩)
  · rfl
  simp only [reverseCut,twice]

def renamed : Casing.Cut I ≃ Casing.Cut I where
  toFun := reverseCut I
  invFun := reverseCut I
  left_inv := reverse_twice I
  right_inv := reverse_twice I

def patch : Patch (Skin I) (Casing.Cut I) := (fits I).patch (census I)

def cut : Skin I → Corner → Casing.Cut I
  | .inl i => cutIDs I (.inl i)
  | .inr ⟨p,j⟩ => rowPair (Rim.mount (select I) (u I) p) (Rim.extra p) (select I p).1 j

def labels (i : Skin I) := reverseCut I ∘ cut I i

def sewn (i : Skin I) := sew I ∘ labels I i

theorem cut_corners (t : Skin I) : (patch I).corners t = range (cut I t) := by
  rcases t with ((i|j)|i)|⟨p,j⟩
  · exact actual I (Rim.top i)
  · exact actual I (Rim.link j)
  · exact actual I (Rim.bottom i)
  exact (pair_range _ _ _ _).symm

theorem same_tree : (patch I).toRooted = hinges I := rfl

theorem corner_image (t : Skin I) :
    range (labels I t) = reverseCut I '' (patch I).corners t := by
  rw [cut_corners,labels,range_comp]

theorem pins (x : Casing.Cut I) (i j : Skin I)
    (a : x ∈ range (labels I i)) (b : x ∈ range (labels I j)) :
    ReflTransGen (fun l r => (hinges I).adj l r ∧
      x ∈ range (labels I l) ∩ range (labels I r)) i j := by
  have e (y : Skin I) : x ∈ range (labels I y) ↔ reverseCut I x ∈ (patch I).corners y := by
    rw [corner_image]
    constructor
    · rintro ⟨u,h,rfl⟩
      rwa [reverse_twice I u]
    exact fun h => ⟨_,h,reverse_twice I x⟩
  simp only [mem_inter_iff,e] at a b ⊢
  exact (patch I).linked _ _ a b

theorem joint (i j : Skin I) (e : (hinges I).step i j) :
    edge (range (labels I i)) (range (labels I j)) := by
  rw [corner_image,corner_image]
  exact ((fits I).frame.shared i j e).map (reverse_twice I).injective

theorem covers (t : Rim.Core (Tag I)) : labels I (.inl t) = cutIDs I (.inl t) := by
  rcases t with (i|j)|i
  · rfl
  · funext c
    rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl|rfl <;> cases c <;> rfl
  rfl

theorem same_cover (t : Rim.Core (Tag I)) : sewn I (.inl t) = siteIDs I (.inl t) := by
  rw [sewn,covers]; rfl

theorem unchanged {p : Outer I} (h : switchSide I p = false) (j : Fin 2) :
    labels I (Rim.strip p j) = cutIDs I (Rim.strip p j) := by
  have a : u I p = edgeIDs I p := by rw [u,h]; rfl
  funext c
  have b : Rim.mount (select I) (u I) p = Rim.mount (select I) (edgeIDs I) p := by
    unfold Rim.mount
    rw [a]
  simp only [labels,Rim.strip,Function.comp_apply,cut,b,cutIDs]
  unfold rowPair
  cases c <;> split_ifs <;> simp [reverseCut,Rim.mount,Rim.name,Rim.extra,h,exchange]

#print axioms fits
#print axioms pins
#print axioms joint
#print axioms same_cover
#print axioms unchanged

end TriangleTree.Book.Jacket.Repaired
end
