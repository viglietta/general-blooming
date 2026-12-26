import GridIndexedAgreement

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open Set Relation Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open Clear.Order.Layout (Tile)
open Blade.Joint (Corner)
open scoped Classical
set_option maxHeartbeats 640000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} (I : SingleCut.Instance k)

open SaddleMount SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open SaddleMount.TrianglePair SaddleMount.TrianglePair.Approx
open SaddleMount.TrianglePair.Wing (Hub)
open TriangleTree.Deform
namespace Short
open SaddleMount.TrianglePair.Wing.Zig (Panel)
variable {g : Points I} {f : Site I → R} {K e h B p : ℕ} {n m : V}

def Flat (P : Points I) (z : V) (s : Set (Site I)) :=
  ∀ a ∈ s, ∀ b ∈ s, Seed (P a) (P b) z

def nearFlag (b r : Bool) (j : Fin 2) : Bool :=
  if j = 0 then decide (b = r) else decide (b ≠ r)

theorem pair_eq {α : Type} (f : Bool → α) (b m r : Bool) (j : Fin 2) :
    let x := f (!(exchange r b))
    let y := f (exchange r b)
    Rim.pair (side f m r m) (side f m r (!m)) j =
      if nearFlag b m j then near x y b else far x y b := by
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl|rfl <;>
    cases b <;> cases m <;> cases r <;>
    simp [nearFlag,Rim.pair,near,far,side,exchange]
  all_goals ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto

def flag (p : Wall I) (j : Fin 2) :=
  nearFlag (firstCover I (owner I p)) (mounted I p) j

theorem active_range (p : Wall I) (j : Fin 2) :
    let t := owner I p
    let x := older I p
    let y := pick I t
    let b := firstCover I t
    range (sewn I (wall I p j)) = if flag I p j then near x y b else far x y b := by
  intro t x y b
  rw [side_mesh,pair_eq (endID I p) b]
  change (if flag I p j then near x (endID I p (lastEnd I p)) b else
    far x (endID I p (lastEnd I p)) b) = _
  rw [newest]

def sideNormal (g : Points I) (K : ℕ) (t : Piece I) (D : Stamp I) (a b : Bool) : V :=
  let z := request I g K t
  let s := carrier I t D
  let e := if b then TrianglePair.front s z else TrianglePair.back s z
  if a then e.left.1 else e.right.1

theorem sides {t : Piece I} {D : Stamp I} (ok : Certified (carrier I t D) (request I g K t))
    (a b : Bool) :
    let x := if a then firstID I t else secondID I t
    let y := pick I t
    let u := firstCover I t
    Flat I (extend I g K t D).P (sideNormal I g K t D a b)
      (if b then near x y u else far x y u) := by
  intro x y u
  let s := carrier I t D
  let z := request I g K t
  let R := extend I g K t D
  obtain ⟨_,hx,hy,_⟩ := card I t
  have fr : R.P (u,y) = (TrianglePair.front s z).point := by simp [R,extend,addPair,u,y,s,z]
  have ba : R.P (!u,y) = (TrianglePair.back s z).point := by simp [R,extend,addPair,u,y,s,z]
  have ne : x ≠ y := by unfold x; split <;> assumption
  have old (c) : R.P (c,x) = D.P (c,x) := unaffected I ne
  cases b
  · change Flat I R.P _ {(!u,x),(u,y),(!u,y)}
    apply fixed_plane
    rw [old,fr,ba]
    unfold x
    cases a
    · exact ok.farB
    exact ok.farA
  change Flat I R.P _ {(u,x),(!u,x),(u,y)}
  apply fixed_plane
  rw [old,old,fr]
  unfold x
  cases a
  · exact ok.nearB
  exact ok.nearA

def leftFlag (p : Wall I) := decide (older I p = firstID I (owner I p))

theorem at_old (p : Wall I) :
    (if leftFlag I p then firstID I (owner I p) else secondID I (owner I p)) = older I p := by
  let t := owner I p
  have q := old_new I p
  have z : older I p ≠ pick I t := fun e => q.2.2.1 (e ▸ q.2.2.2.2)
  have h : older I p ∈ ids I (tag I t) := q.2.2.2.1
  rw [(card I t).2.2.2] at h
  by_cases l : older I p = firstID I t
  · rw [ite_eq_left (show leftFlag I p = true from decide_eq_true l)]
    exact l.symm
  rw [ite_eq_right (show leftFlag I p ≠ true from fun u => l (of_decide_eq_true u))]
  rcases h with a|a|a
  · exact (l a).elim
  · exact a.symm
  exact (z a).elim

theorem certified (q : Grid.Robust e B p f g) (s : Stance I g n m)
    (lim : allowance I B p h ≤ K) {t : Piece I} (d : depth I t ≠ 0) :
    Certified (carrier I t (result I g K n m (prev I t))) (request I g K t) := by
  have u := resolve I q s lim (prev I t)
  have a := drops I d
  have b := depth_bound I t
  have le : h + toll B p ≤ target I B p h (prev I t) := by
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _
  have l : h+toll B p ≤ K := by
    apply le_trans _ lim
    unfold allowance pathBits Hub.bits Hub.more Quant.need Quant.edgeBits Wing.Zig.budget Wing.launchBits
    omega
  exact (extend_cert I q l d (lower I u le)).1

def wallNormal (g : Points I) (K : ℕ) (n m : V) (p : Wall I) (j : Fin 2) :=
  let t := owner I p
  sideNormal I g K t (result I g K n m (prev I t)) (leftFlag I p) (flag I p j)

theorem wall_stamped (q : Grid.Robust e B p f g) (s : Stance I g n m)
    (lim : allowance I B p h ≤ K) (p' : Wall I) (j : Fin 2) :
    Flat I (result I g K n m (owner I p')).P (wallNormal I g K n m p' j)
      (range (sewn I (wall I p' j))) := by
  have d := ownership I p'
  have u := sides I (certified I q s lim d) (leftFlag I p') (flag I p' j)
  simp only [at_old] at u
  rw [inherited_result I _ _ _ _ d,active_range]
  exact u

#print axioms wall_stamped
end Short
end TriangleTree.Book.Jacket.Repaired
end
