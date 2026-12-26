import GridIndexedDepth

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

structure Stamp where
  P : Points I
  pin : Identifier I → V
  plane : Bool → V

def corners (t : Piece I) := ids I (tag I t)

structure Good (g : Points I) (h : ℕ) (t : Piece I) (D : Stamp I) : Prop where
  close : Close I D.P g h
  pins : ∀ x ∈ corners I t, Seed (D.P (false,x)) (D.P (true,x)) (D.pin x)
  plates : ∀ b x, x ∈ corners I t → ∀ y ∈ corners I t, Seed (D.P (b,x)) (D.P (b,y)) (D.plane b)
  walls : depth I t ≠ 0 → Record I D.P (tag I t)

def carrier (t : Piece I) (D : Stamp I) :=
  base I t D.P (D.plane (firstCover I t)) (D.pin (firstID I t))
    (D.pin (secondID I t)) (D.plane (!(firstCover I t)))

def request (g : Points I) (K : ℕ) (t : Piece I) : Request :=
  let a := firstID I t
  let b := secondID I t
  let x := pick I t
  let d := firstCover I t
  Quant.proposal (g (d,a)) (g (d,b)) (g (!d,a)) (g (!d,b)) (g (d,x)) (g (!d,x)) K

def extend (g : Points I) (K : ℕ) (t : Piece I) (D : Stamp I) : Stamp I :=
  let z := request I g K t
  let s := carrier I t D
  let v := TrianglePair.back s z
  let u := TrianglePair.front s z
  ⟨addPair I t D.P s z,fun x => if x = pick I t then v.left.1 else D.pin x,
    fun b => if b = firstCover I t then u.base.1 else v.base.1⟩

variable {t : Piece I} {D : Stamp I}

theorem seed_both {a b n : V} (h : Seed a b n) : Seed b a n := ⟨h.1,h.2.symm⟩

theorem carrier_valid (d : depth I t ≠ 0) (v : Good I g h (prev I t) D) :
    (carrier I t D).Valid := by
  obtain ⟨x,y⟩ := inherited I t (local_step I d)
  have c : corners I (prev I t) = (half I).corners ((half I).parent (tag I t)) := by
    rw [corners,prev_tag]; rfl
  rw [← c] at x y
  refine ⟨v.plates _ _ x _ y,?_,?_,v.plates _ _ x _ y⟩
  · change Seed (D.P (firstCover I t,firstID I t)) (D.P (!firstCover I t,firstID I t)) (D.pin _)
    cases firstCover I t
    · exact v.pins _ x
    exact seed_both (v.pins _ x)
  change Seed (D.P (firstCover I t,secondID I t)) (D.P (!firstCover I t,secondID I t)) (D.pin _)
  cases firstCover I t
  · exact v.pins _ y
  exact seed_both (v.pins _ y)

theorem extend_cert (q : Grid.Robust e B p f g) (l : h+toll B p ≤ K)
    (d : depth I t ≠ 0) (v : Good I g (h+toll B p) (prev I t) D) :
    Certified (carrier I t D) (request I g K t) ∧ Close I (extend I g K t D).P g h := by
  let s := carrier I t D
  let u := firstCover I t
  let a : Site I := (u,firstID I t)
  let b : Site I := (u,secondID I t)
  let c : Site I := (!u,firstID I t)
  let d' : Site I := (!u,secondID I t)
  let z := request I g K t
  have t₀ : Quant.Acc (h+toll B p) s (Tagged.quad (lift ∘ g) a b c d') :=
    ⟨v.close a,v.close b,v.close c,v.close d',carrier_valid I d v⟩
  obtain ⟨a₁,a₂,a₃⟩ := separation I t
  obtain ⟨good,errx,erry,_,_⟩ := Quant.propose_pair (k:=h) (K:=K) q a₁ a₂ a₃ t₀ l
  refine ⟨good,?_⟩
  change Close I (addPair I t D.P s z) _ _
  rintro ⟨j,x⟩
  by_cases w : x = pick I t
  · subst x
    rcases (show j = u ∨ j = !u from by cases j <;> cases u <;> decide) with rfl|rfl
    · rw [addPair,ite_eq_left rfl,ite_eq_left (by rfl)]
      exact errx
    rw [addPair,ite_eq_left rfl,ite_eq_right (show (!u) ≠ u by cases u <;> decide)]
    exact erry
  rw [unaffected I (e:=(j,x)) w]
  exact (v.close _).trans (Quant.step2_down (by omega))

theorem fixed_plane {α : Type} {P : α → V} {a b c : α} {n : V}
    (l : TrianglePair.Face (P a) (P b) (P c) n) :
    ∀ x ∈ ({a,b,c} : Set α), ∀ y ∈ ({a,b,c} : Set α), Seed (P x) (P y) n := by
  have u (x) (h : x ∈ ({a,b,c} : Set α)) : dot (P a) n = dot (P x) n := by
    rcases h with rfl|rfl|rfl
    · rfl
    · exact l.1.2
    exact l.2.2
  exact fun _ x _ y => ⟨l.1.1,(u _ x).symm.trans (u _ y)⟩

theorem extend_good (q : Grid.Robust e B p f g) (l : h+toll B p ≤ K)
    (d : depth I t ≠ 0) (v : Good I g (h+toll B p) (prev I t) D) :
    Good I g h t (extend I g K t D) := by
  obtain ⟨ok,cl⟩ := extend_cert I q l d v
  have init := carrier_valid I d v
  let s := carrier I t D
  let a := firstID I t
  let b := secondID I t
  let x := pick I t
  let u := firstCover I t
  let z := request I g K t
  let R := extend I g K t D
  obtain ⟨_,ax,bx,e⟩ := card I t
  have corners' : corners I t = {a,b,x} := e
  have fr : R.P (u,x) = (TrianglePair.front s z).point := by simp [R,extend,addPair,u,x,s,z]
  have ba : R.P (!u,x) = (TrianglePair.back s z).point := by simp [R,extend,addPair,u,x,s,z]
  have old (i) (r : i ≠ x) (c) : R.P (c,i) = D.P (c,i) := unaffected I r
  have pin (i) (r : i ≠ x) : R.pin i = D.pin i := ite_eq_right r
  have pw : R.pin x = (TrianglePair.back s z).left.1 := ite_eq_left rfl
  have rows : ∀ i ∈ corners I t, Seed (R.P (u,i)) (R.P (!u,i)) (R.pin i) := by
    rw [corners']
    rintro i (rfl|rfl|rfl)
    · rw [old _ ax,old _ ax,pin _ ax]
      exact init.left
    · rw [old _ bx,old _ bx,pin _ bx]
      exact init.right
    rw [fr,ba,pw]
    exact ok.farA.last
  refine ⟨cl,?_,?_,fun _ => next_record I t D.P _ _ _ _ z init ok⟩
  · intro i y
    have h := rows i y
    cases e : u <;> rw [e] at h
    · exact h
    exact seed_both h
  change ∀ c i, i ∈ corners I t → ∀ j ∈ corners I t, Seed (R.P (c,i)) (R.P (c,j)) (R.plane c)
  intro c
  rw [corners']
  rcases (show c = u ∨ c = !u from by cases c <;> cases u <;> decide) with rfl|rfl
  · have hv : R.plane u = (TrianglePair.front s z).base.1 := ite_eq_left rfl
    rw [hv]
    apply fixed_plane (P:=fun i => R.P (u,i))
    rw [old _ ax,old _ bx,fr]
    exact ok.frontFace
  have hv : R.plane (!u) = (TrianglePair.back s z).base.1 :=
    ite_eq_right (show (!u) ≠ u by cases u <;> decide)
  rw [hv]
  apply fixed_plane (P:=fun i => R.P (!u,i))
  rw [old _ ax,old _ bx,ba]
  exact ok.backFace

#print axioms extend_good
end Short
end TriangleTree.Book.Jacket.Repaired
end
