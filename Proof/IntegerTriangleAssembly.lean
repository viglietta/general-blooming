import IntegerTriangleGrow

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

open SaddleMount SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open SaddleMount.TrianglePair SaddleMount.TrianglePair.Approx
open TriangleTree.Deform
open Clear.Order.Layout (spine)

variable {e B p h : ℕ} {f : Site I → R} {g : Points I}

def center : Bool → Tag I
  | false => tag I (.inr (.inl (spine .left _)))
  | true => tag I (.inr (.inr (spine .right _)))

def remaining : Finset (Tag I) := Finset.univ.filter (fun i => localStep I (piece I i))

theorem remaining_iff (i : Tag I) : i ∈ remaining I ↔ localStep I (piece I i) := by
  simp [remaining]

theorem centers (i : Tag I) : i ∉ remaining I ↔ ∃ b, i = center I b := by
  rw [remaining_iff]
  constructor
  · intro h
    have t : tag I (piece I i) = i := (numbering I).left_inv i
    rcases g : piece I i with a|(x|y)
    · rw [g] at h; exact (h trivial).elim
    · rw [g] at h t
      have e : x = spine .left _ := not_not.mp h
      exact ⟨false,by rw [← t,e]; rfl⟩
    rw [g] at h t
    have e : y = spine .right _ := not_not.mp h
    exact ⟨true,by rw [← t,e]; rfl⟩
  rintro ⟨(_|_),rfl⟩
  · rw [center,show piece I (tag I _) = _ from (numbering I).right_inv _]
    exact fun h => h rfl
  rw [center,show piece I (tag I _) = _ from (numbering I).right_inv _]
  exact fun h => h rfl

theorem central_rank (b : Bool) : (half I).rank (center I b) ≤ 1 := by
  cases b
  · exact ((half I).small).le.trans (by decide)
  change ((front I).rename (Cover.labels I)).rank (Cover.labels I (.inr (right I).root)) ≤ 1
  rw [Rooted.rename]
  simp only [Equiv.symm_apply_apply]
  change (left I).rank (left I).root + 1 + (right I).rank (right I).root ≤ 1
  rw [(left I).small,(right I).small]

theorem initial_order : prefixBound I (remaining I) := by
  intro i h j e
  obtain ⟨b,rfl⟩ := (centers I j).mp e
  have n : i ≠ (half I).root := fun a => (centers I i).mpr ⟨false,a⟩ h
  exact (central_rank I b).trans (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _)
    ((half I).drops i n)))

def marked (x : Identifier I) := ∃ b, x ∈ ids I (center I b)

def budget (h B p : ℕ) := h + (remaining I).card * toll B p

structure Ready (P g : Points I) (h : ℕ) : Prop where
  covers : ∀ b, Record I P (center I b)
  accuracy : ∀ x, marked I x → ∀ b, err (lift (P (b,x))) (lift (g (b,x))) ≤ step h ^ 2

theorem assemble (g₀ : Grid.Robust e B p f g)
    (P : Points I) (r : Ready I P g (budget I h B p)) :
    ∃ Q, Close I Q g h ∧ (∀ i, Record I Q i) ∧
       ∀ x, marked I x → ∀ b, Q (b,x) = P (b,x) := by
  let L : Points I := fun a => if marked I a.2 then P a else g a
  have m (x) (h : marked I x) (b) : L (b,x) = P (b,x) := ite_eq_left h
  have c : Close I L g (budget I h B p) := by
    rintro ⟨b,x⟩
    by_cases t : marked I x
    · rw [m x t b]
      exact r.accuracy _ t _
    simp [L,t,err,len,inner]
    positivity
  have done (i) (hi : i ∉ remaining I) : Record I L i := by
    obtain ⟨b,rfl⟩ := (centers I i).mp hi
    exact Record.transport I (r.covers b) (fun x h => m _ ⟨b,h⟩)
  obtain ⟨Q,u,v,w⟩ := grow I (h:=h) g₀ (remaining I) L
    (fun i e => (remaining_iff I i).mp e) (initial_order I) done c
  refine ⟨Q,u,v,?_⟩
  rintro x ⟨b,h⟩ y
  exact (w _ ((centers I _).mpr ⟨b,rfl⟩) x h y).trans (m _ ⟨b,h⟩ y)

theorem shell (g₀ : Grid.Robust (h+1) B p f g)
    (P : Points I) (r : Ready I P g (budget I (h+1+Grid.stableBits B p) B p)) :
    ∃ Q : Points I,
      (∀ w, OnPlane Q (range (sewn I w))) ∧
      General (lift ∘ Q) ∧
      (∀ i, dist (lift (Q i)) (f i) < step h) ∧
      (∀ x, marked I x → ∀ b, Q (b,x) = P (b,x)) := by
  obtain ⟨Q,a,b,c⟩ := assemble I g₀ P r
  have z (i) : dist (lift (Q i)) (lift (g i)) ≤ step (h+1+Grid.stableBits B p) :=
    Grid.max_error (step_pos _).le (a i)
  refine ⟨Q,surface I b,g₀.general (fun i => (z i).trans (Quant.step_down (by omega))),?_,c⟩
  intro i
  have k := (z i).trans (Quant.step_down (show h+1 ≤ h+1+Grid.stableBits B p by omega))
  have e := add_lt_add_of_le_of_lt k (g₀.close i)
  rw [Grid.half_step] at e
  linarith only [e,dist_triangle (lift (Q i)) (lift (g i)) (f i)]

#print axioms shell

end TriangleTree.Book.Jacket.Repaired
end
