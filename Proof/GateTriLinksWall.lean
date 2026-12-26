import GateTriLinksCap

noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate.Tri
open TriangleTree TriangleTree.SmallTest
open TriangleTree.Book TriangleTree.Book.Jacket TriangleTree.Book.Jacket.Repaired
open TriangleTree.Growth TriangleTree.Growth.Cover TriangleTree.Growth.Valence
open Set Relation Output Casing
open SaddleShell FiniteDrawing
open scoped Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
variable {k : ℕ} (I : SingleCut.Instance k)

def layer (p : Wall I) (r : Bool) : Skin I :=
    wall I p (if r = mounted I p then 0 else 1)

theorem horizontal (p : Wall I) (r : Bool) {x : Identifier I} (h : x ∈ rims I p) :
    (r,x) ∈ faceSet I (layer I p r) := by
  rw [(wall_ends I p).2] at h
  unfold layer
  split
  · next e =>
      subst r
      rw [bottom_wall]
      rcases h with rfl|rfl
      · exact .inl rfl
      exact .inr (.inl rfl)
  next e =>
    obtain rfl : r = !(mounted I p) := by cases r <;> cases t : mounted I p <;> simp_all
    rw [top_wall]
    rcases h with rfl|rfl
    · exact .inr (.inr rfl)
    exact .inr (.inl rfl)

theorem side_member (p : Wall I) {j : Fin 2} {r : Bool} {x : Identifier I}
    (h : (r,x) ∈ faceSet I (wall I p j)) : x ∈ rims I p := by
  rw [(wall_ends I p).2]
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl|rfl
  · rw [bottom_wall] at h
    rcases h with e|e|e
    · exact .inl (Prod.mk.inj e).2
    · exact .inr (Prod.mk.inj e).2
    exact .inr (Prod.mk.inj e).2
  rw [top_wall] at h
  rcases h with e|e|e
  · exact .inl (Prod.mk.inj e).2
  · exact .inr (Prod.mk.inj e).2
  exact .inl (Prod.mk.inj e).2

theorem connect_wall (p : Wall I) {j l : Fin 2} {x : Site I}
    (a : x ∈ faceSet I (wall I p j)) (b : x ∈ faceSet I (wall I p l)) :
    Journey (faceSet I) x (wall I p j) (wall I p l) := by
  let y := (mounted I p,firstEnd I p)
  let z := (!(mounted I p),lastEndAt I p)
  have meet (l : Fin 2) : y ∈ faceSet I (wall I p l) ∧ z ∈ faceSet I (wall I p l) := by
    rcases (by decide : ∀ l : Fin 2, l = 0 ∨ l = 1) l with rfl|rfl
    · rw [bottom_wall]
      exact ⟨.inl rfl,.inr (.inr rfl)⟩
    rw [top_wall]
    exact ⟨.inl rfl,.inr (.inl rfl)⟩
  exact .single ⟨⟨a,b⟩,y,z,fun e => (wall_ends I p).1 (Prod.mk.inj e).2,
    ⟨(meet j).1,(meet l).1⟩,(meet j).2,(meet l).2⟩

def Found (i : Skin I) (r : Bool) (x : Identifier I) :=
  ∃ t, x ∈ ids I t ∧ Journey (faceSet I) (r,x) i (cap I r t)

theorem leave_wall (p : Wall I) (j : Fin 2) {r : Bool} {x : Identifier I}
    (h : (r,x) ∈ faceSet I (wall I p j)) : Found I (wall I p j) r x := by
  obtain ⟨t,s⟩ := (census_sheet I).seats p
  have a := side_member I p h
  have b {y : Identifier I} (hy : y ∈ rims I p) :
      (r,y) ∈ faceSet I (layer I p r) ∩ faceSet I (cap I r t) :=
    ⟨horizontal I p r hy,(at_cap I _ _ _ _).mpr ⟨rfl,s hy⟩⟩
  have f : firstEnd I p ∈ rims I p := by rw [(wall_ends I p).2]; exact .inl rfl
  have l : lastEndAt I p ∈ rims I p := by rw [(wall_ends I p).2]; exact .inr rfl
  have w : Journey (faceSet I) (r,x) (wall I p j) (layer I p r) :=
    connect_wall I p (l:=if r = mounted I p then 0 else 1) h (b a).1
  exact ⟨t,s a,.tail w ⟨b a,(r,firstEnd I p),(r,lastEndAt I p),fun e => (wall_ends I p).1 (Prod.mk.inj e).2,b f,b l⟩⟩

#print axioms leave_wall
end ContinuousBlooming.Drawings.Integer.Gate.Tri
end
