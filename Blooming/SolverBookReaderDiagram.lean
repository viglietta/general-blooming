import SolverBookReaderTwist

noncomputable section
namespace TriangleTree.Book.Development
open Growth (Rooted Patch)
open FreeNet (Spin turnAt)
open SaddleKin (point coords V)
open SaddleShell (Placement Point)
open Blade.Joint (chain chain_eq shadow shadow_eq rotation chain_cont ContinuousAtPoints)
open Crossing (transport)
open scoped Classical
set_option maxHeartbeats 195000
set_option synthInstance.maxSize 512
variable {ι α : Type} {T : Rooted ι} {P : Patch ι α} {i j : ι}

open Blade.Joint (Corner)
open FanSample.Deck (vertices)
open Set (range)
namespace Reader

open Growth (Ledger Frame)

private theorem born (L : Ledger ι α) (x : α) (i : ι) (h : x ∈ L.corners i) :
    ∃ u : L.Slot, L.value u = x ∧ x ∈ L.corners (L.source u) := by
  by_cases a : i = L.root
  · subst i
    exact ⟨.inl ⟨x,h⟩,rfl,h⟩
  by_cases b : x = L.tip i
  · exact ⟨.inr ⟨i,a⟩,b.symm,h⟩
  exact born L x (L.parent i) (L.old i a x h b)
termination_by L.rank i
decreasing_by exact L.drops i a

structure Diagram (P : Patch ι α) where
  id : ι → Corner → α
  names : ∀ i, P.corners i = range (id i)
  three : ∀ i, Growth.triangle (P.corners i)
  uses : ∀ x, ∃ i, x ∈ P.corners i
  fresh : ∀ i, i ≠ P.root → P.tip i ∈ P.corners i

namespace Diagram

def ofFrame [Fintype ι] [Fintype α]
    {s : ι → Set α} (e : Frame T s) (m : Fintype.card ι + 2 ≤ Fintype.card α)
    (id : ι → Corner → α) (a : ∀ i, s i = range (id i)) : Diagram (e.patch m) where
  id := id
  names := a
  three := e.three
  uses := e.uses
  fresh := by
    intro i h
    let L := e.ledger
    have f : Function.Injective L.value := (L.exact_count (e.three T.root).size e.uses).2 m
    obtain ⟨j,x⟩ := e.uses (L.tip i)
    obtain ⟨u,y,z⟩ := born L (L.tip i) j x
    have r : u = .inr ⟨i,h⟩ := f y
    subst u
    exact z

variable (D : Diagram P)

def home (x : α) := (D.uses x).choose

def base (T : Rooted ι) (i : ι) : ι := if i = T.root then i else T.parent i

def tests (i : ι) := grid (D.id i) (D.id (base P.toRooted i))

def lower (i : ι) := (order (D.tests i)).1
def upper (i : ι) := (order (D.tests i)).2

theorem paired (i : ι) :
    D.id i (D.lower i .lo) = D.id (base P.toRooted i) (D.upper i .lo) ∧
    D.id i (D.lower i .hi) = D.id (base P.toRooted i) (D.upper i .hi) := by
  apply order_spec
  rw [← D.names,← D.names,base]
  split
  · obtain ⟨x,y,z,a,_,_,h⟩ := D.three i
    rw [h]
    exact ⟨x,y,a,by simp,by simp⟩
  next h => exact P.hinge i h

theorem corner (i : ι) (c : Corner) : D.id i c ∈ P.corners i := by
  rw [D.names]; exact ⟨c,rfl⟩

theorem pin (h : i ≠ P.root) (x : α) :
    x ∈ P.corners i ∩ P.corners (P.parent i) ↔
    x = D.id i (D.lower i .lo) ∨ x = D.id i (D.lower i .hi) := by
  have e := D.paired i
  rw [base,ite_eq_right h] at e
  have b : D.id i (D.lower i .lo) ∈ P.corners (P.parent i) :=
    by rw [e.1]; exact D.corner _ _
  have c : D.id i (D.lower i .hi) ∈ P.corners (P.parent i) :=
    by rw [e.2]; exact D.corner _ _
  constructor
  · have m := P.drops i h
    have w := P.fresh i h _ (fun y => Nat.ne_of_lt m (congrArg P.rank y)) m.le
    have all (y : α) (u : y ∈ P.corners i) : ∃ k, D.id i (D.lower i k) = y := by
      rw [D.names] at u
      obtain ⟨j,rfl⟩ := u
      exact ⟨(D.lower i).symm j,by rw [Equiv.apply_symm_apply]⟩
    have t : D.id i (D.lower i .apex) = P.tip i := by
      obtain ⟨(_|_|_),a⟩ := all _ (D.fresh i h)
      · exact a
      · exact (w (a ▸ b)).elim
      exact (w (a ▸ c)).elim
    rintro ⟨u,v⟩
    obtain ⟨(_|_|_),rfl⟩ := all _ u
    · exact (w (t ▸ v)).elim
    · exact .inl rfl
    exact .inr rfl
  rintro (rfl|rfl)
  · exact ⟨D.corner _ _,b⟩
  exact ⟨D.corner _ _,c⟩

#print axioms ofFrame
#print axioms pin
end Diagram
end Reader
end TriangleTree.Book.Development
