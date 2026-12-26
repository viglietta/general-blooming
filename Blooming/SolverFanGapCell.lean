import SolverFanGapArcs
import SolverFanGapChord
import SolverFanGapWall

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Quilt
open FanSample.Deck (LinearTest)
open Casing (depth endpoint node pairIDs)
open Fill (Mesh index)
open TriangleTree.Blade.Joint (Corner)
variable {n : ℕ} {μ : ℝ} {ι : Type}
    {M : Profile n μ} {x : Point} {S T : Set (Pin n)}
    {b : Bool} {i j : Fin (n+1)}

def sheet (D : Mesh ι n) (b : Bool) (r : ι) : Set (Pin n) :=
  range (fun c => (b,node D r c))
def lies (D : Mesh ι n) (free : Fin (n+1) → Prop) (S : Set (Pin n)) :=
  (∃ b r, S ⊆ sheet D b r) ∨ (∃ i, free i ∧ ∃ j, S ⊆ half i j)

variable {D : Mesh ι n} {r t : ι} {d : Bool}

theorem sheet_cap (h : S ⊆ sheet D b r) : Cap b S := by
  intro w m
  obtain ⟨k,rfl⟩ := h m
  rfl

namespace Packet
variable (a : Packet (point M) x S) (c : Packet (point M) x T)
include a c

theorem separated (e : Clear.Order.Layout.Outside (D.tile r) (D.tile t))
    (h : S ⊆ sheet D b r) (k : T ⊆ sheet D b t) : Share S T := by
  let Q := Block.sectionAt M (between b)
  let i := node D t .apex
  let j := node D t .hi
  let g := Chord.side Q i j
  have u (w : Pin n) (l : w ∈ S) :
      0 ≤ g (point M w) ∧ (g (point M w) = 0 → w.2 = i ∨ w.2 = j) := by
    obtain ⟨p,rfl⟩ := h l
    exact Chord.on_left Q (D.arc_lt t) (D.outside e p)
  have v (w : Pin n) (l : w ∈ T) :
      g (point M w) ≤ 0 ∧ (g (point M w) = 0 → w.2 = i ∨ w.2 = j) := by
    obtain ⟨p,rfl⟩ := k l
    exact Chord.on_right Q (D.in_arc t p).1 (D.in_arc t p).2
  obtain ⟨m,n⟩ := a.split c (Chord.linear Q i j) (fun w l => (u w l).1)
    (fun w l => (v w l).1)
  exact a.narrow_row c (sheet_cap h) (fun w l => (u w l).2 (m w l))
    (fun w l => (v w l).2 (n w l))

theorem panels (o : D.orderedSides)
    (h : S ⊆ sheet D b r) (k : T ⊆ sheet D d t) : Share S T := by
  obtain ⟨w,m⟩ := c.some
  have e := (a.match_level c (sheet_cap h) w m).symm.trans (sheet_cap k w m)
  subst d
  rcases o r t with rfl|v|v
  · exact same_tri a c (fun y => (b,node D r y)) h k
  · exact a.separated c v h k
  exact (c.separated a v k h).symm

theorem local_share {free : Fin (n+1) → Prop}
    (o : D.orderedSides) (u : lies D free S) (v : lies D free T) : Share S T := by
  rcases u with ⟨b,r,h⟩|⟨i,_,j,h⟩ <;> rcases v with ⟨d,t,k⟩|⟨l,_,m,k⟩
  · exact a.panels c o h k
  · exact a.corner c (sheet_cap h) (half_on k)
  · exact (c.corner a (sheet_cap k) (half_on h)).symm
  exact a.wall_halves c h k

#print axioms local_share
end Packet
end Quilt
end TriangleTree.Book.Jacket
