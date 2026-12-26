import SolverFanValencePorts

noncomputable section
namespace TriangleTree.Growth.Valence
open Set
open scoped Classical
set_option maxHeartbeats 325000
set_option maxRecDepth 4096
variable {α β κ ι : Type}

open Book.Jacket Book.Jacket.Casing Book.Clear.Order.Layout
open Blade.Joint (Corner)
open Fill (hubs rays)
variable {n : ℕ}

open Book Book.Output Cover Ports
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {k : ℕ} (I : SingleCut.Instance k)

abbrev Record := Tag I ⊕ Option (Outer I)
abbrev Block := Option (A I) ⊕ Option (B I)

def inventory := boundary (ids I) (edgeIDs I) (bridgeIDs I)

def nameL : LTile I ⊕ BorderL I → Record I
  | .inl i => .inl (tag I (.inr (.inl i)))
  | .inr i => .inr (some (.inr (.inl i)))

def nameR : RTile I ⊕ Option (BorderR I) → Record I
  | .inl j => .inl (tag I (.inr (.inr j)))
  | .inr none => .inr none
  | .inr (some j) => .inr (some (.inr (.inr j)))

def nameRow (i : A I) : Fin (rowTurns i+1) ⊕ Option (Fin (rowTurns i+1)) → Record I
  | .inl x => .inl (tag I (.inl (.inl ⟨i,x⟩)))
  | .inr (some x) => .inr (some (.inl (.inl (.inl ⟨i,x⟩))))
  | .inr none => .inr (some (.inl (.inr (.inl i))))

def nameCol (j : B I) : Fin (colTurns j+1) ⊕ Option (Fin (colTurns j+1)) → Record I
  | .inl x => .inl (tag I (.inl (.inr ⟨j,x⟩)))
  | .inr (some x) => .inr (some (.inl (.inl (.inr ⟨j,x⟩))))
  | .inr none => .inr (some (.inl (.inr (.inr j))))

def left : Panel (Identifier I) (Record I) :=
  Panel.build (leftID_inj I) (clean_page .left (left_size I)) (left_inj _) (nameL I)

def right : Panel (Identifier I) (Record I) :=
  Panel.build (rightID_inj I) (clean_page .right (right_size I)) (right_inj _) (nameR I)

def row (i : A I) : Panel (Identifier I) (Record I) :=
  Panel.build (rowID_inj I i) (clean_ray (rowTurns i)) (blade_inj _) (nameRow I i)

def col (j : B I) : Panel (Identifier I) (Record I) :=
  Panel.build (colID_inj I j) (clean_ray (colTurns j)) (blade_inj _) (nameCol I j)

def sector : Block I → Panel (Identifier I) (Record I)
  | .inl none => left I
  | .inr none => right I
  | .inl (some i) => row I i
  | .inr (some j) => col I j

theorem edge_range (p : Outer I) : range (edgeIDs I p) = range (rimIDs I p) := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨if (select I p).1 then !j else j,rfl⟩
  rintro ⟨j,rfl⟩
  refine ⟨if (select I p).1 then !j else j,?_⟩
  cases h : (select I p).1 <;> simp [edgeIDs,h]

#print axioms sector
end TriangleTree.Growth.Valence
